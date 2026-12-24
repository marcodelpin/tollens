#!/usr/bin/env python3
"""Tests for tools/steps.py (standard library only, no network): python3 -m unittest tools/test_steps.py -v

tools/testdata/steps is a small repository without a problem. Every test of a problem changes one line of it."""
import contextlib
import io
import os
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import claims  # noqa: E402
import steps  # noqa: E402

FIRST, SECOND = "T1_custom_countermodel", "T1_other_way"


class Base(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(claims.configure, claims.ROOT)
        self.root = os.path.join(tmp.name, "repo")
        shutil.copytree(os.path.join(HERE, "testdata", "steps"), self.root)

    def read(self, rel):
        with open(os.path.join(self.root, rel), encoding="utf-8") as fh:
            return fh.read()

    def write(self, rel, text):
        os.makedirs(os.path.dirname(os.path.join(self.root, rel)), exist_ok=True)
        with open(os.path.join(self.root, rel), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text)

    def change(self, rel, old, new):
        text = self.read(rel)
        self.assertEqual(text.count(old), 1, f"{rel}: {old}")
        self.write(rel, text.replace(old, new))

    def record(self, theorem, /, **cells):
        """the line of a theorem in tools/steps.tsv, with these cells changed"""
        lines = self.read(steps.STEPS).splitlines()
        for i, line in enumerate(lines[1:], 1):
            row = dict(zip(steps.HEADER, line.split("\t")))
            if row["theorem"] == theorem:
                lines[i] = "\t".join({**row, **cells}[k] for k in steps.HEADER)
                self.write(steps.STEPS, "\n".join(lines) + "\n")
                return
        self.fail(theorem)

    def drop(self, *theorems):
        lines = self.read(steps.STEPS).splitlines()
        self.write(steps.STEPS, "\n".join(x for x in lines if x.split("\t")[1] not in theorems) + "\n")

    def run_it(self, *args):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = steps.main([*args, self.root])
        return rc, out.getvalue()

    def one(self, *words):
        """the check has one problem, on one line, with these words in it"""
        rc, out = self.run_it()
        found = [x for x in out.splitlines() if not x.startswith("steps:") and "STALE" not in x]
        self.assertEqual(rc, 1, out)
        self.assertEqual(len(found), 1, out)
        for word in words:
            self.assertIn(word, found[0])

    def none(self):
        rc, out = self.run_it()
        self.assertEqual([x for x in out.splitlines() if not x.startswith("steps:") and "STALE" not in x], [], out)
        return rc, out


class Form(Base):
    def test_the_small_repository_has_no_problem(self):
        self.none()

    def test_with_no_table_there_is_nothing_to_do(self):
        os.remove(os.path.join(self.root, steps.STEPS))
        self.assertEqual(self.run_it(), (0, "steps: no tools/steps.tsv, nothing to do\n"))

    def test_a_value_that_is_not_one_of_the_three(self):
        self.record(SECOND, whose="author")
        self.one("tools/steps.tsv:3: BAD VALUE", "author")

    def test_an_id_that_this_repository_does_not_have(self):
        for aid in ("A0003", "A0900", "F0001"):  # no such row; a row of the other register; a source
            with self.subTest(aid):
                lines = self.read(steps.STEPS)
                self.write(steps.STEPS, lines + lines.splitlines()[2].replace("A0001", aid) + "\n")
                self.one("tools/steps.tsv:4: UNKNOWN ID " + aid)
                self.write(steps.STEPS, lines)

    def test_two_lines_for_one_theorem(self):
        lines = self.read(steps.STEPS)
        self.write(steps.STEPS, lines + lines.splitlines()[2] + "\n")
        self.one("tools/steps.tsv:4: DUPLICATE", SECOND, "line 3")

    def test_a_line_of_another_width_and_an_empty_cell(self):
        good = self.read(steps.STEPS)
        self.write(steps.STEPS, good + "A0002\tT2_no_span\tours\n")
        self.one("tools/steps.tsv:4: BAD LINE")
        self.write(steps.STEPS, good)
        self.record(SECOND, note_en="", note_it="")
        self.one("tools/steps.tsv:3: BAD LINE")

    def test_another_header(self):
        self.change(steps.STEPS, "id\ttheorem", "id\tname")
        self.one("tools/steps.tsv:1: BAD LINE")

    def test_no_source_or_no_passage(self):
        for whose in ("pointed", "text"):
            for cell in ("source", "passage"):
                with self.subTest(whose=whose, cell=cell):
                    self.record(FIRST, whose=whose, source="F0001", passage="page 12", repair="-")
                    self.record(FIRST, **{cell: "-"})
                    self.one("tools/steps.tsv:2: NO SOURCE", FIRST)

    def test_a_source_that_is_not_on_record(self):
        for source in ("F0003", "https://example.org/letter", "Rossi 1901"):
            with self.subTest(source):
                self.record(FIRST, source=source)
                self.one("tools/steps.tsv:2: SOURCE NOT ON RECORD", source)

    def test_an_address_of_the_page_and_a_source_of_the_other_register(self):
        for source in ("https://example.org/letters", "F0900"):
            with self.subTest(source):
                self.record(FIRST, source=source)
                self.none()

    def test_a_source_for_a_form_of_ours(self):
        for cells in ({"source": "F0001"}, {"passage": "page 12"}):
            with self.subTest(cells):
                self.record(SECOND, **{"source": "-", "passage": "-", **cells})
                self.one("tools/steps.tsv:3: A SOURCE FOR OURS")

    def test_a_text_that_was_not_read(self):
        self.record(FIRST, whose="text", source="F0002", repair="-")
        self.one("tools/steps.tsv:2: NOT READ", "F0002")
        self.record(FIRST, whose="pointed")
        self.none()

    def test_the_value_text_without_a_note(self):
        self.record(FIRST, whose="text", note_en="-", note_it="-", repair="-")
        self.one("tools/steps.tsv:2: NO NOTE")
        self.record(FIRST, whose="pointed")
        self.none()

    def test_a_sentence_in_one_language(self):
        for cells in ({"note_it": "-"}, {"note_en": "-"}, {"step_it": "-"}, {"step_en": "-", "step_it": "-"},
                      {"note_it": "Rossi has the ferryman take the step."}):
            with self.subTest(cells):
                good = self.read(steps.STEPS)
                self.record(FIRST, **cells)
                self.one("tools/steps.tsv:2: ONE LANGUAGE")
                self.write(steps.STEPS, good)

    def test_a_sentence_that_the_page_cannot_carry(self):
        for cell, text in (("note_en", "Rossi says perch\u00e9."), ("note_en", "Rossi takes it"),
                           ("note_it", "Rossi scrive \u00abpaga\u00bb."), ("note_en", 'Rossi writes "pay".'),
                           ("note_en", "From " + "a" * 240 + "."), ("step_en", "From a mistake to a duty."),
                           ("note_en", "The premise is wrong."), ("note_en", "The step is a fallacy."),
                           ("note_en", "Rossi is refuted."), ("note_en", "Two errors of Rossi."),
                           ("note_en", "The flaw is here."), ("note_en", "It is fallacious."),
                           ("note_it", "Rossi sbaglia."), ("note_it", "La premessa \u00e8 sbagliata."),
                           ("note_it", "Un errore di Rossi."), ("note_it", "Una fallacia."),
                           ("note_it", "Il passo \u00e8 fallace."), ("note_it", "Un difetto del passo."),
                           ("note_it", "Rossi \u00e8 confutato.")):
            with self.subTest(text):
                good = self.read(steps.STEPS)
                self.record(FIRST, **{cell: text})
                self.one("tools/steps.tsv:2: BAD SENTENCE", cell)
                self.write(steps.STEPS, good)


class Binding(Base):
    """the lines against the snippets of their rows"""
    def test_a_theorem_that_the_snippet_does_not_declare(self):
        self.record(SECOND, theorem="T2_no_span")  # declared, in the snippet of another row
        rc, out = self.run_it()
        self.assertIn("tools/steps.tsv:3: NO SUCH THEOREM T2_no_span", out)
        self.assertEqual(rc, 1)

    def test_a_line_on_a_theorem_that_is_not_invalid(self):
        lines = self.read(steps.STEPS)
        self.write(steps.STEPS, lines + lines.splitlines()[2].replace(SECOND, "T1_with_bridge") + "\n")
        self.one("tools/steps.tsv:4: NOT AN INVALID THEOREM T1_with_bridge")

    def test_countermodel_in_the_comment_is_enough_for_a_line(self):
        self.change("ferry/snippets/A0001.lean", "/-- A0001 (INVALID) From the custom", "/-- A0001 (countermodel) From the custom")
        self.none()

    def test_the_word_in_the_line_of_the_list_is_enough(self):
        """T1_other_way has INVALID in the line above its comment, and not in the comment"""
        self.change("ferry/snippets/A0001.lean", "-- T1_other_way (INVALID): the", "-- The")
        self.one("tools/steps.tsv:3: NOT AN INVALID THEOREM " + SECOND)

    def test_a_leading_row_without_a_record(self):
        self.drop(FIRST, SECOND)
        self.one("ferry/snippets/A0001.lean: LEADING ROW WITHOUT A RECORD: A0001")

    def test_a_row_half_recorded(self):
        for gone in (FIRST, SECOND):
            with self.subTest(gone):
                good = self.read(steps.STEPS)
                self.drop(gone)
                self.one("ferry/snippets/A0001.lean: ROW HALF RECORDED: A0001", gone)
                self.write(steps.STEPS, good)

    def test_a_theorem_that_two_rows_declare_is_recorded_once(self):
        self.change("ferry/snippets/A0002.lean", "theorem T2_no_span", "theorem " + FIRST)
        self.none()
        rc, out = self.run_it("report")
        self.assertIn("ferry: 2 of 2", out)

    def test_a_full_name_is_one_name_with_the_short_one(self):
        self.record(FIRST, theorem="Ferry." + FIRST)
        self.none()
        lines = self.read(steps.STEPS)
        self.write(steps.STEPS, lines + lines.splitlines()[1].replace("Ferry." + FIRST, FIRST) + "\n")
        self.one("tools/steps.tsv:4: DUPLICATE")

    def test_the_report_counts_and_never_fails(self):
        self.record(FIRST, whose="author")
        rc, out = self.run_it("report")
        self.assertEqual(rc, 0)
        self.assertEqual(out, "ferry: 2 of 3 theorems whose comment says INVALID have a line\n"
                              "  A0002 T2_no_span\nall: 2 of 3\n")

    def test_the_report_with_no_table(self):
        os.remove(os.path.join(self.root, steps.STEPS))
        rc, out = self.run_it("report")
        self.assertEqual((rc, out.splitlines()[-1]), (0, "all: 0 of 3"))


class Repairs(Base):
    """the column `repair`, against the reports that Lean wrote"""
    REPORT = "tools/ablation-report.tsv"

    def said(self, lang="en"):
        claims.configure(self.root)
        records, problems = steps.check(self.root)
        self.assertEqual(problems, [])
        return steps.repair_text(next(r for r in records if r["theorem"] == FIRST), steps.Evidence(self.root), lang)

    def test_a_repair_that_the_reports_do_not_have(self):
        for repair in ("T1_with_bridge", "T1_with_bridge:", "T1_with_bridge:toll", "T1_with_bridge:bridge+toll",
                       "T1_with_bridge:(all together)", "T1_unlisted:duty", "T2_no_span:Span", FIRST + ":Custom",
                       "T1_with_bridge:bridge;"):
            with self.subTest(repair):
                self.record(FIRST, repair=repair)
                self.one("tools/steps.tsv:2: BAD REPAIR")

    def test_a_theorem_that_is_not_valid_repairs_nothing(self):
        for rel in ("tools/ablation.tsv", self.REPORT):
            self.write(rel, self.read(rel).replace("VALID\tFerry.T1_with", "INCONSISTENT\tFerry.T1_with"))
        self.one("tools/steps.tsv:2: BAD REPAIR", "T1_with_bridge")

    def test_a_premise_that_restates_the_conclusion(self):
        self.record(FIRST, repair="T1_restated:again")
        self.one("tools/steps.tsv:2: REPAIR RESTATES THE CONCLUSION", "again")
        self.record(FIRST, repair="T1_restated:custom")
        self.none()

    def test_two_repairs_and_two_premises(self):
        self.record(FIRST, repair="T1_with_bridge:bridge+daily;T1_restated:custom")
        self.none()

    def test_the_text_states_the_premise(self):
        self.record(FIRST, whose="text", repair="T1_with_bridge:daily")
        self.one("tools/steps.tsv:2: TEXT STATES IT", "daily")
        self.record(FIRST, whose="text", repair="T1_with_bridge:bridge")  # reconstructed by us
        self.none()
        self.record(FIRST, whose="text", repair="T1_with_bridge:daily", source="https://example.org/letters")
        self.none()
        self.record(FIRST, whose="pointed", source="F0001")
        self.none()

    def test_what_the_page_says_of_a_repair(self):
        self.assertEqual(self.said(), "Follows in `T1_with_bridge` once `bridge` (reconstructed by us) is added. The report "
                         "says: `bridge` NEEDED; all the premises TOGETHER. `custom` is NEEDED too: `bridge` alone does not give the conclusion.")
        self.assertEqual(self.said("it"), "Segue in `T1_with_bridge` una volta aggiunta `bridge` (ricostruita da noi). Il rapporto "
                         "dice: `bridge` NEEDED; tutte le premesse TOGETHER. Anche `custom` \u00e8 NEEDED: `bridge` da sola non d\u00e0 la conclusione.")

    def test_the_word_of_the_report_is_printed_as_it_is(self):
        good = self.read(self.REPORT)
        for word in ("IDLE", "UNKNOWN", "OUT OF REACH"):
            with self.subTest(word):
                self.write(self.REPORT, good.replace("bridge\tNEEDED", "bridge\t" + word))
                self.assertIn(f"`bridge` {word};", self.said())
                self.assertNotIn("`bridge` NEEDED", self.said())

    def test_alone_is_said_only_when_another_premise_is_needed(self):
        self.change(self.REPORT, "custom\tNEEDED", "custom\tUNKNOWN")
        for lang, word in (("en", "alone"), ("it", "da sola")):
            self.assertNotIn(word, self.said(lang))

    def test_two_added_premises_in_words(self):
        self.record(FIRST, repair="T1_with_bridge:bridge+daily")
        self.assertIn("once `bridge` (reconstructed by us) and `daily` (stated by the source) are added", self.said())
        self.assertIn("`bridge` NEEDED, `daily` IDLE;", self.said())
        self.assertIn("`custom` is NEEDED too: those two alone do not give", self.said())
        self.assertIn("aggiunte `bridge` (ricostruita da noi) e `daily` (affermata dalla fonte)", self.said("it"))
        self.assertIn("da sole quelle due non danno la conclusione", self.said("it"))

    def test_without_the_records_of_the_premises_no_status_is_said(self):
        os.remove(os.path.join(self.root, "tools/premises.tsv"))
        self.assertIn("once `bridge` is added", self.said())


if __name__ == "__main__":
    unittest.main()
