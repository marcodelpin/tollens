#!/usr/bin/env python3
"""Tests for tools/laws_check.py (standard library only): python3 -m unittest tools/test_laws_check.py -v"""
import os
import re
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import laws_check  # noqa: E402

CAL_EN = ('| California | Penal Code 187(a): the offence of *murder*, "the unlawful killing of a human '
          'being, or a fetus, with malice aforethought" | rule | CS1, C3 | CS1 | P (PEN 187) |')
CAL_IT = ('| California | Penal Code 187(a): il reato di *murder*, "the unlawful killing of a human '
          'being, or a fetus, with malice aforethought" | regola | CS1, C3 | CS1 | P (PEN 187) |')
JP_EN = ("| Japan | p | art. 14(1) woman and spouse; art. 14(2): the woman's consent alone suffices where the "
         "spouse is unknown or cannot express a decision | C3 | Abortion.C3 | P (MBPA 14) |")
JP_IT = ("| Giappone | p | art. 14(1) donna e coniuge; art. 14(2): il suo solo consenso, coniuge ignoto, "
         "esprimere | C3 | Abortion.C3 | P (MBPA 14) |")
HU_EN = '| Hungary | p | r | TENSION, T5 | T5 | P (Act LXXIX s.6 at njt.jog.gov.hu) |'
HU_IT = '| Ungheria | p | r | TENSION, T5 | T5 | P (Legge LXXIX s.6 su njt.jog.gov.hu) |'
ES_EN = '| Spain | p | r | CS1 (CP 144). T5 dropped: no ban | CS1 | P (CE 15) |'
ES_IT = '| Spagna | p | r | CS1 (CP 144). T5 eliminato: nessun divieto | CS1 | P (CE 15) |'

EN_SUMMARY = ("Summary (4 rows; overlap): 0 INCONSISTENT as written; 2 CS1 (California, Spain);\n"
              "1 T5 (Hungary; Spain and France dropped); 1 TENSION (Hungary); 2 C3 (California,\n"
              "Japan).\n\nCensus (4 rows): 1 T5 rows.\n")
IT_SUMMARY = ("Riepilogo (4 righe; sovrapposte): 0 INCONSISTENT; 2 CS1 (California, Spagna); 1 T5\n"
              "(Ungheria; Spagna e Francia tolte); 1 TENSION (Ungheria); 2 C3 (California, Giappone).\n"
              "\nCensimento (4 righe): 1\nrighe T5.\n")


def ledger(rows):
    """A verification ledger with one entry ending at P for every row (and the host it cites)."""
    out = ["", "## Ledger", "", "| Date | Row | Source | Verif. | Change |", "|---|---|---|---|---|"]
    for row in rows:
        c = laws_check.cells(row)
        hosts = " ".join(laws_check.HOST_RE.findall(c[5]))
        out.append(f"| 2026-12-09 | {c[0]} | {hosts or 'source'} | P -> P | none |")
    return out


def page(lang, rows, summary):
    head = ("| System | Principle | Rule | Verdict | Theorem | Verif. |" if lang == "en" else
            "| Ordinamento | Principio | Regola | Verdetto | Teorema | Verif. |")
    return "\n".join(["# t", "", head, "|---|---|---|---|---|---|"] + rows + ["", summary] + ledger(rows))


EN_ROWS = [CAL_EN, ES_EN, HU_EN, JP_EN]
IT_ROWS = [CAL_IT, ES_IT, HU_IT, JP_IT]


class Base(unittest.TestCase):
    def run_pages(self, en_rows=None, it_rows=None, en_summary=EN_SUMMARY, it_summary=IT_SUMMARY):
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "abortion"))
            for rel, text in ((laws_check.PAGES["en"], page("en", en_rows or EN_ROWS, en_summary)),
                              (laws_check.PAGES["it"], page("it", it_rows or IT_ROWS, it_summary))):
                with open(os.path.join(root, rel), "w", encoding="utf-8") as fh:
                    fh.write(text)
            return laws_check.check(root)


class Clean(Base):
    def test_clean_pages_pass(self):
        self.assertEqual(self.run_pages(), [])


class Verification(Base):
    def test_mixed_cell_with_verdict_fails(self):
        en = [CAL_EN, ES_EN, HU_EN.replace("P (Act", "P/S (Act"), JP_EN]
        it = [CAL_IT, ES_IT, HU_IT.replace("P (Legge", "P/S (Legge"), JP_IT]
        probs = self.run_pages(en, it)
        self.assertTrue(any("Hungary" in p and "not P-only" in p for p in probs), probs)
        self.assertTrue(any("Ungheria" in p and "not P-only" in p for p in probs), probs)

    def test_standalone_s_and_partial_fail(self):
        self.assertFalse(laws_check.p_only("P (CE 15); S (CP 144)"))
        self.assertFalse(laws_check.p_only("P (partial)"))
        self.assertFalse(laws_check.p_only("S"))
        self.assertTrue(laws_check.p_only("P (18 U.S.C. 1841 at govinfo.gov)"))

    def test_not_classified_row_is_exempt(self):
        en = [CAL_EN, ES_EN, HU_EN, JP_EN.replace("| C3 | Abortion.C3 | P (MBPA 14) |",
                                                  "| not classified | | S (MBPA 14) |")]
        it = [CAL_IT, ES_IT, HU_IT, JP_IT.replace("| C3 | Abortion.C3 | P (MBPA 14) |",
                                                  "| non classificato | | S (MBPA 14) |")]
        probs = self.run_pages(en, it, EN_SUMMARY.replace("2 C3 (California,\nJapan)", "1 C3 (California)"),
                               IT_SUMMARY.replace("2 C3 (California, Giappone)", "1 C3 (California)"))
        self.assertEqual([p for p in probs if "not P-only" in p], [], probs)
        self.assertEqual(probs, [], probs)


class Census(Base):
    def test_row_count_mismatch(self):
        probs = self.run_pages(en_summary=EN_SUMMARY.replace("Census (4 rows)", "Census (5 rows)"))
        self.assertTrue(any("'5 rows'" in p for p in probs), probs)

    def test_t5_count_mismatch_across_line_wrap(self):
        probs = self.run_pages(it_summary=IT_SUMMARY.replace("1\nrighe T5", "6\nrighe T5"))
        self.assertTrue(any("'6 righe T5'" in p for p in probs), probs)

    def test_summary_names_and_counts(self):
        probs = self.run_pages(en_summary=EN_SUMMARY.replace("1 T5 (Hungary;", "2 T5 (Hungary, Spain;"))
        self.assertTrue(any("summary says 2 T5" in p for p in probs), probs)
        self.assertTrue(any("summary T5 names" in p for p in probs), probs)

    def test_dropped_clause_is_not_a_member_list(self):
        # "Spain and France dropped" sits inside the T5 parenthesis of the clean fixture
        self.assertEqual([p for p in self.run_pages() if "T5" in p], [])

    def test_labels_ignore_parentheses_and_later_sentences(self):
        self.assertEqual(laws_check.labels_of(ES_EN.split("|")[4]), {"CS1"})
        self.assertEqual(laws_check.labels_of("COHERENT (x, T5 y), T5"), {"COHERENT", "T5"})


class Twins(Base):
    def test_label_mismatch(self):
        it = [CAL_IT, ES_IT, HU_IT.replace("TENSION, T5 | T5", "TENSION | T5"), JP_IT]
        probs = self.run_pages(it_rows=it)
        self.assertTrue(any(p.startswith("twins: Hungary") for p in probs), probs)


class Terms(Base):
    def test_broader_italian_term_fails(self):
        it = [CAL_IT.replace("il reato di *murder*", "omicidio"), ES_IT, HU_IT, JP_IT]
        probs = self.run_pages(it_rows=it)
        self.assertTrue(any("'omicidio'" in p for p in probs), probs)
        self.assertTrue(any("lacks '*murder*'" in p for p in probs), probs)

    def test_japan_needs_14_2_in_both(self):
        en = [CAL_EN, ES_EN, HU_EN, JP_EN.replace("; art. 14(2):", ";")]
        probs = self.run_pages(en_rows=en)
        self.assertTrue(any("Japan (EN" in p and "14(2)" in p for p in probs), probs)

    def test_japan_italian_exception_needs_consent_alone(self):
        it = [CAL_IT, ES_IT, HU_IT, JP_IT.replace("solo consenso", "consenso")]
        probs = self.run_pages(it_rows=it)
        self.assertTrue(any("Japan (IT" in p and "solo consenso" in p for p in probs), probs)


class InternalReferences(Base):
    def test_brief_references_fail(self):
        probs = self.run_pages(en_summary=EN_SUMMARY + "\nSee the L5 brief.\n",
                               it_summary=IT_SUMMARY + "\nIndicata nel mandato di L3.\n")
        self.assertTrue(any("'L5 brief'" in p for p in probs), probs)
        self.assertTrue(any("'mandato di L3'" in p for p in probs), probs)


class LivePages(unittest.TestCase):
    def test_owned_rows_and_references_are_clean(self):
        probs = laws_check.check(os.path.dirname(HERE))
        owned = ("Hungary", "Ungheria", "California", "Japan", "Giappone", "brief", "mandato di",
                 "census", "summary", "twins", "terms")
        self.assertEqual([p for p in probs if any(o in p for o in owned)], [], probs)

    def test_whole_check_is_clean(self):
        self.assertEqual(laws_check.check(ROOT), [])


VHEAD = "| System | Proclaimed principle | Rule on abortion | Verdict | Theorem | Verif. |\n|---|---|---|---|---|---|\n"


def vpage(*rows):
    return "intro\n\n" + VHEAD + "".join(r + "\n" for r in rows) + "\nafter\n"


def read(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
        return f.read()


class VerificationCell(unittest.TestCase):
    def check(self, text, only=None):
        return laws_check.verification_problems(text, "p.md", only)

    def test_p_only_passes(self):
        self.assertEqual(self.check(vpage("| X | a | b | CS1 | CS1 | P (CP 1; CP 2) |")), [])

    def test_secondary_provision_fails(self):
        probs = self.check(vpage("| X | a | b | CS1 | CS1 | P (CE 15); S (CP 144 not re-read) |"))
        self.assertEqual(len(probs), 1)
        self.assertIn("names S", probs[0])

    def test_mixed_cell_fails(self):
        probs = self.check(vpage("| X | a | b | COHERENT textually | | P/S (s.4 P; ss.313-317 private database) |"))
        self.assertEqual(len(probs), 1)
        self.assertIn("P/S", probs[0])

    def test_partial_fails_in_both_languages(self):
        self.assertEqual(len(self.check(vpage("| X | a | b | TENSION | | P; partial (art. 3) |"))), 1)
        self.assertEqual(len(self.check(vpage("| X | a | b | TENSION | | P; parziale (art. 3) |"))), 1)

    def test_no_level_p_fails(self):
        probs = self.check(vpage("| X | a | b | C3 | | read at the gazette |"))
        self.assertEqual(len(probs), 1)
        self.assertIn("no level P", probs[0])

    def test_row_without_verdict_is_not_checked(self):
        self.assertEqual(self.check(vpage("| X | a | b | not classified (official text not read) | | S |")), [])
        self.assertEqual(self.check(vpage("| X | a | b | non classificato | | S |")), [])

    def test_codes_containing_s_are_not_levels(self):
        cell = "P (STC 53/1985 FJ 5; s.3(4)(b); ss.88, 89; CS1 basis; U.S.C. 1841); note (d)"
        self.assertEqual(self.check(vpage("| X | a | b | CS1 | CS1 | %s |" % cell)), [])

    def test_broken_row_fails(self):
        probs = self.check(vpage("| X | a | b | CS1 | P |"))
        self.assertEqual(len(probs), 1)
        self.assertIn("columns", probs[0])

    def test_only_restricts(self):
        text = vpage("| X | a | b | CS1 | | S |", "| Y | a | b | CS1 | | P |")
        self.assertEqual(self.check(text, only={"Y"}), [])
        self.assertEqual(len(self.check(text, only={"X"})), 1)


class PublishedRows(unittest.TestCase):
    """The rows the verification check was written for, on the published pages (EN and IT)."""

    def test_spain_israel_india_rows_are_p_only(self):
        only = {"Spain", "Spagna", "Israel", "Israele", "India"}
        for rel in laws_check.PAGES.values():
            rows = laws_check.system_rows(read(rel))
            names = set(c[0] for _, c in rows if c)
            self.assertTrue({"India"} <= names, rel)
            self.assertEqual(laws_check.verification_problems(read(rel), rel, only), [], rel)

    def test_india_cs1_does_not_rest_on_bns_92(self):
        # BNS s.92 needs culpable-homicide circumstances and a quick unborn child: it differs from a
        # medical termination in more than consent, so it cannot be the CS1 comparison.
        for rel in laws_check.PAGES.values():
            rows = dict((c[0], c) for _, c in laws_check.system_rows(read(rel)) if c)
            verdict = rows["India"][3]
            self.assertNotRegex(verdict, r"CS1 \(BNS 92\b", rel)
            self.assertRegex(verdict, r"CS1 \(BNS 89 ", rel)

    def test_cs1_theorem_name_has_no_status_claim(self):
        # The schema has no victim-status predicate, so its name must not claim a status inference.
        lean = read("Proofs/Abortion/Laws.lean")
        self.assertIsNone(re.search(r"\bCS1_status_depends_on_consent\b", lean))
        self.assertRegex(lean, r"theorem CS1_classification_differs_with_consent\b")


class Provisions(unittest.TestCase):
    """The provisions and numbers of a row, compared across the two languages."""

    def test_range_end_after_a_subsection_counts(self):
        self.assertEqual(laws_check.provisions("ss.312(1)-317"), ["312(1)", "317"])
        self.assertNotEqual(laws_check.provisions("ss.312(1)-317"), laws_check.provisions("ss.312(1)-319"))

    def test_letter_of_a_provision_counts(self):
        self.assertNotEqual(laws_check.provisions("art. 243B (2023)"), laws_check.provisions("art. 243A (2023)"))
        self.assertEqual(laws_check.provisions("art. 243B (2023)"), ["2023", "243B"])

    def test_italian_ordinal_range_is_the_same_range(self):
        ordinal = "\u00aa"  # the feminine ordinal sign of `13a-20a settimana`
        self.assertEqual(laws_check.provisions("weeks 13-20"),
                         laws_check.provisions("13%s-20%s settimana" % (ordinal, ordinal)))
        self.assertEqual(laws_check.provisions("weeks 13-20"), laws_check.provisions("13a-20a settimana"))

    def test_italian_ordinal_week_is_its_number(self):
        # guard: the ordinal letter is not read as a lettered provision
        self.assertEqual(laws_check.provisions("week 12"), laws_check.provisions("12a settimana"))
        self.assertEqual(laws_check.provisions("week 12"),
                         laws_check.provisions("12\u00aa settimana"))


class RowBinding(unittest.TestCase):
    """Mutations of the published pages that keep the verdict labels, the theorem cell and the
    verification level, and so must be caught by binding names, provisions and evidence per row."""

    def check_mutated(self, en=lambda t: t, it=lambda t: t):
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "abortion"))
            for (lang, rel), mutate in zip(laws_check.PAGES.items(), (en, it)):
                text = read(rel)
                new = mutate(text)
                with open(os.path.join(d, rel), "w", encoding="utf-8") as f:
                    f.write(new)
            return laws_check.check(d)

    @staticmethod
    def swap_rows(text, a, b):
        lines = text.split("\n")
        ia = next(k for k, l in enumerate(lines) if l.startswith("| %s |" % a))
        ib = next(k for k, l in enumerate(lines) if l.startswith("| %s |" % b))
        la, lb = lines[ia], lines[ib]
        lines[ia] = "| %s |" % b + la[len("| %s |" % a):]
        lines[ib] = "| %s |" % a + lb[len("| %s |" % b):]
        return "\n".join(lines)

    def test_live_pages_pass(self):
        self.assertEqual(self.check_mutated(), [])

    def test_swapped_italian_country_names_fail(self):
        probs = self.check_mutated(it=lambda t: self.swap_rows(t, "Israele", "Nuova Zelanda"))
        self.assertTrue(any("Israel" in p for p in probs), probs)

    def test_reversed_japan_exception_fails(self):
        old = "the woman's consent alone suffices where the spouse is unknown or cannot express a decision"
        new = "the spouse's consent is required even where the spouse is unknown or cannot express a decision"
        self.assertIn(old, read(laws_check.PAGES["en"]))
        probs = self.check_mutated(en=lambda t: t.replace(old, new))
        self.assertTrue(any("Japan" in p for p in probs), probs)

    def test_changed_italian_provision_fails(self):
        probs = self.check_mutated(it=lambda t: t.replace("Legge penale s.313:", "Legge penale s.312:", 1))
        self.assertTrue(any("Israel" in p for p in probs), probs)

    def test_changed_end_of_an_italian_range_fails(self):
        # South Africa's gestational range: both ends are numbers of the row, so 13-20 becoming
        # 13-29 in Italian alone fails
        def edit(t):
            lines = t.split("\n")
            k = next(k for k, l in enumerate(lines) if l.startswith("| Sudafrica |"))
            self.assertIn("settimane 13-20", lines[k])
            lines[k] = lines[k].replace("settimane 13-20", "settimane 13-29", 1)
            return "\n".join(lines)
        probs = self.check_mutated(it=edit)
        self.assertTrue(any("South Africa" in p and "29" in p for p in probs), probs)

    def test_changed_letter_of_an_italian_provision_fails(self):
        # Malta's art. 243B written 243A in Italian alone: the letter is part of the provision
        probs = self.check_mutated(it=lambda t: t.replace("art. 243B (2023)", "art. 243A (2023)", 1))
        self.assertTrue(any("Malta" in p and "243" in p for p in probs), probs)

    def test_removed_ledger_entry_of_a_p_row_fails(self):
        def drop(t):
            return "\n".join(l for l in t.split("\n")
                             if not (l.startswith("| 2026-12-09 | Hungary |") or l.startswith("| 2026-12-09 | Ungheria |")))
        probs = self.check_mutated(en=drop, it=drop)
        self.assertTrue(any("Hungary" in p for p in probs), probs)


if __name__ == "__main__":
    unittest.main()
