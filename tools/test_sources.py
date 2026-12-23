#!/usr/bin/env python3
"""Tests for tools/sources.py (standard library only, no network): python3 -m unittest tools/test_sources.py -v"""
import contextlib
import io
import json
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sources  # noqa: E402
import topics  # noqa: E402

IDS = """id\tkind\tthemes\tpath\ttitle\talias\tdepth\treview\tstatus_note
A0001\targument\tferry\tferry/snippets/A0001.lean\tThe toll\t\t1\tlean\t
F0001\tsource\tferry\tferry/README.md\tRossi 1901, On Tolls (https://example.org/tolls)\t\t\t\t
F0002\tsource\tferry\tferry/README.md\tBianchi 1902, A Reply to Rossi, sentenza n. 5\t\t\t\t
F0003\tsource\tferry\tferry/README.md\tVerdi 1903, Bridges (not read)\t\t\t\t
"""
PAGE = "# Ferry\n\n## Sources\n\n- F0001: Rossi 1901, On Tolls, read at\n  https://example.org/tolls\n- F0002: Bianchi 1902\n"
# one theorem with the comments in a list above it, one with a comment above each premise
SNIPPET = """/- A0001 -/
namespace Ferry

-- T1 (VALID). One line per hypothesis, what it means:
--   fair [Rossi's premise]: every toll is fair (Rossi 1901, page 12, F0001: "all tolls; (F0002) are fair"); that it is daily is RECONSTRUCTED
--   heard [Rossi's premise]: the town agreed (page 3, F0002)
--   link [definition]: RECONSTRUCTED: fair means paid (F0002 does not state it)
--   seen [fact, stipulated]: the ferry runs (condition (a) of section 4, F0001; page 9, F0002)
--   the days (natural numbers) [definition]: there is a first day
/-- A0001 (VALID) -/
theorem T1 (Fair Heard : Prop)
    (fair : Fair)
    (heard : Heard)
    (link : Fair -> Heard)
    (seen : Fair) : Heard := heard

/-- A0001 (VALID) -/
theorem T2 (A B C D E G : Prop)
    -- [fact] the price rose (F0002, 1902; no source given)
    (rose : A)
    -- [fact] the price fell: the harbour office, as cited by F0002
    (fell : B)
    -- fell2 [moral premise] tolls bind
    (fell2 : C)
    -- [Rossi's premise, as Bianchi reports it] both days alike (F0001; F0002)
    (one : forall x : Nat, C) (two : C)
    -- [premise, Verdi 1903 F0003] bridges are free
    (free : D)
    -- [Rossi's premise] as in T1 (F0001)
    (fair : E)
    (bare : G) : A := rose

end Ferry
"""
REPORT = [("T1", p) for p in ("(all together)", "fair", "heard", "link", "seen")] + \
         [("T2", p) for p in ("(all together)", "rose", "fell", "fell2", "one", "two", "free", "fair", "bare", "(unnamed 7: Paid)")]


class Base(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = tmp.name
        for d in ("tools", "docs", "ferry/snippets"):
            os.makedirs(os.path.join(self.root, d))
        self.write("ids.tsv", IDS)
        self.write("ferry/README.md", PAGE)
        self.write("ferry/snippets/A0001.lean", SNIPPET)
        self.write("tools/ablation.tsv", "id\ttopic\tverdict\ttheorem\nA0001\tferry\tVALID\tFerry.T1\nA0001\tferry\tVALID\tFerry.T2\n")
        self.write("tools/ablation-report.tsv", "id\ttopic\tverdict\ttheorem\tpremise\tword\tdetail\n" + "".join(
            f"A0001\tferry\tVALID\tFerry.{t}\t{p}\tNEEDED\t-\n" for t, p in REPORT))
        for page in ("docs/SOURCES.md", "docs/SOURCES.it.md"):
            self.write(page, f"# t\n\n{sources.BEGIN}\n{sources.END}\n")
        self.assertEqual(self.run_tool("--write"), 0)

    def write(self, rel, text):
        with open(os.path.join(self.root, rel), "w", encoding="utf-8") as fh:
            fh.write(text)

    def read(self, rel):
        with open(os.path.join(self.root, rel), encoding="utf-8") as fh:
            return fh.read()

    def change(self, rel, old, new):
        text = self.read(rel)
        self.assertIn(old, text)
        self.write(rel, text.replace(old, new, 1))

    def run_tool(self, *args):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = sources.main([*args, self.root], ["ferry"])
        self.out = out.getvalue()
        return code

    def record(self, theorem, premise):
        for line in self.read("tools/premises.tsv").splitlines()[1:]:
            r = dict(zip(sources.PREMISE_HEADER, line.split("\t")))
            if (r["theorem"], r["premise"]) == ("Ferry." + theorem, premise):
                return r
        self.fail(f"no record of {theorem} {premise}")

    def fails(self, *words):
        self.assertEqual(self.run_tool(), 1, self.out)
        for w in words:
            self.assertIn(w, self.out)


class Reading(Base):
    def status(self, theorem, premise):
        return self.record(theorem, premise)["status"]

    def test_written_files_pass(self):
        self.assertEqual(self.run_tool(), 0, self.out)

    def test_statuses(self):
        want = {("T1", "fair"): "stated by the source", ("T1", "heard"): "attributed by one source to another",
                ("T1", "link"): "reconstructed by us", ("T1", "seen"): "fact with a source",
                ("T1", "the days (natural numbers)"): "definition",
                ("T2", "rose"): "fact without a source", ("T2", "fell"): "attributed by one source to another",
                ("T2", "fell2"): "not stated",
                ("T2", "one"): "attributed by one source to another", ("T2", "two"): "attributed by one source to another", ("T2", "bare"): "not stated", ("T2", "(unnamed 7: Paid)"): "not stated"}
        self.assertEqual({k: self.status(*k) for k in want}, want)

    def test_a_source_nobody_opened_states_nothing(self):
        self.assertEqual(self.status("T2", "free"), "not stated")

    def test_reconstructed_part_is_kept_and_followed_through_as_in(self):
        self.assertEqual(self.record("T1", "fair")["reconstructed"], "in part")
        self.assertEqual(self.record("T2", "fair")["reconstructed"], "in part")
        self.assertEqual(self.record("T1", "link")["reconstructed"], "whole")

    def test_passages(self):
        self.assertEqual(self.record("T1", "fair")["passage"], "F0001: page 12")
        self.assertEqual(self.record("T1", "seen")["passage"], "F0001: condition (a) of section 4 | F0002: page 9")
        self.assertEqual(self.record("T2", "rose")["passage"], "")

    def test_a_section_after_an_id_is_not_that_of_the_next_id(self):
        self.assertEqual(sources.passages("(F0001 sec. 1.3.1, F0002: the claim)"), {"F0001": ["sec. 1.3.1"], "F0002": []})

    def test_an_id_inside_a_quotation_is_not_a_source(self):
        self.assertEqual(self.record("T1", "fair")["sources"], "F0001")

    def test_counts_open_with_not_stated(self):
        self.run_tool()
        line = next(l for l in self.out.splitlines() if l.startswith("ferry:"))
        self.assertRegex(line, r"^ferry: 14 premises of 2 theorems; not stated 4 ")


class Named(Base):
    def test_two_holders_of_one_premise(self):
        register = {"F0001": "Mill 1859, On Liberty", "F0002": "Bentham 1789, An Introduction"}
        both = ["Mill's premise", "Bentham's premise"]
        self.assertEqual(sources.status(both, "", False, ["F0001", "F0002"], register), sources.STATED)
        self.assertEqual(sources.status(both, "", False, ["F0001"], register), sources.ATTRIBUTED)

    def test_a_source_of_the_other_repository_is_known(self):
        self.change("ferry/snippets/A0001.lean", "as cited by F0002", "as cited by F0101")
        self.fails("UNKNOWN SOURCE F0101")
        os.makedirs(os.path.join(self.root, "other"))
        keys = "\nid_floor\t0\nelsewhere\t{}\n"
        self.write("repo.tsv", "name\tferry\nurl\thttps://github.com/x/ferry" + keys.format("other/ids.tsv"))
        self.write("other/repo.tsv", "name\tother\nurl\thttps://github.com/x/other" + keys.format("-"))
        self.write("other/ids.tsv", IDS.splitlines()[0] + "\nF0101\tsource\tclassics\tclassics/README.md\tA book\t\t\t\t\n")
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertNotIn("F0101", self.read("tools/sources.tsv"))
        self.assertEqual(self.run_tool(), 0, self.out)


class Page(Base):
    def test_rows_of_the_page_have_five_cells(self):
        text = sources.page_block(sources.premise_records(self.root, sources.Register(self.root), ["ferry"])[0], "en", "F0002")
        rows = [l for l in text.splitlines() if l.startswith("| A0001")]
        self.assertTrue(rows)
        self.assertEqual({l.count("|") for l in rows}, {6}, rows)
        self.assertIn("| A0001 | `T2` | `rose` | fact without a source | F0002, no passage given |", rows)

    def test_the_questions(self):
        self.assertEqual(self.run_tool("on", "F0002"), 0)
        rest, ours = self.out.split("reconstructed by us, ")
        self.assertIn("heard", rest)
        self.assertNotIn("link", rest)
        self.assertIn("link", ours)
        self.assertEqual(self.run_tool("without"), 0)
        self.assertIn("rose", self.out)
        self.assertNotIn("fair", self.out)


class Failures(Base):
    def test_unknown_source_id(self):
        self.change("ferry/snippets/A0001.lean", "as cited by F0002", "as cited by F0999")
        self.fails("ferry/snippets/A0001.lean:21: UNKNOWN SOURCE", "F0999")

    def test_unknown_source_id_is_not_written_away(self):
        self.change("ferry/snippets/A0001.lean", "as cited by F0002", "as cited by F0999")
        self.run_tool("--write")
        self.fails("UNKNOWN SOURCE")

    def test_premise_without_record(self):
        lines = self.read("tools/premises.tsv").splitlines(True)
        self.write("tools/premises.tsv", "".join(l for l in lines if "\theard\t" not in l))
        self.fails("ferry/snippets/A0001.lean:6: NO RECORD", "heard")

    def test_tag_changed_in_the_comment_only(self):
        self.change("ferry/snippets/A0001.lean", "heard [Rossi's premise]", "heard [definition]")
        self.fails("ferry/snippets/A0001.lean:6: CHANGED", "tag", "definition")

    def test_wording_changed_in_the_comment_only(self):
        self.change("ferry/snippets/A0001.lean", "the price rose", "the price doubled")
        self.fails("ferry/snippets/A0001.lean:19: CHANGED", "comment")

    def test_status_changed_in_the_record_only(self):
        self.change("tools/premises.tsv", "reconstructed by us", "stated by the source")
        self.fails("CHANGED", "status")

    def test_duplicate_record(self):
        lines = self.read("tools/premises.tsv").splitlines(True)
        self.write("tools/premises.tsv", "".join(lines + lines[1:2]))
        self.fails(f"tools/premises.tsv:{len(lines) + 1}: DUPLICATE")

    def test_record_of_no_premise(self):
        self.change("tools/premises.tsv", "\tbare\t", "\tbear\t")
        self.fails("NO PREMISE", "bear", "NO RECORD")

    def test_comment_of_no_premise(self):
        self.change("ferry/snippets/A0001.lean", "--   heard [", "--   herd [")
        self.fails("ferry/snippets/A0001.lean:6: NO SUCH PREMISE", "herd")

    def test_stale_export(self):
        self.change("docs/sources.json", '"page 12"', '"page 13"')
        self.fails("docs/sources.json: STALE")

    def test_stale_page(self):
        self.change("docs/SOURCES.it.md", sources.BEGIN, sources.BEGIN + "\nx")
        self.fails("docs/SOURCES.it.md: STALE")

    def test_theorem_not_in_the_snippet(self):
        self.change("ferry/snippets/A0001.lean", "theorem T2", "theorem T3")
        self.fails("NO THEOREM", "Ferry.T2")


class Documents(Base):
    def edit(self, fid, **fields):
        lines = self.read("tools/sources.tsv").splitlines()
        for i, l in enumerate(lines):
            if l.startswith(fid + "\t"):
                r = dict(zip(sources.SOURCE_HEADER, l.split("\t")))
                r.update(fields)
                lines[i] = "\t".join(r[k] for k in sources.SOURCE_HEADER)
        self.write("tools/sources.tsv", "\n".join(lines) + "\n")

    def test_first_record(self):
        export = json.loads(self.read("docs/sources.json"))
        self.assertEqual([s["id"] for s in export["sources"]], ["F0001", "F0002", "F0003"])
        self.assertEqual(export["sources"][0]["address"], "https://example.org/tolls")
        self.assertEqual([s["read"] for s in export["sources"]], ["", "", "no"])

    def test_words_the_repository_does_not_have(self):
        self.edit("F0001", author="Rossini")
        self.fails("tools/sources.tsv:2: NOT IN THE REPOSITORY", "Rossini")

    def test_words_it_has_survive_a_rewrite(self):
        self.edit("F0002", kind="sentenza")
        self.assertEqual(self.run_tool("--write"), 0)
        self.assertEqual(self.run_tool(), 0, self.out)
        self.assertIn("\tsentenza\t", self.read("tools/sources.tsv"))

    def test_external_identifier_needs_its_date_and_form(self):
        self.edit("F0001", external="doi:10.1000/1")
        self.fails("tools/sources.tsv:2: EXTERNAL ID")
        self.edit("F0001", external="10.1000/1", opened="2026-12-23")
        self.fails("EXTERNAL ID")
        self.edit("F0001", external="doi:10.1000/1", opened="2026-12-23")
        self.assertEqual(self.run_tool("--write"), 0)
        self.assertEqual(self.run_tool(), 0, self.out)

    def test_source_without_record(self):
        self.write("ids.tsv", IDS + "F0004\tsource\tferry\tferry/README.md\tNeri 1904\t\t\t\t\n")
        self.fails("F0004", "NO RECORD")


class Configured(Base):
    """The covered topics are those of topics.tsv."""

    def run_configured(self, covered, *args):
        row = ["ferry", "Lib/Ferry", "ferry/README.md", "ferry/README.it.md", "-", "items", "standard", "-",
               "no", "section", "no", covered]
        self.write("topics.tsv", "\t".join(topics.FIELDS) + "\n" + "\t".join(row) + "\n")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = sources.main([*args, self.root])
        return code, out.getvalue()

    def test_a_declared_topic_is_checked(self):
        self.assertEqual(self.run_configured("yes")[0], 0)
        self.change("tools/premises.tsv", "\tbare\t", "\tbear\t")
        code, out = self.run_configured("yes")
        self.assertEqual(code, 1, out)
        self.assertIn("NO PREMISE", out)

    def test_records_left_without_a_covered_topic_fail(self):
        code, out = self.run_configured("no")
        self.assertEqual(code, 1, out)
        self.assertIn("and no topic of topics.tsv is under this check", out)

    def test_no_covered_topic_says_so_and_passes(self):
        path = os.path.join(self.root, "tools/premises.tsv")
        with open(path, encoding="utf-8") as f:
            head = f.readline()
        with open(path, "w", encoding="utf-8") as f:
            f.write(head)
        before = self.read("tools/premises.tsv")
        for args in ((), ("--write",), ("without",)):
            self.assertEqual(self.run_configured("no", *args),
                             (0, "sources: no topic of topics.tsv is under this check, nothing to do\n"))
        self.assertEqual(self.read("tools/premises.tsv"), before)

    def test_no_configuration_fails(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(sources.main([self.root]), 1)
        self.assertIn("topics.tsv", out.getvalue())


class Repository(unittest.TestCase):
    def test_the_repository_passes(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(sources.main([]), 0, out.getvalue())



class ConditionOfTheCase(Base):
    OLD, NEW = "-- fell2 [moral premise] tolls bind", "-- fell2 [condition of the case] the case considered: tolls bind; no text named"

    def edit(self, new):
        self.write("ferry/snippets/A0001.lean", SNIPPET.replace(self.OLD, new))

    def test_it_has_a_status_and_a_column_of_its_own(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertNotIn(sources.CASE, self.read("docs/SOURCES.md") + self.read("docs/sources.json"))
        self.edit(self.NEW)
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertIn("fell2\tcondition of the case\tcondition of the case\t", self.read("tools/premises.tsv"))
        self.assertIn("| condition of the case | total |", self.read("docs/SOURCES.md"))
        self.assertIn("| condizione del caso | totale |", self.read("docs/SOURCES.it.md"))
        self.assertIn("condition of the case 1", self.out)
        self.assertEqual(self.run_tool(), 0, self.out)

    def test_it_names_no_text(self):
        self.edit("-- fell2 [condition of the case] tolls bind (F0001)")
        self.assertEqual(self.run_tool("--write"), 1)
        self.assertIn("NAMES A TEXT", self.out)


class ItalianTitle(Base):
    def test_the_column_is_kept_and_its_words_must_be_in_the_repository(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertNotIn("title_it", self.read("tools/sources.tsv"))
        rows = self.read("tools/sources.tsv").splitlines()
        self.write("ferry/README.it.md", "# T\n\n- F0001: Rossi, I pedaggi\n")
        for title, code in (("Rossi 1901, I pedaggi", 0), ("Rossi 1901, I ponti", 1)):
            with self.subTest(title):
                self.write("tools/sources.tsv", "\n".join([rows[0] + "\ttitle_it"] + [r + "\t" + (title if r.startswith("F0001") else "") for r in rows[1:]]) + "\n")
                self.assertEqual(self.run_tool("--write"), code, self.out)
                self.assertIn("\t" + title, self.read("tools/sources.tsv"))
        self.assertIn("NOT IN THE REPOSITORY: title_it of F0001", self.out)


if __name__ == "__main__":
    unittest.main()
