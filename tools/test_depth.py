#!/usr/bin/env python3
"""Tests for tools/depth.py (standard library only): python3 -m unittest tools/test_depth.py -v

A minimal repository with its own topics.tsv: `classics` (agree column), `vagueness` (calibration and
premise-source sections) and two empty topics, checking each depth criterion, the cumulative scale and the status line."""
import os
import re
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
DEPTH = os.path.join(HERE, "depth.py")
HEADER = "id\tkind\tthemes\tpath\ttitle\talias\n"
TOPICS_HEADER = ("topic\tlean\tpage_en\tpage_it\theading\tnoun\ttable\tlaws\tpairs\tcalibration\t"
                 "quotes\tsources\n")


def topic_row(topic, page="README", table="standard", pairs="no", calibration="section"):
    return "\t".join([topic, "Lib/" + topic, f"{topic}/{page}.md", f"{topic}/{page}.it.md", "-", "items",
                      table, "-", pairs, calibration, "no", "no"]) + "\n"



def write(root, rel, text=""):
    path = os.path.join(root, rel)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


TAGGED = "\n".join([
    "theorem t",
    "    -- [definition] a heap",
    "    -- [moral premise] something",
    "    -- [fact] grains exist (Williamson 1994)",
    "    (h : True) : True := h",
])
UNSOURCED = "theorem t\n    --   kills [fact]: it kills\n    (kills : True) : True := kills\n"


class Repo:
    def __init__(self):
        self.tmp = tempfile.TemporaryDirectory()
        r = self.root = self.tmp.name
        # classics: A0001 tagged + objection row + formal calibration -> 4
        #           A0002 untagged + informal calibration -> 1
        #           A0003 tagged, unsourced fact -> 1
        write(r, "classics/snippets/A0001.lean", TAGGED)
        write(r, "classics/snippets/A0002.lean", "theorem u (h : True) : True := h\n")
        write(r, "classics/snippets/A0003.lean", UNSOURCED)
        write(r, "classics/README.md", "\n".join([
            "# Classics", "",
            "| id | argument | our verdict | published verdict | agree | source |",
            "|---|---|---|---|---|---|",
            "| A0001 (was K1) | an argument | VALID (`t`) | valid | yes (machine-checked) | X 2014 |",
            "| A0002 (was K2) | the objection to A0001 | VALID | valid | yes (informal verdict); NEW formal work | Y |",
            "| A0003 (was K3) | another | VALID | valid | outcome only | Z |",
            "",
        ]))
        # vagueness: A0004 untagged but sourced on the page, calibrated, no objection -> 2
        write(r, "vagueness/snippets/A0004.lean", "theorem v (h : True) : True := h\n")
        write(r, "vagueness/README.md", "\n".join([
            "# Vagueness", "",
            "| id | premise set | verdicts | premise that decides |",
            "|---|---|---|---|",
            "| A0004 (was V1) | classical | INCONSISTENT | none |",
            "",
            "### Premises in words and their sources", "",
            "- **Base (A0004)**: as SEP section 2 gives it.",
            "",
            "## Calibration", "",
            "- **Paper 2019**: A0004 reproduces Theorem 1.3.",
            "  **Agrees.**",
            "- **SEP** (informal): A0004 again. Agrees.",
            "",
        ]))
        # a topic whose table is on a page of its own, and one that pairs a thesis with its answer
        write(r, "stances/POSITIONS.md", "# T\n")
        write(r, "paired/README.md", "# T\n\ntext\n")
        write(r, "stances/README.md", "# T\n\ntext\n")
        for t in ("classics", "vagueness", "stances", "paired"):
            write(r, f"{t}/README.it.md", "# T\n\ntesto\n")
        write(r, "topics.tsv", TOPICS_HEADER + topic_row("classics", calibration="agree")
              + topic_row("vagueness") + topic_row("stances", page="POSITIONS", table="positions")
              + topic_row("paired", pairs="yes"))
        rows = [
            "A0001\targument\tclassics\tclassics/snippets/A0001.lean\ta\tK1",
            "A0002\targument\tclassics\tclassics/snippets/A0002.lean\tb\tK2",
            "A0003\targument\tclassics\tclassics/snippets/A0003.lean\tc\tK3",
            "A0004\targument\tvagueness\tvagueness/snippets/A0004.lean\td\tV1",
            "F0001\tsource\tclassics\tclassics/README.md\ta book\t",
        ]
        write(r, "ids.tsv", HEADER + "\n".join(rows) + "\n")

    def run(self, *args):
        env = dict(os.environ, TOLLENS_IDS_ROOT=self.root)
        return subprocess.run([sys.executable, DEPTH] + list(args), capture_output=True, text=True, env=env)

    def registry(self):
        with open(os.path.join(self.root, "ids.tsv"), encoding="utf-8") as f:
            return {l.split("\t")[0]: l.rstrip("\n").split("\t") for l in f.readlines()[1:]}


class DepthTest(unittest.TestCase):
    def setUp(self):
        self.r = Repo()

    def tearDown(self):
        self.r.tmp.cleanup()

    def test_derive_levels(self):
        self.assertEqual(self.r.run("derive").returncode, 1)  # no columns yet
        p = self.r.run("derive", "--write")
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        reg = self.r.registry()
        self.assertEqual([reg[i][6] for i in ("A0001", "A0002", "A0003", "A0004")], ["4", "1", "1", "2"])
        self.assertEqual(reg["A0001"][7:], ["lean", "all four criteria met"])
        self.assertIn("premises not tagged", reg["A0002"][8])
        self.assertIn("informal", reg["A0002"][8])
        self.assertIn("1 [fact] premise(s) without a source on their line (kills)", reg["A0003"][8])
        self.assertIn("outcome only", reg["A0003"][8])
        self.assertIn("3 not met", reg["A0004"][8])
        self.assertIn("4 met", reg["A0004"][8])
        self.assertEqual(reg["F0001"][6:], ["", "", ""])
        self.assertEqual(self.r.run("derive").returncode, 0)

    def test_removing_a_fact_comment_never_helps(self):
        # A0003: `kills` is tagged [fact] without a source; deleting only that comment line must
        # not turn the criterion into "every fact sourced": the premise is then untagged
        base = ("-- t (INCONSISTENT). One line per hypothesis, what it means:\n"
                "--   rule [moral premise]: never permissible\n"
                "--   kills [fact]: it kills\n"
                "theorem t (P : Prop) (rule : P -> False) (kills : P) : False := rule kills\n")
        path = os.path.join(self.r.root, "classics/snippets/A0003.lean")
        for text, want in ((base, "without a source on their line (kills)"),
                           (base.replace("--   kills [fact]: it kills\n", ""), "without a tag line (kills)")):
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            self.r.run("derive", "--write")
            self.assertIn(want, self.r.registry()["A0003"][8])

    def test_fact_tag_of_another_theorem_does_not_cover_a_deleted_one(self):
        # two theorems share the binder name `claim`; the first one's facts are sourced, the
        # second one's `claim` is not. Deleting only the second `claim` comment must leave the
        # premise untagged, not borrow the first theorem's tag line and read "every fact sourced"
        base = ("-- a (INCONSISTENT). One line per hypothesis, what it means:\n"
                "--   claim [fact]: the first claim, per F0001\n"
                "--   no [moral premise]: the first claim is never permissible\n"
                "theorem a (P : Prop) (claim : P) (no : P -> False) : False := no claim\n"
                "-- b (INCONSISTENT). One line per hypothesis, what it means:\n"
                "--   fetus [fact]: the fetus grows, per F0001\n"
                "--   claim [fact]: the second claim\n"
                "theorem b (Q : Prop) (fetus : Q) (claim : Q -> False) : False := claim fetus\n")
        path = os.path.join(self.r.root, "classics/snippets/A0003.lean")
        cut = base.replace("--   claim [fact]: the second claim\n", "")
        for text, want in ((base, "without a source on their line (claim)"), (cut, "without a tag line (")):
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            self.r.run("derive", "--write")
            note = self.r.registry()["A0003"][8]
            self.assertIn(want, note)
            self.assertNotIn("every fact sourced", note)

    def premise_criterion(self, text):
        """(depth, note) of A0003 (classics, no objection: depth 2 iff criterion 2 is met) with
        `text` as its snippet."""
        write(self.r.root, "classics/snippets/A0003.lean", text)
        self.r.run("derive", "--write")
        row = self.r.registry()["A0003"]
        return row[6], row[8]

    def test_modifier_does_not_hide_an_untagged_premise(self):
        # a theorem behind a modifier or an attribute is checked like a plain one: deleting the
        # comment of its unsourced fact leaves the premise untagged
        for prefix in ("protected theorem", "@[simp] theorem", "@[simp]\ntheorem", "private theorem"):
            text = ("--   rule [moral premise]: never permissible\n"
                    f"{prefix} t (P : Prop) (rule : P -> False) (kills : P) : False := rule kills\n")
            depth, note = self.premise_criterion(text)
            self.assertEqual(depth, "1", prefix + ": " + note)
            self.assertIn("without a tag line (kills)", note, prefix)

    def test_same_short_name_in_two_namespaces_checked_on_its_own_binders(self):
        # two `result` theorems in two namespaces: the second one's `claim` has no tag line and
        # must not borrow the first one's
        text = ("namespace N1\n"
                "--   claim [fact]: the first claim, per F0001\n"
                "theorem result (P : Prop) (claim : P) : P := claim\n"
                "end N1\n"
                "namespace N2\n"
                "theorem result (P : Prop) (claim : P) : P := claim\n"
                "end N2\n")
        depth, note = self.premise_criterion(text)
        self.assertEqual(depth, "1", note)
        self.assertIn("without a tag line (claim)", note)

    def test_tag_beside_its_binder_counts(self):
        # a tag line written just above the binder it documents, inside the declaration
        text = ("theorem t (P : Prop)\n"
                "    -- rule [moral premise]: never permissible\n"
                "    (rule : P -> False)\n"
                "    --   kills [fact]: it kills, per F0001\n"
                "    (kills : P) : False := rule kills\n")
        depth, note = self.premise_criterion(text)
        self.assertEqual(depth, "2", note)
        self.assertNotIn("2 not met", note)

    def test_tag_beside_a_binder_of_the_theorem_before_does_not_count(self):
        # guard of the binder window: a tag beside the binders of `first` is not a tag of `second`
        text = ("theorem first (P : Prop)\n"
                "    --   claim [fact]: the first claim, per F0001\n"
                "    (claim : P) : P := claim\n"
                "theorem second (Q : Prop) (claim : Q) : Q := claim\n")
        depth, note = self.premise_criterion(text)
        self.assertEqual(depth, "1", note)
        self.assertIn("without a tag line (claim)", note)

    def test_unregistered_source_id_is_not_a_source(self):
        # F0001 is registered in the miniature ids.tsv, F9999 is not
        base = ("--   kills [fact]: it kills ({src})\n"
                "theorem t (P : Prop) (kills : P) : P := kills\n")
        depth, note = self.premise_criterion(base.format(src="F0001"))
        self.assertEqual(depth, "2", note)
        depth, note = self.premise_criterion(base.format(src="F9999"))
        self.assertEqual(depth, "1", note)
        self.assertIn("without a source on their line (kills)", note)

    def test_derive_detects_drift(self):
        self.r.run("derive", "--write")
        path = os.path.join(self.r.root, "ids.tsv")
        with open(path, encoding="utf-8") as f:
            text = f.read()
        with open(path, "w", encoding="utf-8") as f:
            f.write(text.replace("\tK2\t1\t", "\tK2\t3\t"))
        p = self.r.run("derive")
        self.assertEqual(p.returncode, 1)
        self.assertIn("A0002: ids.tsv has depth=3", p.stdout)

    def test_status_lines(self):
        self.r.run("derive", "--write")
        self.assertEqual(self.r.run("line", "classics").stdout.strip(),
                         "Status of the analysis: depth 4: 1 row, 1: 2 (criteria met on their own, of 3 rows: "
                         "every premise sourced 1, objections and replies 2, calibrated against a published "
                         "result 1); review: machine-checked; "
                         "human review: none yet; peer review: none; breadth: not yet measured.")
        # the Italian line carries the same numbers, in the same order, as the English one
        en = self.r.run("line", "classics").stdout
        it = self.r.run("line", "classics", "it").stdout
        self.assertIn("profondit" + chr(0xE0) + " 4: 1 ", it)
        self.assertEqual(re.findall(r"\d+", it), re.findall(r"\d+", en))
        self.assertEqual(self.r.run("lines").returncode, 1)
        self.assertEqual(self.r.run("lines", "--write").returncode, 0)
        self.assertEqual(self.r.run("lines").returncode, 0)
        with open(os.path.join(self.r.root, "classics/README.md"), encoding="utf-8") as f:
            self.assertEqual(f.read().split("\n")[:3],
                             ["# Classics", "", self.r.run("line", "classics").stdout.strip()])
        # writing twice replaces the line, it does not add a second one
        self.r.run("lines", "--write")
        with open(os.path.join(self.r.root, "classics/README.md"), encoding="utf-8") as f:
            self.assertEqual(f.read().count("Status of the analysis:"), 1)

    def add(self, aid, topic, alias, snippet_text):
        write(self.r.root, f"{topic}/snippets/{aid}.lean", snippet_text)
        with open(os.path.join(self.r.root, "ids.tsv"), "a", encoding="utf-8") as f:
            f.write(f"{aid}\targument\t{topic}\t{topic}/snippets/{aid}.lean\tx\t{alias}\n")

    def test_page_prose_calling_a_comparison_informal_blocks_calibration(self):
        # ADR 0001 rule 3: the agree cell says yes, but the page prose above the table calls the
        # comparison of that row informal (a range, then a clause with no id continuing it)
        page = os.path.join(self.r.root, "classics/README.md")
        with open(page, encoding="utf-8") as f:
            text = f.read()
        prose = ("# Classics\n\nA0005-A0006 (two arguments; one more) are new formal work: no machine-checked\n"
                 "formalization of either was found. The column reports the informal verdicts.\n\n"
                 "A0007 agrees with a machine-checked formalization (Lean 4, 2026).\n\n")
        rows = "".join(f"| {a} (was K{k}) | x | VALID (`t`) | valid | yes | Y |\n"
                       for a, k in (("A0005", 5), ("A0006", 6), ("A0007", 7)))
        with open(page, "w", encoding="utf-8") as f:
            f.write(text.replace("# Classics\n\n", prose).replace("| A0003", rows + "| A0003"))
        for a, k in (("A0005", 5), ("A0006", 6), ("A0007", 7)):
            self.add(a, "classics", f"K{k}", TAGGED)
        self.r.run("derive", "--write")
        reg = self.r.registry()
        self.assertIn("4 not met: the page calls the comparison informal", reg["A0005"][8])
        self.assertIn("4 not met: the page calls the comparison informal", reg["A0006"][8])
        self.assertNotIn("informal", reg["A0007"][8])
        self.assertEqual(reg["A0001"][6], "4")

    def test_objection_stated_by_a_snippet_theorem(self):
        # criterion 3 from a theorem whose doc comment says, first, that it is the objection;
        # a reply mentioned later in another doc comment does not count
        self.add("A0005", "vagueness", "V2", TAGGED + "\n/-- A0005 (INCONSISTENT) The objection: no witness.\n"
                 "More text. -/\ntheorem w_fails : True := trivial\n")
        self.add("A0006", "vagueness", "V3", TAGGED + "\n/-- A model. The same as the reply of A0005. -/\n"
                 "def m : Nat := 0\n/-- A0006 (VALID) a theorem. -/\ntheorem s : True := trivial\n")
        self.r.run("derive", "--write")
        reg = self.r.registry()
        self.assertEqual(reg["A0005"][6], "3")  # tagged premises and the objection theorem
        self.assertEqual(reg["A0006"][6], "2")
        self.assertIn("3 not met", reg["A0006"][8])

    def test_a_pair_counts_only_where_the_topic_declares_pairs(self):
        row = "| id | a | b |\n|---|---|---|\n| %s | E7 / C7 | VALID |\n"
        for aid, topic in (("A0005", "paired"), ("A0006", "stances")):
            page = topic + ("/POSITIONS.md" if topic == "stances" else "/README.md")
            write(self.r.root, page, "# T\n\n" + row % aid)
            self.add(aid, topic, "", TAGGED)
        self.r.run("derive", "--write")
        reg = self.r.registry()
        self.assertEqual((reg["A0005"][6], reg["A0006"][6]), ("3", "2"))

    def test_agree_column_counts_only_where_the_topic_declares_it(self):
        with open(os.path.join(self.r.root, "topics.tsv"), encoding="utf-8") as f:
            text = f.read()
        write(self.r.root, "topics.tsv", text.replace("\tagree\t", "\tsection\t"))
        self.r.run("derive", "--write")
        self.assertIn("4 not met: no calibration", self.r.registry()["A0001"][8])

    def test_topics_and_their_order_come_from_the_file(self):
        self.r.run("derive", "--write")
        self.assertIn("status lines: 8 pages, 8 problem(s)", self.r.run("lines").stdout)
        self.assertEqual(self.r.run("line", "unknown").returncode, 2)
        os.remove(os.path.join(self.r.root, "topics.tsv"))
        p = self.r.run("lines")
        self.assertEqual(p.returncode, 1)
        self.assertIn("topics.tsv", p.stdout + p.stderr)
        self.assertNotIn("Traceback", p.stderr)

    def test_an_argument_of_no_declared_topic_fails(self):
        self.add("A0005", "other", "", TAGGED)
        p = self.r.run("derive")
        self.assertEqual(p.returncode, 1)
        self.assertIn("A0005 lies in other/, which is no declared topic", p.stdout + p.stderr)
        self.assertNotIn("Traceback", p.stderr)

    def test_review_needs_an_evidence_row(self):
        self.r.run("derive", "--write")
        path = os.path.join(self.r.root, "ids.tsv")
        with open(path, encoding="utf-8") as f:
            text = f.read()
        with open(path, "w", encoding="utf-8") as f:
            f.write(text.replace("\tK1\t4\tlean\t", "\tK1\t4\thuman\t"))
        p = self.r.run("derive")
        self.assertEqual(p.returncode, 1)
        self.assertIn("A0001: ids.tsv has depth=4 review=human, derived depth=4 review=lean", p.stdout)
        write(self.r.root, "tools/reviews.tsv", "id\treview\tevidence\nA0001\thuman\tsources read, 2026\n")
        self.assertEqual(self.r.run("derive").returncode, 0)


class RecordedFacts(unittest.TestCase):
    """Criterion 2 reads tools/premises.tsv too: a fact recorded without a source fails it, however the row met it."""
    HEAD = "id\ttopic\ttheorem\tpremise\ttag\tstatus\treconstructed\tsources\tpassage\tcomment\n"

    def setUp(self):
        self.r = Repo()

    def tearDown(self):
        self.r.tmp.cleanup()

    def depths(self, *rows):
        write(self.r.root, "tools/premises.tsv", self.HEAD + "".join("\t".join(r) + "\n" for r in rows))
        p = self.r.run("derive", "--write")
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.out = p.stdout
        return {k: (v[6], v[8]) for k, v in self.r.registry().items() if k.startswith("A")}

    @staticmethod
    def row(aid, premise, tag, status, sources=""):
        return (aid, "vagueness", "V.v", premise, tag, status, "", sources, "", "words")

    def test_a_fact_without_a_source_fails_a_row_sourced_on_its_page(self):
        depth, note = self.depths(self.row("A0004", "h", "fact", "fact without a source"))["A0004"]
        self.assertEqual(depth, "1")
        self.assertIn("2 not met: 1 premise(s) recorded as a fact without a source (h)", note)

    def test_a_fact_without_a_source_fails_a_row_sourced_by_its_tags(self):
        got = self.depths(self.row("A0001", "h", "fact", "fact without a source", "F0001"), self.row("A0001", "h", "fact", "fact without a source"))
        self.assertEqual(got["A0001"][0], "1")
        self.assertIn("1 premise(s) recorded as a fact without a source (h)", got["A0001"][1])
        self.assertEqual(got["A0004"][0], "2")

    def test_a_declared_condition_of_the_case_does_not(self):
        for tag, status in (("fact, stipulated", "fact without a source"), ("condition of the case", "condition of the case")):
            with self.subTest(tag):
                self.assertEqual(self.depths(self.row("A0004", "h", tag, status))["A0004"][0], "2")

    def test_the_other_two_groups_are_counted_and_change_nothing(self):
        got = self.depths(self.row("A0004", "h", "interpretive premise", "reconstructed by us"), self.row("A0001", "h", "Hume's premise", "not stated"),
                          self.row("A0001", "g", "definition", "reconstructed by us"), self.row("A0001", "k", "moral premise", "not stated"))
        self.assertEqual((got["A0001"][0], got["A0004"][0]), ("4", "2"))
        self.assertIn("counted, not a criterion: 1 row(s) with a premise reconstructed by us under another tag than definition or moral premise (A0004)", self.out)
        self.assertIn("counted, not a criterion: 1 row(s) with a premise whose source is not stated under another tag than definition or moral premise (A0001)", self.out)

    def test_the_tag_counts_as_a_kind(self):
        write(self.r.root, "classics/snippets/A0002.lean", "theorem u\n    -- h [condition of the case] the case considered; no text named\n    (h : True) : True := h\n")
        self.assertIn("4 not met", self.depths()["A0002"][1])
        self.assertNotIn("2 not met", self.depths()["A0002"][1])


class ReadmeSourceClaim(unittest.TestCase):
    """The root README states what ids.tsv records: while a row's status note reports a premise
    without a tag line or a fact without a source, the README does not say that every empirical
    premise is tagged and sourced, and it says what depth 2 needs."""

    def test_readme_matches_the_status_notes(self):
        root = os.path.dirname(HERE)
        with open(os.path.join(root, "ids.tsv"), encoding="utf-8") as f:
            notes = [l.rstrip("\n").split("\t")[8] for l in f.readlines()[1:] if l.count("\t") >= 8]
        gaps = [n for n in notes if re.search(r"without a source on their line|without a tag line"
                                              r"|premises not tagged", n)]
        if not gaps:
            self.skipTest("no row records an untagged or unsourced premise")
        overclaims = {"README.md": [r"(?i)empirical premises are tagged and sourced",
                                    r"(?i)empirical premises carry their source"],
                      "README.it.md": [r"(?i)premesse empiriche sono etichettate e corredate di fonte",
                                       r"(?i)premesse empiriche riportano la loro fonte"]}
        gap_named = {"README.md": ["not every one is tagged and sourced yet", "depth 2"],
                     "README.it.md": ["non tutte sono ancora etichettate e corredate di fonte",
                                      "profondit\u00e0 2"]}
        for rel in overclaims:
            with open(os.path.join(root, rel), encoding="utf-8") as f:
                text = " ".join(f.read().split())
            for pat in overclaims[rel]:
                self.assertNotRegex(text, pat, rel)
            for phrase in gap_named[rel]:
                self.assertIn(phrase, text, rel)

    def test_readme_names_the_topic_page_path(self):
        # a row credited by a source bullet of its topic page may keep a [fact] line with no source of
        # its own: while such a row exists, the README states both ways to depth 2
        sys.path.insert(0, HERE)
        import depth
        known, loose = depth.source_ids(), []
        for aid, topic in sorted(depth.arguments().items()):
            bullets = depth.section_bullets(topic, lambda h: "premises" in h and "source" in h)
            if not depth.named_in(aid, bullets):
                continue
            for line in depth.snippet(aid, topic).splitlines():
                m = depth.TAG_RE.search(line)
                if m and (m.group(1) == "fact" or m.group(1).startswith("EMPIRICAL")) \
                        and not depth.sourced(line, known):
                    loose.append(aid)
                    break
        if not loose:
            self.skipTest("no row credited by its topic page keeps an unsourced fact line")
        root = os.path.dirname(HERE)
        wording = {"README.md": ("only when each `[fact]` tag line", "Premises in words and their sources"),
                   "README.it.md": ("solo quando ogni riga di etichetta `[fact]`",
                                    "Le premesse in parole e le loro fonti")}
        for rel, (gone, named) in wording.items():
            with open(os.path.join(root, rel), encoding="utf-8") as f:
                text = " ".join(f.read().split())
            self.assertNotIn(gone, text, f"{rel}: {len(loose)} rows at depth 2 keep an unsourced fact line")
            self.assertIn(named, text, rel)


class LiveRowsTest(unittest.TestCase):
    """The three rows of finding 11 on the repository itself (ADR 0001 rule 3)."""

    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, HERE)
        import depth
        cls.d = depth.derive()

    def test_A0044_A0050_not_calibrated_when_the_page_calls_it_informal(self):
        for aid in ("A0044", "A0050"):
            self.assertIn("4 not met", self.d[aid][2], aid)

    def test_A0113_objection_is_the_witness_theorem(self):
        self.assertEqual(self.d["A0113"][0], "3")
        self.assertNotIn("3 not met", self.d["A0113"][2])
        sys.path.insert(0, HERE)
        import depth
        _, rows = depth.table("vagueness")
        self.assertEqual(depth.objections("A0113", "vagueness", rows),
                         (True, "snippet theorem `V4_witness_property_fails` states the objection"))


if __name__ == "__main__":
    unittest.main()
