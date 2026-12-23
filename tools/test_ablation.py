"""The list of theorems the ablation tool reads (tools/ablation.tsv) against the published rows, in the
repository of the current directory (tools/topics.py says how it is found).

`python3 -m unittest tools/test_ablation.py`. The answers themselves need Lean: tools/Ablation.lean.
"""
import glob
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import claims  # noqa: E402
import topics  # noqa: E402

ROOT = topics.find_root()

HEADER = ["id", "topic", "verdict", "theorem"]

# a step of a row whose word is not the one the row gives to the whole
STEPS = {
    ("A0022", "INCONSISTENT", "Phase2Additional.WP1_status_depends_on_being_wanted"),
    ("A0062", "VALID", "Classics.Frege.law_of_extensions"),
    ("A0072", "VALID", "Core.Indiscernibles.pii_fixes_preserving_map"),
}
# "A0062 (VALID from Vb) ...", "WP1 (INCONSISTENT) ...", "INCONSISTENT: ..."
COMMENT_WORD = re.compile(r"(?:\S+ \((VALID|INCONSISTENT)\b|(VALID|INCONSISTENT):)")


def read(path):
    with open(os.path.join(ROOT, path), encoding="utf-8") as f:
        return f.read()


def ids_elsewhere():
    """The ids of the rows that live in another repository."""
    name = topics.repo(ROOT)["elsewhere"]
    return {line.split("\t")[0] for line in read(name).splitlines()[1:]} if name else set()


def comment_words():
    """{last part of the name: the verdict words that open the comments of the theorems so named}"""
    out = {}
    for path in glob.glob(os.path.join(ROOT, topics.library(ROOT), "**", "*.lean"), recursive=True):
        with open(path, encoding="utf-8") as f:
            text = f.read()
        for doc, name in re.findall(r"/--((?:(?!-/).)*)-/\s*(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s+([^\s(:{\[]+)", text, re.S):
            m = COMMENT_WORD.match(" ".join(doc.split()))
            if m:
                out.setdefault(name.split(".")[-1], set()).add(m.group(1) or m.group(2))
    return out


def verdicts():
    """{id: (topic, verdict keywords of the English row)}"""
    out = {}
    for t in topics.load(ROOT):
        topic = t["topic"]
        id_table, col = False, None
        for kind, _, item in claims.markdown_tables(read(t["page_en"]).splitlines()):
            if kind == "header":
                id_table, _, col = claims.table_header(item)
            elif kind == "row" or kind not in ("text", "header"):
                m = claims.ID_CELL_RE.match(item[0])
                if m and id_table and col is not None:
                    out[m.group(1)] = (topic, claims.verdict_keywords(item[col]))
    return out


def problems(rows, table, library, declared):
    """rows: lines of the list; table: verdicts(); declared(topic, id): the names of a row's snippet."""
    out, seen = [], set()
    for row in rows:
        if len(row) != 4:
            out.append(f"not four columns: {row}")
            continue
        aid, topic, verdict, name = row
        if (aid, name) in seen:
            out.append(f"{aid}: {name} twice")
        seen.add((aid, name))
        if table.get(aid, (None,))[0] != topic:
            out.append(f"{aid}: not a row of {topic}")
            continue
        if verdict not in ("VALID", "INCONSISTENT") or (
                verdict not in table[aid][1] and (aid, verdict, name) not in STEPS):
            out.append(f"{aid}: the row does not say {verdict}")
        if name not in library:
            out.append(f"{aid}: {name} is not in the library")
        if name.split(".")[-1] not in declared(topic, aid):
            out.append(f"{aid}: {name} is not in the snippet of the row")
    for aid, (_, words) in sorted(table.items()):
        for w in ("VALID", "INCONSISTENT"):
            if w in words and not any(len(r) == 4 and r[0] == aid and r[2] == w for r in rows):
                out.append(f"{aid}: the row says {w} and no theorem is listed for it")
    return out


def snippet_names(topic, aid):
    text = read(f"{topic}/snippets/{aid}.lean")
    return {n.split(".")[-1] for n in re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([^\s(:{\[]+)", text)}


class List(unittest.TestCase):
    table = {"A0001": ("t", {"VALID"}), "A0002": ("t", {"CONSISTENT"})}
    good = [["A0001", "t", "VALID", "N.a"]]

    def run_on(self, rows):
        return problems(rows, self.table, {"N.a", "N.b"}, lambda t, a: {"a"})

    def test_good(self):
        self.assertEqual(self.run_on(self.good), [])

    def test_each_mistake_is_seen(self):
        for rows, want in [
                ([], "no theorem is listed"),
                (self.good * 2, "twice"),
                (self.good + [["A0002", "t", "VALID", "N.a"]], "does not say VALID"),
                ([["A0001", "t", "INCONSISTENT", "N.a"]], "does not say INCONSISTENT"),
                (self.good + [["A0001", "t", "VALID", "N.c"]], "not in the library"),
                (self.good + [["A0001", "t", "VALID", "N.b"]], "not in the snippet"),
                (self.good + [["A0009", "t", "VALID", "N.a"]], "not a row"),
                (self.good + [["A0001"]], "not four columns")]:
            with self.subTest(want):
                self.assertTrue(any(want in p for p in self.run_on(rows)), self.run_on(rows))

    def test_published(self):
        lines = [l.split("\t") for l in read("tools/ablation.tsv").splitlines()]
        self.assertEqual(lines[0], HEADER)
        _, library = claims.library_names()
        table = verdicts()
        published = [l.split("\t") for l in read("ids.tsv").splitlines()[1:]]
        self.assertEqual(sorted(table), sorted(l[0] for l in published if l[1] == "argument"))
        self.assertEqual(problems(lines[1:], table, set(library), snippet_names), [])

    def test_the_word_is_that_of_the_comment(self):
        lines = [l.split("\t") for l in read("tools/ablation.tsv").splitlines()[1:]]
        words = comment_words()
        said = [(l, words[l[3].split(".")[-1]]) for l in lines if l[3].split(".")[-1] in words]
        # most comments open with the word: 263 of 304 when the test was written
        self.assertGreater(len(said), len(lines) * 0.7)
        self.assertEqual([l for l, w in said if l[2] not in w], [])

    def test_every_step_is_listed_and_differs_from_its_row(self):
        if topics.repo(ROOT)["name"] not in ("tollens", "tollens-debates"):
            self.skipTest("the steps are rows of these two repositories")
        lines = {(l[0], l[2], l[3]) for l in (x.split("\t") for x in read("tools/ablation.tsv").splitlines()[1:])}
        table, elsewhere = verdicts(), ids_elsewhere()
        for step in STEPS:
            if step[0] in elsewhere:
                continue
            with self.subTest(step):
                self.assertIn(step, lines)
                self.assertNotIn(step[1], table[step[0]][1])

    def test_nothing_listed_inconsistent_has_a_model(self):
        report = [l.split("\t") for l in read("tools/ablation-report.tsv").splitlines()[1:]]
        self.assertEqual([l for l in report if l[2] == "INCONSISTENT" and l[5] == "TOGETHER"], [])

    def test_report_answers_for_the_same_theorems(self):
        lines = [l.split("\t") for l in read("tools/ablation.tsv").splitlines()[1:]]
        report = [l.split("\t") for l in read("tools/ablation-report.tsv").splitlines()[1:]]
        self.assertEqual({tuple(l) for l in lines}, {tuple(l[:4]) for l in report})


if __name__ == "__main__":
    unittest.main()
