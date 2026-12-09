#!/usr/bin/env python3
"""Voice and scope guards on the published text (standard library only):
python3 -m unittest tools/test_voice.py -v

The pages and the Lean comments state what follows from which premises; they do not tell either
side which argument to use. These tests scan every .md page and every .lean file of the repository
(a phrase with spaces can only occur in a comment or a docstring of a .lean file) for a short list
of advice phrases, English and Italian, and for sentences that were withdrawn because the theorem
behind them does not support them."""
import os
import re
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SKIP_DIRS = {".git", ".lake", ".tmp", "node_modules"}

# argumentative advice to one side; "miglior risposta" alone is not listed: it is the game-theory
# term "best response" used in the economics pages
ADVICE = [
    "the argument to use",
    "should argue",
    "the best reply",
    "the right reply",
    "l'argomento da usare",
    "dovrebbe sostenere",
    "dovrebbero sostenere",
    "la replica migliore",
    "la risposta giusta",
]

# F2 assumes one direction only (a right to life requires having been conscious): it does not
# say that the criterion reaches EXACTLY the never-conscious
WITHDRAWN = [
    "reaches exactly the never-conscious",
    "condemns exactly the human beings who were never",
    "raggiunge esattamente chi non \u00e8 mai stato cosciente",
    "exact reach of the \"dangerous\" worry",
]


def published_files():
    for d, dirs, files in os.walk(ROOT):
        dirs[:] = sorted(x for x in dirs if x not in SKIP_DIRS)
        for f in sorted(files):
            if f.endswith((".md", ".lean")):
                yield os.path.join(d, f)


def hits(phrases):
    out = []
    pats = [(p, re.compile(re.escape(p).replace(r"\ ", r"\s+"), re.I)) for p in phrases]
    for path in published_files():
        with open(path, encoding="utf-8") as fh:
            text = fh.read()
        for phrase, pat in pats:
            for m in pat.finditer(text):
                ln = text.count("\n", 0, m.start()) + 1
                out.append(f"{os.path.relpath(path, ROOT)}:{ln}: {phrase}")
    return out


def row(page, aid):
    with open(os.path.join(ROOT, page), encoding="utf-8") as fh:
        for line in fh:
            if line.startswith(f"| {aid} "):
                return [c.strip() for c in line.strip().strip("|").split("|")]
    return None


class Voice(unittest.TestCase):
    def test_no_advice_phrases(self):
        self.assertEqual(hits(ADVICE), [])

    def test_f2_one_direction_not_exactly(self):
        self.assertEqual(hits(WITHDRAWN), [])

    def test_matcher_finds_a_wrapped_phrase(self):
        pat = re.compile(re.escape("the argument to use").replace(r"\ ", r"\s+"), re.I)
        self.assertIsNotNone(pat.search("Against it the argument\n    to use is F2"))


class A0027Scope(unittest.TestCase):
    """A0027 checks TR1 and DR7 only: its title says so and no verdict covers Little's thesis."""

    def test_title_names_what_is_checked(self):
        with open(os.path.join(ROOT, "ids.tsv"), encoding="utf-8") as fh:
            title = next(line.split("\t")[4] for line in fh if line.startswith("A0027\t"))
        self.assertIn("TR1", title)
        self.assertIn("DR7", title)
        self.assertIn("not formalized", title)

    def test_rows_state_the_conditions(self):
        en, it = row("abortion/POSITIONS.md", "A0027"), row("abortion/POSITIONS.it.md", "A0027")
        self.assertIsNotNone(en)
        self.assertIsNotNone(it)
        self.assertIn("not formalized", en[1])
        self.assertIn("non \u00e8 formalizzato", it[1])
        for cell in (en[2], it[2]):
            self.assertIn("VALID", cell)
            self.assertIn("INCONSISTENT", cell)
            self.assertIn("(TR1)", cell)
            self.assertIn("(DR7)", cell)


if __name__ == "__main__":
    unittest.main()
