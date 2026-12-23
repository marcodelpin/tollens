#!/usr/bin/env python3
"""The voice guards of tools/test_voice.py on the pages of this repository, and the scope of row A0027.

They read the live pages, so they stay in the repository that holds the pages. To run them:
python3 -m unittest tools/test_debates_voice.py -v
The checkers are beside this file, or in the engine that Lake checked out. Standard library only."""
import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, "tools"), os.path.join(ROOT, ".lake", "packages", "tollens", "tools")]
import test_voice  # noqa: E402

def row(page, aid):
    with open(os.path.join(ROOT, page), encoding="utf-8") as fh:
        for line in fh:
            if line.startswith(f"| {aid} "):
                return [c.strip() for c in line.strip().strip("|").split("|")]
    return None


class DebatesVoice(unittest.TestCase):
    """The phrase lists are those of the engine; the folder is the repository that holds this file."""

    def test_no_advice_or_withdrawn_phrases_here(self):
        self.assertIn("abortion/POSITIONS.md", [os.path.relpath(p, ROOT) for p in test_voice.published_files(ROOT)])
        self.assertEqual(test_voice.hits(test_voice.ADVICE + test_voice.WITHDRAWN, ROOT), [])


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
