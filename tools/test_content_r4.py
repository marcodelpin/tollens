#!/usr/bin/env python3
"""Regression tests for published content corrected after the third review round (standard
library only): python3 -m unittest tools/test_content_r4.py -v

Each test reads the published files and fails on the wording or the metadata that was corrected."""
import os
import re
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def read(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
        return f.read()


def row(rel, aid):
    """The cells of the table row of argument `aid` on page `rel`."""
    for line in read(rel).splitlines():
        if re.match(r"^\| " + aid + r"\b", line):
            return [c.strip() for c in line.strip().strip("|").split("|")]
    raise AssertionError(f"{aid} has no row in {rel}")


class ArrowWording(unittest.TestCase):
    """No witness promised for asymmetry; the six-bit table needs completeness too."""

    def test_models_header(self):
        head = read("Proofs/SocialChoice/Models.lean").split("-/", 1)[0]
        self.assertNotIn("one concrete rule for each premise of Arrow", head)
        self.assertIn("except asymmetry", head)

    def test_six_bit_header(self):
        for rel in ["Proofs/SocialChoice/Arrow.lean", "social-choice/snippets/A0100.lean",
                    "social-choice/controls/A0100_control.lean"]:
            text = read(rel)
            self.assertNotIn("a rule satisfying IIA and Pareto is a table", text, rel)
            self.assertIn("Completeness is needed", text, rel)


class ControlModels(unittest.TestCase):
    """A0111.1 names a countermodel, not the theorem whose premise the case violates."""

    def test_a0111_1_model(self):
        rows = [l.split("\t") for l in read("tools/controls.tsv").splitlines()]
        claim = [r for r in rows if r[:2] == ["A0111", "A0111.1"]][0][4]
        self.assertEqual(claim, "model:V2_line_drawing_all_heaps_countermodel")
        for rel in ["vagueness/snippets/A0111.lean", "vagueness/controls/A0111_control.lean",
                    "Proofs/Vagueness/Sorites.lean"]:
            m = re.search(r"theorem V2_line_drawing_all_heaps_countermodel\s*:(.*?):=", read(rel), re.S)
            self.assertIsNotNone(m, rel)
            # a closed statement: no premise binder that the all-heaps case could violate
            self.assertNotIn("oneGrain", m.group(1), rel)


class Calibration(unittest.TestCase):
    def test_a0038_not_formal(self):
        self.assertTrue(row("classics/README.md", "A0038")[4].startswith("yes, informal only"))
        self.assertTrue(row("classics/README.it.md", "A0038")[4].startswith("s\u00ec, solo informale"))
        note = [l for l in read("ids.tsv").splitlines() if l.startswith("A0038\t")][0]
        self.assertIn("4 not met", note)


class CitationLicense(unittest.TestCase):
    """CFF 1.2 reads `license` as the licence of the whole work; MIT covers only the code."""

    def test_no_work_level_license(self):
        text = read("CITATION.cff")
        self.assertIsNone(re.search(r"^license(-url)?:", text, re.M))
        self.assertIn("MIT (LICENSE)", text)
        self.assertIn("CC BY 4.0 (LICENSE-CONTENT)", text)


if __name__ == "__main__":
    unittest.main()
