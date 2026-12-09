#!/usr/bin/env python3
"""Regression tests for published content corrected after the third review round (standard
library only): python3 -m unittest tools/test_content_r4.py -v

Each test reads the published files and fails on the wording or the metadata that was corrected."""
import os
import re
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import laws_check  # noqa: E402


def read(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
        return f.read()


def row(rel, aid):
    """The cells of the table row of argument `aid` on page `rel`."""
    for line in read(rel).splitlines():
        if re.match(r"^\| " + aid + r"\b", line):
            return [c.strip() for c in line.strip().strip("|").split("|")]
    raise AssertionError(f"{aid} has no row in {rel}")


class IndiaScope(unittest.TestCase):
    """The CS1 comparison holds only for an adult who is not a mentally ill person (MTP Act
    s.3(4)(b) opens "Save as otherwise provided in clause (a)") and for a termination not done in
    good faith to save her life (BNS s.88 excludes that act, so s.89 cannot apply)."""

    def test_verdict_is_scoped(self):
        must = {
            "abortion/LAWS.md": [r"s\.3\(4\)\(a\)", r"not done in good faith to save her life",
                                 r"other than risk to her life"],
            "abortion/LAWS.it.md": [r"s\.3\(4\)\(a\)", r"non compiuta in buona fede per salvarle la vita",
                                    r"diverso dal rischio per la sua vita"],
        }
        for rel, pats in must.items():
            rows = dict((c[0], c) for _, c in laws_check.system_rows(read(rel)) if c)
            verdict, rule = rows["India"][3], rows["India"][2]
            for p in pats:
                self.assertRegex(verdict, p, rel)
            self.assertIn("Save as otherwise provided in clause (a)", rule, rel)
            # the unscoped sentence of the previous edition
            self.assertNotRegex(verdict, r"on a s\.3\(2\) ground is no offence", rel)


class AbortionPremises(unittest.TestCase):
    """A verdict names every premise its proof uses."""

    def test_a0004_names_kills(self):
        for rel, pat in [("abortion/POSITIONS.md", r"three premises.*discarding spare embryos kills an innocent"),
                         ("abortion/POSITIONS.it.md", r"tre premesse.*scartarli uccide un innocente")]:
            self.assertRegex(row(rel, "A0004")[2], pat, rel)
        self.assertNotIn("two premises", read("abortion/snippets/A0004.lean"))

    def test_a0027_names_no_consent_no_responsibility(self):
        for rel, pat in [("abortion/POSITIONS.md", r"without consent to the act there is no responsibility"),
                         ("abortion/POSITIONS.it.md", "senza consenso all'atto non vi \u00e8 responsabilit\u00e0")]:
            self.assertRegex(row(rel, "A0027")[2], pat, rel)
        self.assertRegex(read("abortion/snippets/A0027.lean"), r"no responsibility for the dependence, no\n")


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


class SK3Comment(unittest.TestCase):
    def test_no_violinist_analogy(self):
        text = read("Proofs/Abortion/Phase2Thomson.lean")
        doc = text[text.index("/-- SK3 (VALID)"):text.index("theorem SK3_")]
        self.assertNotIn("(the violinist) does", doc)
        self.assertNotRegex(doc, r"does not model a pregnancy")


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


class SourceTitles(unittest.TestCase):
    def test_f0002_full_reference(self):
        line = [l for l in read("ids.tsv").splitlines() if l.startswith("F0002\t")][0]
        title = line.split("\t")[4]
        self.assertIn("1972", title)
        self.assertIn('"Abortion and Infanticide"', title)
        self.assertIn("Philosophy & Public Affairs", title)


class E11Quote(unittest.TestCase):
    """A blank line ends the blockquote, so the paraphrase renders outside it."""

    def test_blank_line_after_quote(self):
        for rel in ["economics/GOOFYNOMICS.md", "economics/GOOFYNOMICS.it.md"]:
            lines = read(rel).splitlines()
            i = [k for k, l in enumerate(lines) if l.strip() == '> "Nelle stime, e\' intorno a -1.1"'][0]
            self.assertEqual(lines[i + 1].strip(), "", rel)


if __name__ == "__main__":
    unittest.main()
