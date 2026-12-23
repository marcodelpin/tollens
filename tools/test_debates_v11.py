#!/usr/bin/env python3
"""Regression tests for the content of the topics added in 1.1, corrected after the second review round.

Each test fails on the wording that was corrected: a row that said more than its theorem proves, or left out a
premise the proof uses. The Italian strings are verbatim quotations of the published Italian pages.

They read the live pages, so they stay in the repository that holds the pages. To run them:
python3 -m unittest tools/test_debates_v11.py -v
The checkers are beside this file, or in the engine that Lake checked out. Standard library only."""
import os
import re
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, "tools"), os.path.join(ROOT, ".lake", "packages", "tollens", "tools")]
import topics  # noqa: E402

def read(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
        return f.read()


def library(topic):
    """The library folder of a topic, from topics.tsv."""
    return next(r["lean"] for r in topics.load(ROOT) if r["topic"] == topic)


def row(rel, aid):
    """The text of the table row of argument `aid` on page `rel`."""
    for line in read(rel).splitlines():
        if re.match(r"^\| " + aid + r"\b", line):
            return line
    raise AssertionError(f"{aid} has no row in {rel}")


def flat(rel):
    """The page with line breaks folded to spaces, for sentences wrapped over lines."""
    return re.sub(r"\s+", " ", read(rel))


class Case(unittest.TestCase):
    def has(self, text, must, mustnot=()):
        for m in must:
            self.assertIn(m, text)
        for m in mustnot:
            self.assertNotIn(m, text)


class A0124Refractory(Case):
    """`refractory` takes the request alone to bring refractory suffering; the row says so."""

    def test_rows(self):
        self.has(row("rulings/README.md", "A0124"),
                 ["refractory suffering is taken to be present", "(reconstruction)"],
                 ["the sedation provision also covers the suffering caused"])
        self.has(row("rulings/README.it.md", "A0124"),
                 ["si assume presente una sofferenza refrattaria", "(ricostruzione)"],
                 ["la norma sulla sedazione copre anche le sofferenze causate"])


class A0121Mangan(Case):
    """The four Lean conditions are modelled on Mangan's, not his; two case premises named."""

    def test_rows(self):
        en = row("end-of-life/README.md", "A0121")
        self.has(en, ["four conditions modelled on Mangan's formulation",
                      "do not require that the good effect be intended", "given `deathIsMeans`",
                      "hastens the death of an innocent, by IVF1"],
                 ["the four conditions of the formulation reported in the SEP entry"])
        self.assertIn("neither intended nor intended as the means of the relief", en)
        it = row("end-of-life/README.it.md", "A0121")
        self.assertIn("n\u00e9 voluta n\u00e9 voluta come mezzo del sollievo", it)
        self.has(it, ["quattro condizioni modellate sulla formulazione di Mangan",
                      "non richiedono che l'effetto buono sia voluto", "data `deathIsMeans`",
                      "anticipa la morte di un innocente, con IVF1"],
                 ["le quattro condizioni della formulazione riportata nella voce della SEP"])

    def test_premises_section(self):
        self.has(flat("end-of-life/README.md"), ["differ from it: they do not require"],
                 ["with the four conditions of Mangan's formulation"])
        self.has(flat("end-of-life/README.it.md"), ["se ne discostano: non richiedono"],
                 ["con le quattro condizioni della formulazione di Mangan"])


class A0137HumanNorm(Case):
    """`kind_view_protects_every_human` uses `humanNorm` besides `routes`."""

    def test_rows(self):
        self.has(row("animal-ethics/README.md", "A0137"),
                 ["from `routes` and `humanNorm`", "without `onlyRoutes`"], ["from `routes` alone"])
        self.has(row("animal-ethics/README.it.md", "A0137"),
                 ["da `routes` e `humanNorm`", "senza `onlyRoutes`"], ["dalla sola `routes`"])


class A0140NecessaryHalf(Case):
    """The source states the potentiality account as necessary and sufficient: `onlyRoutes` is its
    necessary half, not a premise this formalization adds."""

    def test_rows(self):
        self.has(row("animal-ethics/README.md", "A0140"),
                 ["the necessary half of the account as F0168 sec. 5.2 states it"],
                 ["RECONSTRUCTED premise"])
        self.has(row("animal-ethics/README.it.md", "A0140"),
                 ["la met\u00e0 necessaria della concezione come la enuncia F0168 sez. 5.2"],
                 ["premessa RICOSTRUITA"])

    def test_lean_tag(self):
        lean = read(library("animal-ethics") + "/MarginalCases.lean")
        start = lean.index("namespace AnimalEthics.Potentiality")
        end = lean.index("end AnimalEthics.Potentiality")
        self.assertNotIn("RECONSTRUCTED", lean[start:end])

    def test_intro(self):
        self.has(flat("animal-ethics/README.md"), ["the necessary half of the account for A0140"],
                 ["the sources present each route as sufficient"])
        self.has(flat("animal-ethics/README.it.md"), ["per A0140 \u00e8 la met\u00e0 necessaria della concezione"],
                 ["le fonti presentano ciascuna via come sufficiente"])


class A0139Kittay(Case):
    """The entry attributes only the relation to Kittay."""

    def test_rows(self):
        self.has(row("animal-ethics/README.md", "A0139"),
                 ["the entry attributes the relation to Kittay", "the other disjunct"],
                 ["a relation suffices for the status, as the source reports it"])
        self.has(row("animal-ethics/README.it.md", "A0139"),
                 ["la voce attribuisce a Kittay la relazione", "l'altro disgiunto"],
                 ["una relazione basta per lo status, come la riporta la fonte"])


class A0138Crossing(Case):
    """The status changes when the norm crosses t from below, for a being whose degree is below t."""

    def test_rows(self):
        self.has(row("animal-ethics/README.md", "A0138"),
                 ["a being with degree below t gains the status when the norm of its species, below t before, reaches t after"],
                 ["gains the status when only the norm of its species changes"])
        self.has(row("animal-ethics/README.it.md", "A0138"),
                 ["un essere con grado sotto t acquista lo status quando la norma della sua specie, sotto t prima, raggiunge t dopo"],
                 ["acquista lo status quando cambia solo la norma della sua specie"])


class A0126FourConditions(Case):
    """`state_position` concludes for the four conditions; `ratio` needs `lawful`."""

    def test_rows(self):
        self.has(row("rulings/README.md", "A0126"),
                 ["in the four conditions the ban on aid is required", "with `lawful` gives the opposite"],
                 ["required for every person capable of deciding, so also"])
        self.has(row("rulings/README.it.md", "A0126"),
                 ["nelle quattro condizioni il divieto di aiuto \u00e8 richiesto", "con `lawful` d\u00e0 l'opposto"],
                 ["richiesto per ogni persona capace di decidere, quindi anche"])


class A0122CasePremises(Case):
    """Both proofs of A0122 use case premises; the row names them."""

    def test_rows(self):
        for rel in ("end-of-life/README.md", "end-of-life/README.it.md"):
            self.has(row(rel, "A0122"), ["(`selfKilling`, `hP`, `hI`, `assists`)",
                                         "(`choice`, `assists`, `requested`)"])


class A0123A0013(Case):
    """A0013 rests on its own premises, none of which is B2's T2."""

    def test_rows(self):
        self.has(row("end-of-life/README.md", "A0123"),
                 ["rests on its own premises TR1, KS3 and V4"], ["A0013 relies on it"])
        self.has(row("end-of-life/README.it.md", "A0123"),
                 ["poggia sulle sue premesse TR1, KS3 e V4"], ["A0013 vi si appoggia"])

    def test_conflicting_sets(self):
        self.has(flat("end-of-life/README.md"), ["the withdrawal is a killing of an innocent (A0120)"])
        self.has(flat("end-of-life/README.it.md"), ["la sospensione \u00e8 l'uccisione di un innocente (A0120)"])


class A0143OneModel(Case):
    """The compatibility theorem is one model; the forward verdict uses the bridge `against`."""

    def test_rows(self):
        self.has(row("editorials/README.md", "A0143"),
                 ["the two rules can both hold, in one model", "the bridge `against`"],
                 ["the two rules alone, when"])
        self.has(row("editorials/README.it.md", "A0143"),
                 ["le due regole possono valere entrambe, in un modello", "il ponte `against`"],
                 ["le due regole da sole, quando"])

    def test_text(self):
        self.has(flat("editorials/README.md"), ["without `fear` both can hold"], ["by fear, both hold"])
        self.has(flat("editorials/README.it.md"), ["senza `fear` possono valere entrambe"],
                 ["dalla paura, valgono entrambe"])


class A0146A0147Inputs(Case):
    """`mixShort` is a reconstruction; 391 TWh and 2034 are inputs fixed for the comparison."""

    def test_snippet_header(self):
        head = read("editorials/snippets/A0146.lean")[:400]
        self.has(head, ["`mixShort` (RECONSTRUCTED"], ["(asserted"])

    def test_mixshort_tag(self):
        for rel in (library("editorials") + "/Nuclear.lean", "editorials/snippets/A0146.lean"):
            self.has(read(rel), ["[Sola's premise] RECONSTRUCTED as a bound on annual totals"],
                     ["[Sola's premise] the whole non-nuclear mix"])

    def test_pages(self):
        self.has(flat("editorials/README.md"), ["The inputs fixed for the comparison"],
                 ["shared quantitative facts"])
        self.has(flat("editorials/README.it.md"), ["Gli input fissati per il confronto"],
                 ["fatti quantitativi condivisi"])


if __name__ == "__main__":
    unittest.main()
