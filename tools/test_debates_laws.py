#!/usr/bin/env python3
"""Tests of the published page of legal systems against tools/laws_check.py.

They read the live pages, so they stay in the repository that holds the pages. To run them:
python3 -m unittest tools/test_debates_laws.py -v
The checkers are beside this file, or in the engine that Lake checked out. Standard library only."""
import os
import re
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, "tools"), os.path.join(ROOT, ".lake", "packages", "tollens", "tools")]
import laws_check  # noqa: E402
import topics  # noqa: E402

PAGES = {"en": "abortion/LAWS.md", "it": "abortion/LAWS.it.md"}

def read(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
        return f.read()


def library(topic):
    """The library folder of a topic, from topics.tsv."""
    return next(r["lean"] for r in topics.load(ROOT) if r["topic"] == topic)


class LivePages(unittest.TestCase):
    def test_owned_rows_and_references_are_clean(self):
        probs = laws_check.check(ROOT)
        owned = ("Hungary", "Ungheria", "California", "Japan", "Giappone", "brief", "mandato di",
                 "census", "summary", "twins", "terms")
        self.assertEqual([p for p in probs if any(o in p for o in owned)], [], probs)

    def test_whole_check_is_clean(self):
        self.assertEqual(laws_check.check(ROOT), [])


class PublishedRows(unittest.TestCase):
    """The rows the verification check was written for, on the published pages (EN and IT)."""

    def test_spain_israel_india_rows_are_p_only(self):
        only = {"Spain", "Spagna", "Israel", "Israele", "India"}
        for rel in PAGES.values():
            rows = laws_check.system_rows(read(rel))
            names = set(c[0] for _, c in rows if c)
            self.assertTrue({"India"} <= names, rel)
            self.assertEqual(laws_check.verification_problems(read(rel), rel, only), [], rel)

    def test_india_cs1_does_not_rest_on_bns_92(self):
        # BNS s.92 needs culpable-homicide circumstances and a quick unborn child: it differs from a
        # medical termination in more than consent, so it cannot be the CS1 comparison.
        for rel in PAGES.values():
            rows = dict((c[0], c) for _, c in laws_check.system_rows(read(rel)) if c)
            verdict = rows["India"][3]
            self.assertNotRegex(verdict, r"CS1 \(BNS 92\b", rel)
            self.assertRegex(verdict, r"CS1 \(BNS 89 ", rel)

    def test_cs1_theorem_name_has_no_status_claim(self):
        # The schema has no victim-status predicate, so its name must not claim a status inference.
        lean = read(library("abortion") + "/Laws.lean")
        self.assertIsNone(re.search(r"\bCS1_status_depends_on_consent\b", lean))
        self.assertRegex(lean, r"theorem CS1_classification_differs_with_consent\b")


class RowBinding(unittest.TestCase):
    """Mutations of the published pages that keep the verdict labels, the theorem cell and the
    verification level, and so must be caught by binding names, provisions and evidence per row."""

    def check_mutated(self, en=lambda t: t, it=lambda t: t):
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "abortion"))
            with open(os.path.join(d, "topics.tsv"), "w", encoding="utf-8") as f:
                f.write(read("topics.tsv"))
            for (lang, rel), mutate in zip(PAGES.items(), (en, it)):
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
        self.assertIn(old, read(PAGES["en"]))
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
