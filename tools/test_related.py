#!/usr/bin/env python3
"""The comparison page docs/RELATED-WORK.md and its Italian twin are kept up to date (rule 5.4 of the
method guide). Standard library only, no network: python3 -m unittest tools/test_related.py -v

Checked: every ADR has a link in the table by function; the two tables have the same rows, with the same
links, status and date; a status is one of three words; a "since" date and a date of reading exist and are
not in the future. NOT checked: whether a sentence about another project is true. For that,
tools/related.py says which projects changed since they were read, and a person reads them again."""
import datetime
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import related  # noqa: E402

ROOT = related.ROOT
STATUS = {"en": ("yes", "in part", "no"), "it": ("s\u00ec", "in parte", "no")}
SINCE = {"en": "since ", "it": "(?:dal |dall')"}
LINK = re.compile(r"\]\(([^)\s]+)\)")


BOLD = re.compile(r"\*\*([^*]+)\*\*")  # the projects that go further

def table(text, lang):
    """The rows of the table by function: lists of four cells."""
    head = {"en": "| Function |", "it": "| Funzione |"}[lang]
    lines = text.splitlines()
    starts = [i for i, line in enumerate(lines) if line.startswith(head)]
    if len(starts) != 1:
        raise ValueError(f"{lang}: {len(starts)} tables by function, expected 1")
    rows = []
    for line in lines[starts[0] + 2:]:
        if not line.startswith("|"):
            break
        rows.append([c.strip() for c in line.strip().strip("|").split("|")])
    return rows


def status(cell, lang, today):
    """(status 0..2, date or None) of a cell "yes, since 9 December 2026: ...", "in part: ..." or "no"."""
    m = re.match(r"([^,:.]+)(?:, " + SINCE[lang] + r"(\d{1,2}\u00ba? \w+ \d{4}))?(?=[:.]|$)", cell)
    if not m or m.group(1) not in STATUS[lang]:
        raise ValueError(f"bad status: {cell[:60]!r}")
    word = STATUS[lang].index(m.group(1))
    if (m.group(2) is None) != (word == 2):
        raise ValueError(f"'yes' and 'in part' need a date, 'no' has none: {cell[:60]!r}")
    day = related.parse_date(m.group(2)) if m.group(2) else None
    if day and day > today:
        raise ValueError(f"date in the future: {cell[:60]!r}")
    return word, day


def links(text):
    """Targets of the links; the twin page of an Italian link counts as the English one."""
    return sorted(t.replace(".it.md", ".md") for t in LINK.findall(text))


def missing_adrs(rows, names):
    have = {t.split("#")[0] for row in rows for cell in row for t in links(cell)}
    return [n for n in names if f"adr/{n}" not in have]


class Page(unittest.TestCase):
    def setUp(self):
        self.today = datetime.date.today()
        self.text = {lang: related.read(lang) for lang in ("en", "it")}
        self.rows = {lang: table(self.text[lang], lang) for lang in ("en", "it")}

    def test_every_adr_has_a_link_in_the_table(self):
        names = sorted(n for n in os.listdir(os.path.join(ROOT, "docs/adr"))
                       if n.endswith(".md") and not n.endswith(".it.md"))
        self.assertTrue(names)
        for lang in ("en", "it"):
            self.assertEqual(missing_adrs(self.rows[lang], names), [], lang)

    def test_every_row_has_its_twin(self):
        en, it = self.rows["en"], self.rows["it"]
        self.assertTrue(en)
        self.assertEqual(len(en), len(it))
        for a, b in zip(en, it):
            self.assertEqual((len(a), len(b)), (4, 4), a[0])
            for x, y in zip(a, b):
                self.assertEqual(links(x), links(y), a[0])
            self.assertEqual(status(a[2], "en", self.today), status(b[2], "it", self.today), a[0])
            self.assertEqual(sorted(BOLD.findall(a[1])), sorted(BOLD.findall(b[1])), a[0])

    def test_local_links_exist(self):
        for lang in ("en", "it"):
            for t in LINK.findall(self.text[lang]):
                if not t.startswith(("http", "#")):
                    path = os.path.join(ROOT, "docs", t.split("#")[0])
                    self.assertTrue(os.path.exists(path), t)

    def test_dates_of_reading(self):
        en, it = (related.readings(self.text[lang]) for lang in ("en", "it"))
        self.assertEqual(en, it)
        default, by_repo = en
        self.assertTrue(all(d <= self.today for d in [default, *by_repo.values()]))
        self.assertEqual(set(by_repo) - set(related.repositories(self.text["en"])), set())
        self.assertEqual(related.repositories(self.text["en"]), related.repositories(self.text["it"]))


class Rules(unittest.TestCase):
    """The rules refuse what they are there to refuse."""
    today = datetime.date(2026, 12, 23)

    def test_status(self):
        ok = "in part, since 9 December 2026: [x](y)"
        self.assertEqual(status(ok, "en", self.today), (1, datetime.date(2026, 12, 9)))
        self.assertEqual(status("no", "en", self.today), (2, None))
        self.assertEqual(status("no: nobody yet", "en", self.today), (2, None))
        for bad in ("almost, since 9 December 2026", "yes", "yes, since 24 December 2026",
                    "yes, since 31 February 2026", "yes, since 9 Dicembre 2026", "no, since 9 December 2026",
                    "yes, from 9 December 2026", ""):
            with self.assertRaises(ValueError, msg=bad):
                status(bad, "en", self.today)

    def test_missing_adr(self):
        rows = [["f", "p", "yes [a](adr/0001-a.it.md#x)", ""]]
        self.assertEqual(missing_adrs(rows, ["0001-a.md", "0002-b.md"]), ["0002-b.md"])

    def test_links_differ(self):
        self.assertEqual(links("[a](x.it.md)"), links("[b](x.md)"))
        self.assertNotEqual(links("[a](x.md)"), links("[a](z.md)"))

    def test_counts_after_the_day_of_reading(self):
        days = [datetime.date(2026, 12, d) for d in (22, 23, 23, 24)]
        self.assertEqual(related.split(days, self.today), (1, 2))


if __name__ == "__main__":
    unittest.main()
