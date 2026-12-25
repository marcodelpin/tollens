#!/usr/bin/env python3
"""Tests for tools/quotes.py (standard library only, no network): python3 -m unittest tools/test_quotes.py -v"""
import contextlib
import io
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import quotes  # noqa: E402
import topics  # noqa: E402

LETTER = "https://example.org/letter.html"
SCAN = "https://example.org/scan.pdf"
# an invented sentence with a condition in its second half, as a page of the web gives it
HTML = ("<html><body><script>var a = 'if';</script><p>An earlier sentence, with cf. n. 5 in it.</p><p>In it, the bridge toll is not "
        "presented as a fair price for the use of the bridge, but it is accepted if it is &#8220;the one "
        "workable means to keep the bridge of the town, open and safe, against the flood,&#8221;<sup>[7]</sup> even if in "
        "reality cases are very rare.</p><p>Access is not lost.[8] The wou\u2019d of an old\u2010style text.</p></body></html>")
FULL = ("In it, the bridge toll is not presented as a fair price for the use of the bridge, but it is "
        "accepted if it is 'the one workable means to keep the bridge of the town, open and safe, against the flood,' "
        "even if in reality cases are very rare.")
CUT = "the bridge toll is not presented as a fair price for the use of the bridge"


def source(url):
    return quotes.Source(quotes.plain_text(HTML.encode("utf-8"), "text/html")) if url == LETTER else "unreadable"


def page(*lines):
    return "# t\n\n" + "\n\n".join(lines) + f"\n\n## Sources\n\n- F0001: Letter, {LETTER}\n- F0002: Scan, {SCAN}\n"


GOLDEN = "1c019620446ba8a37768c9c8"


class Base(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = self.tmp.name
        for d in ("tools", "topic/snippets", "other"):
            os.makedirs(os.path.join(self.root, d))

    def write(self, rel, text):
        with open(os.path.join(self.root, rel), "w", encoding="utf-8") as fh:
            fh.write(text)

    def ledger(self, *rows):
        self.write("tools/quotes.tsv", "\n".join("\t".join(r) for r in [quotes.HEADER, *rows]) + "\n")

    def row(self, quote, result="whole", goes_on="-", reason="", page="topic/README.md", fid="F0001", before="-"):
        return [page, fid, quotes.digest(quote), result, before, goes_on, "2026-12-22", reason]

    def check(self):
        """Without the copies of the sources, which have their own tests."""
        problems, report = quotes.check(self.root, ["topic"])
        return [p for p in problems if not p.startswith("NO COPY")], report

    def fetch(self, write=False):
        return quotes.fetch(self.root, ["topic"], source, write, "2026-12-22")


class Offline(Base):
    def test_clean(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"'))
        self.ledger(self.row(FULL))
        self.assertEqual(self.check()[0], [])

    def test_one_altered_word_is_changed(self):
        self.write("topic/README.md", page('F0001: "Access is never lost."', f'F0001: "{FULL}"'))
        self.ledger(self.row("Access is not lost."), self.row(FULL))
        problems = self.check()[0]
        self.assertEqual(len(problems), 1, problems)
        self.assertTrue(problems[0].startswith("CHANGED topic/README.md:3:"), problems)

    def test_missing_from_the_ledger(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"', 'F0001: "Access is not lost."'))
        self.ledger(self.row(FULL))
        problems = self.check()[0]
        self.assertEqual(len(problems), 1, problems)
        self.assertTrue(problems[0].startswith("NOT IN LEDGER topic/README.md:5:"), problems)

    def test_line_with_no_quotation_is_gone(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"'))
        self.ledger(self.row(FULL), self.row("Access is not lost."))
        self.assertTrue(self.check()[0][0].startswith("GONE tools/quotes.tsv:3:"))

    def test_page_that_is_gone(self):
        self.write("topic/README.md", page("no quotation"))
        self.ledger(self.row(FULL, page="topic/OLD.md"))
        self.assertTrue(self.check()[0][0].startswith("GONE "))

    def test_reason_is_needed(self):
        self.write("topic/README.md", page(f'F0001: "{CUT}"'))
        for result in ("starts late; ends early", "elided", "not found", "not fetched", "unreadable", "not a quotation"):
            self.ledger(self.row(CUT, result))
            self.assertTrue(self.check()[0][0].startswith("NO REASON tools/quotes.tsv:2:"), result)
            self.ledger(self.row(CUT, result, reason="the page says so"))
            self.assertEqual(self.check()[0], [])

    def test_bad_lines(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"'))
        good = self.row(FULL)
        for i, value in ((2, "xyz"), (3, "ok"), (3, "whole; elided"), (3, "whole; not found"), (6, "today"), (1, "-")):
            bad = list(good)
            bad[i] = value
            self.ledger(bad)
            self.assertTrue(self.check()[0][0].startswith("BAD LINE tools/quotes.tsv:2"), value)
        self.ledger(good, good)
        self.assertTrue(self.check()[0][0].startswith("BAD LINE tools/quotes.tsv:3"))

    def test_no_ledger_fails(self):
        self.write("topic/README.md", page("no quotation"))
        self.assertTrue(self.check()[0][0].startswith("BAD LINE"))

    def test_unpaired_mark(self):
        self.write("topic/README.md", page('one " mark'))
        self.ledger()
        self.assertEqual(self.check()[0], ["UNPAIRED topic/README.md:3: an odd number of quotation marks"])

    def test_unchecked_is_counted_by_its_own_word(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"', 'F0002: "Access is lost."'))
        self.ledger(self.row(FULL), self.row("Access is lost.", "unreadable", reason="a scan", fid="F0002"))
        report = self.check()[1][0]
        self.assertIn("2 in the ledger, found in the source 1 ", report)
        self.assertIn(", unreadable 1", report)

    def test_other_folders_are_counted_not_covered(self):
        self.write("topic/README.md", page("none"))
        self.write("other/README.md", 'A "first" and a "second", then "first".')
        self.ledger()
        self.assertIn("quotes other: NOT COVERED 2", self.check()[1])


class Labels(Base):
    """A label that takes a text out of the look-up has to be earned."""

    PLANTED = "The town does exclude the bridge toll"

    def test_translation_only_on_an_italian_page(self):
        self.write("topic/README.md", page(f'F0001: "{self.PLANTED}"'))
        self.ledger(self.row(self.PLANTED, "translation", reason="translated by this page"))
        self.assertTrue(self.check()[0][0].startswith("BAD LABEL tools/quotes.tsv:2:"), self.check()[0])

    def test_translation_needs_a_reason(self):
        self.write("topic/README.it.md", page('F0001: "Non si perde."'))
        self.ledger(self.row("Non si perde.", "translation", page="topic/README.it.md"))
        self.assertTrue(self.check()[0][0].startswith("NO REASON tools/quotes.tsv:2:"), self.check()[0])

    def test_a_translation_names_its_english_text(self):
        self.write("topic/README.it.md", page('F0001: "Non si perde."'))
        self.ledger(self.row("Non si perde.", "translation", page="topic/README.it.md", reason="mine"))
        self.assertTrue(self.check()[0][0].startswith("BAD REASON tools/quotes.tsv:2:"), self.check()[0])

    def test_one_reason_for_two_texts_is_no_reason(self):
        self.write("topic/README.md", page(f'"{self.PLANTED}"', 'the word "is"'))
        same = "a word or a gloss of this page"
        self.ledger(self.row(self.PLANTED, "not a quotation", reason=same), self.row("is", "not a quotation", reason=same))
        self.assertEqual([p.split(":")[0] for p in self.check()[0]], ["SHARED REASON tools/quotes.tsv"])

    def test_the_twin_that_a_reason_names(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"', 'the word "is"'))
        self.write("topic/README.it.md", page('F0001: "Non si perde."'))
        english = [self.row(FULL), self.row("is", "not a quotation", reason="the verb, mentioned")]
        for text, result, ok in ((FULL, "translation", True), ("is", "translation", False), ("other", "translation", False),
                                 ("is", "not a quotation", True), (FULL, "not a quotation", False)):
            self.ledger(*english, self.row("Non si perde.", result, page="topic/README.it.md", reason="of " + quotes.digest(text)))
            problems = self.check()[0]
            self.assertEqual([p.split(":")[0] for p in problems], [] if ok else ["BAD REASON tools/quotes.tsv"], (text, result))

    def test_fetch_prints_a_label_whose_words_are_in_a_source(self):
        self.write("topic/README.md", page('"Access is not lost."', '"a word of the page"'))
        self.ledger(self.row("Access is not lost.", "not a quotation", reason="a gloss"),
                    self.row("a word of the page", "not a quotation", reason="another gloss"))
        report, problems = self.fetch()
        self.assertEqual(problems, [])
        self.assertEqual(len(report), 1, report)
        self.assertTrue(report[0].startswith("FOUND, LABELLED not a quotation topic/README.md:3: F0001"), report)


class Beside(Base):
    """The source of the ledger is one named beside the quotation."""

    TWO = f"\n\n## Sources\n\n- F0001: Rossi 2015, Letter, {LETTER}\n- F0002: Bianchi 2019, Scan, {SCAN}\n"

    def problems(self, text, reason=""):
        self.write("topic/README.md", "# t\n\n" + text + self.TWO)
        self.ledger(self.row(FULL, reason=reason))
        return self.check()[0]

    def test_another_source_is_reported_with_both_ids(self):
        problems = self.problems(f'F0002: "{FULL}"')
        self.assertEqual(len(problems), 1, problems)
        self.assertTrue(problems[0].startswith("OTHER SOURCE topic/README.md:3: beside it F0002, found in F0001"), problems)

    def test_a_reason_for_the_source_settles_it(self):
        self.assertEqual(self.problems(f'F0002: "{FULL}"', "source: the letter that F0002 reprints"), [])
        self.assertEqual(len(self.problems(f'F0002: "{FULL}"', "another reason")), 1)

    def test_an_author_names_the_source(self):
        self.assertEqual(self.problems(f'F0002; Rossi says "{FULL}"'), [])
        self.assertEqual(len(self.problems(f'F0002: "{FULL}", not "So Rossi."')), 2, "a name inside a quotation names nothing")

    def test_the_paragraph_before(self):
        self.assertEqual(self.problems(f'F0001 is a letter.\n\nIt says "{FULL}"'), [])
        self.assertEqual(len(self.problems(f'F0002 is a scan.\n\nIt says "{FULL}"')), 1)

    def test_no_source_named_at_all(self):
        self.assertIn("beside it none", self.problems(f'"{FULL}"')[0])

    def test_fetch_reports_it_too(self):
        self.write("topic/README.md", "# t\n\n" + f'F0002: "{FULL}"' + self.TWO)
        self.ledger()
        self.assertTrue(any(p.startswith("OTHER SOURCE topic/README.md:3: beside it F0002, found in F0001")
                            for p in self.fetch()[1]))


class Before(Base):
    """The words of the source before the quotation."""

    def test_denials_and_conditions(self):
        for text, want in (("It is false that", "false"), ("They do not hold that", "not"), ("If", "if"), ("Unless", "unless"),
                           ("He denies that", "denies"), ("Non", "non"), ("Se", "se"), ("Nega che", "nega"), ("It isn't so that", "isnt"),
                           ("As long as", "as long as"), ("A meno che", "a meno che"), ("If asked, he said that", "earlier: if"),
                           ("He says that", "-")):
            s = quotes.Source(f"One sentence. {text} the state may kill. Another.")
            self.assertEqual(quotes.look_up("the state may kill", s).before, want, text)

    def test_the_sentence_before_does_not_count(self):
        s = quotes.Source("It is not so. The state may kill.")
        self.assertEqual(quotes.look_up("The state may kill", s).before, "-")

    def test_fetch_is_loud(self):
        text = "<p>" + "It is false that the state may kill. " * 1 + "x " * 300 + "</p>"
        self.write("topic/README.md", page('F0001: "the state may kill."'))
        self.ledger()
        get = lambda url: quotes.Source(quotes.plain_text(text.encode(), "text/html"))
        problems = quotes.fetch(self.root, ["topic"], get)[1]
        self.assertTrue(problems[0].startswith("AFTER A DENIAL topic/README.md:3: F0001"), problems)

    def test_it_needs_a_reason_of_its_own(self):
        self.write("topic/README.md", page(f'F0001: "{CUT}"'))
        for reason, want in (("the page says so", 1), ("before: the page gives it", 1), ("the page says so | before: the page gives it", 0)):
            self.ledger(self.row(CUT, "starts late; ends early", "but", reason, before="not"))
            self.assertEqual(len(self.check()[0]), want, reason)


class Readme(unittest.TestCase):
    """The counts in the README are those the tool prints."""

    def test_counts(self):
        root = topics.find_root()
        count = quotes.totals(root)
        number = {4: ("four", "quattro")}[len(topics.covered("quotes", root))]
        printed = "\n".join(quotes.check(root)[1])
        self.assertIn(f"{count['found']} of {count['lines']} quoted texts found in a source", printed)
        for name, wants in (("README.md", (
                f"on {number[0]} topics the words of {count['found']} quotations were found in their sources; see Limits",
                f"has {count['lines']} quoted texts: {count['found']} were found in a source, {count['translation']} are "
                f"translations made by this repository, {count['not found']} were not found by the machine, {count['unreadable']} "
                f"has a source that it cannot read, and {count['not a quotation']} are not quotations")),
                ("README.it.md", (
                f"su {number[1]} temi le parole di {count['found']} citazioni sono state trovate nelle fonti; vedi Limiti",
                f"contiene {count['lines']} testi tra virgolette: {count['found']} sono stati trovati in una fonte, "
                f"{count['translation']} sono traduzioni fatte da questo repository, {count['not found']} non sono stati trovati dalla "
                f"macchina, {count['unreadable']} ha una fonte che la macchina non sa leggere e {count['not a quotation']} non sono citazioni"))):
            text = " ".join(quotes.read(root, name).replace("\n> ", "\n").split())
            for want in wants:
                self.assertIn(want, text, name)


class Configured(Base):
    """The covered topics are those of topics.tsv."""

    def run_tool(self, quoted, *args):
        row = ["topic", "Lib/Topic", "topic/README.md", "topic/README.it.md", "-", "items", "standard", "-",
               "no", "section", quoted, "no"]
        self.write("topics.tsv", "\t".join(topics.FIELDS) + "\n" + "\t".join(row) + "\n")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = quotes.main([*args, self.root])
        return code, out.getvalue()

    def test_a_declared_topic_is_checked(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"'))
        self.ledger()
        code, out = self.run_tool("yes")
        self.assertEqual(code, 1, out)
        self.assertIn("NOT IN LEDGER topic/README.md:3", out)

    def test_no_covered_topic_says_so_and_passes(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"'))
        for args in ((), ("--fetch", "--cache", os.path.join(self.root, "cache"))):
            code, out = self.run_tool("no", *args)
            self.assertEqual((code, out), (0, "quotes: no topic of topics.tsv is under this check, nothing to do\n"))

    def test_no_configuration_fails(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(quotes.main([self.root]), 1)
        self.assertIn("topics.tsv", out.getvalue())


class Extraction(unittest.TestCase):
    def test_entities_and_low_marks(self):
        text = 'a &quot;one&quot;, &ldquo;two&#8221;, &laquo;three&raquo;,\n\u201efour\u201c and \u201efive\u201f &amp; <a title="&quot;">x</a>'
        self.assertEqual([(n, q) for n, q, _ in quotes.quotations(text)[0]],
                         [(1, "one"), (1, "two"), (1, "three"), (2, "four"), (2, "five")])

    def test_line_break_code_and_link_target(self):
        text = 'a `"code"` [x](http://y.z/"q") "one\ntwo" F0001\n\n```\n"fenced"\n```\n'
        self.assertEqual(quotes.quotations(text)[0], [(1, "one two", ["F0001"])])

    def test_only_the_comments_of_lean(self):
        text = '/- "one" -/\ndef s := "string"\n--   p [x]: F0001: "two"\n'
        self.assertEqual([(n, q) for n, q, _ in quotes.quotations(text, True)[0]], [(1, "one"), (3, "two")])

    def test_hash_ignores_the_kind_of_mark_space_and_dash(self):
        self.assertEqual(quotes.digest("the \u2018a\u2019 \u2013\n b"), quotes.digest("the 'a' - b"))
        self.assertNotEqual(quotes.digest("may"), quotes.digest("must"))

    def test_urls_of_the_sources(self):
        urls = quotes.source_urls(page("x"))
        self.assertEqual(urls, {"F0001": [LETTER], "F0002": [SCAN]})


class Fetch(Base):
    def one(self, quote, fid="F0001"):
        self.write("topic/README.md", page(f'{fid}: "{quote}"'))
        self.ledger()
        report, problems = self.fetch()
        return [x for x in report if not x.startswith("NO COPY RECORDED")], problems

    def test_whole(self):
        self.assertEqual(self.one(FULL), ([], []))

    def test_condition_cut_off_is_loud(self):
        report, problems = self.one(CUT)
        self.assertTrue(problems[0].startswith("CONDITION CUT topic/README.md:3:"), problems)
        self.assertIn('goes on with "but"', problems[0])
        self.assertIn("but it is accepted if it is", report[0])

    def test_condition_further_on(self):
        report, problems = self.one("the bridge toll is not presented as a fair price")
        self.assertEqual(problems, [])
        self.assertIn("goes on: later: but", report[0])

    def test_condition_left_out_inside(self):
        report, _ = self.one("In it, the bridge toll is not presented ... open and safe, against the flood, "
                             "even if in reality cases are very rare.")
        self.assertIn("elided; before it: -; goes on: later: but", report[0])

    def test_conditions_of_more_than_one_word(self):
        for more, want in (("as long as it can", "as long as"), ("a meno che non sia", "a meno che"), ("until then", "until"), ("where it is", "where")):
            self.assertEqual(quotes.condition(more.split()), want)
            self.assertEqual(quotes.condition(["x", *more.split()]), "later: " + want)

    def test_even_if_counts_as_if(self):
        self.assertIn('goes on with "if"', self.one("open and safe, against the flood")[1][0])

    def test_altered_word_is_not_found(self):
        self.assertTrue(self.one(FULL.replace("is accepted", "is refused"))[1][0].startswith("NOT FOUND topic/README.md:3:"))

    def test_unreadable_source(self):
        self.assertTrue(self.one("Words of the scan", "F0002")[1][0].startswith("UNREADABLE topic/README.md:3: F0002"))

    def test_note_numbers_apostrophes_hyphens(self):
        self.assertEqual(self.one("Access is not lost. The wou'd of an old-style text."), ([], []))

    def test_write_adds_only_what_was_found(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"', f'"{CUT}"', '"nowhere in the text"', '"Scan" F0002'))
        self.ledger()
        self.fetch(write=True)
        rows, problems = quotes.read_ledger(self.root)
        self.assertEqual([(r["hash"], r["result"], r["goes_on"]) for r in rows["topic/README.md"]],
                         [(quotes.digest(FULL), "whole", "-"), (quotes.digest(CUT), "starts late; ends early", "but")])
        self.assertTrue(problems[0].startswith("NO REASON"))
        words = sorted(p.split()[0] for p in self.check()[0])
        self.assertEqual(words, ["NO", "NOT", "NOT"])

    def copies(self):
        return quotes.read_copies(self.root)

    def run_with(self, text, write=False, today="2026-12-24", more=()):
        def get(url):
            return quotes.Source(text) if url == LETTER else "unreadable"
        return quotes.fetch(self.root, ["topic"], get, write, today)

    def test_the_copy_that_was_read_is_recorded_once_for_each_address(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"', f'F0001: "{CUT}"'))
        self.ledger()
        self.assertIsNone(self.copies()[0])
        report, _ = self.fetch()
        self.assertTrue(any(x.startswith("NO COPY RECORDED " + LETTER) for x in report))
        self.assertIsNone(self.copies()[0], "nothing is written without --write")
        self.fetch(write=True)
        rows, problems = self.copies()
        self.assertEqual((list(rows), problems), ([LETTER], []))
        row, text = rows[LETTER], source(LETTER).text
        self.assertEqual((row["copy"], row["words"], row["reader"], row["date"]),
                         (quotes.copy_of(source(LETTER)), str(len(source(LETTER).spans)), quotes.READER, "2026-12-22"))
        self.assertNotIn(text[:20], open(os.path.join(self.root, quotes.COPIES), encoding="utf-8").read())
        self.assertFalse([x for x in self.fetch()[0] if "COPY" in x or "CHANGED" in x])

    def test_a_source_that_changed_elsewhere_is_reported_and_recorded_again(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"'))
        self.ledger(self.row(FULL))
        self.fetch(write=True)
        new = source(LETTER).text + "\n\nA paragraph added later."
        report, problems = self.run_with(new)
        self.assertEqual(problems, [])
        self.assertTrue(any(x.startswith("SOURCE CHANGED " + LETTER) and "all 1 as recorded" in x for x in report))
        self.assertEqual(self.copies()[0][LETTER]["date"], "2026-12-22")
        self.run_with(new, write=True)
        self.assertEqual(self.copies()[0][LETTER]["date"], "2026-12-24")
        self.assertFalse([x for x in self.run_with(new)[0] if "CHANGED" in x])

    def test_a_result_that_differs_says_whether_the_source_changed(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"'))
        self.ledger(self.row(FULL))
        self.fetch(write=True)
        kept = self.copies()[0][LETTER]
        changed = source(LETTER).text.replace("very rare", "very common")
        _, problems = self.run_with(changed, write=True)
        self.assertTrue(problems[0].startswith("NOT FOUND") and "the source changed since 2026-12-22" in problems[0], problems)
        self.assertEqual(self.copies()[0][LETTER], kept, "a copy is not accepted while a quotation is to settle")
        self.ledger(self.row(FULL, "starts late"))
        _, problems = self.fetch()
        self.assertTrue(problems[0].startswith("LEDGER DIFFERS") and "the same copy as on 2026-12-22" in problems[0], problems)

    def test_another_reader_cannot_be_compared(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"'))
        self.ledger(self.row(FULL))
        self.fetch(write=True)
        path = os.path.join(self.root, quotes.COPIES)
        text = open(path, encoding="utf-8").read().replace(f"\t{quotes.READER}\t", "\t0\t")
        self.write(quotes.COPIES, text)
        self.assertTrue(any(x.startswith("READ BY ANOTHER VERSION") for x in self.fetch()[0]))

    def offline(self):
        return quotes.check(self.root, ["topic"])[0]

    def line(self, **change):
        row = dict(address=LETTER, copy="0" * 24, words="9", reader=quotes.READER, date="2026-12-25", read_at="-", **{})
        row.update(change)
        self.write(quotes.COPIES, "\t".join(quotes.COPY_HEADER) + "\n" + "\t".join(row[c] for c in quotes.COPY_HEADER) + "\n")

    def test_offline_every_source_used_has_a_copy(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"'))
        self.ledger(self.row(FULL))
        self.assertTrue(self.offline()[0].startswith("NO COPY F0001"), "without the file")
        self.line()
        self.assertEqual(self.offline(), [])
        self.write(quotes.COPIES, "\t".join(quotes.COPY_HEADER) + "\n")
        self.assertTrue(self.offline()[0].startswith("NO COPY F0001"))
        self.line(address="https://example.org/gone")
        self.assertEqual([x.split()[0] for x in self.offline()], ["NO", "GONE"])
        for change in (dict(date="1999-01-01"), dict(date="2099-01-01"), dict(date="2026-99-99"), dict(words="0"), dict(reader="999"), dict(reader="\u00b2"),
                       dict(read_at="nowhere"), dict(copy="x")):
            self.line(**change)
            self.assertTrue(self.offline()[0].startswith("BAD COPY"), change)
        with_old = quotes.READER
        quotes.READER = str(int(with_old) + 1)
        try:
            self.line(reader=with_old)
            self.assertTrue(self.offline()[0].startswith("OLD READER"))
        finally:
            quotes.READER = with_old

    def test_a_ledger_with_nothing_found_needs_no_file(self):
        self.write("topic/README.md", page('"word"'))
        self.ledger(self.row("word", "not a quotation", reason="a word", fid="-"))
        self.assertEqual(self.offline(), [])

    def two(self, texts):
        """A topic whose F0001 is at two addresses; texts: {address: text or a word for no text}"""
        other = "https://example.org/second.html"
        self.write("topic/README.md", page(f'F0001: "{FULL}"').replace(f"Letter, {LETTER}", f"Letter, {LETTER} and {other}"))

        def get(url):
            t = texts.get(url, "unreadable")
            return t if t in ("unreadable", "not fetched") else quotes.Source(t)
        return other, get

    def test_the_change_is_ours_only_when_all_was_read_and_is_the_same(self):
        good = source(LETTER).text
        texts = {LETTER: good, "https://example.org/second.html": good + " More."}
        other, get = self.two(texts)
        self.ledger(self.row(FULL))
        run = lambda write=False: quotes.fetch(self.root, ["topic"], get, write, "2026-12-25")
        run(True)
        self.ledger(self.row(FULL, "starts late"))
        self.assertIn("with no copy recorded", run()[1][0])
        self.line(copy=quotes.copy_of(quotes.Source(good)))
        with open(os.path.join(self.root, quotes.COPIES), "a", encoding="utf-8") as fh:
            fh.write("\t".join([other, quotes.copy_of(quotes.Source(good + " More.")), "9", quotes.READER, "2026-12-25", "-"]) + "\n")
        self.assertIn("the change is ours", run()[1][0])
        texts[LETTER] = "not fetched"
        self.assertIn("cannot be told: not read today", run()[1][0])
        texts[LETTER] = "The words have left this page. " * 40
        self.assertIn("the source changed since 2026-12-25", run()[1][0])
        before = self.copies()[0]
        run(True)
        self.assertEqual(self.copies()[0], before, "neither address is recorded while the quotation is to settle")

    def test_only_does_not_record_what_another_topic_uses(self):
        os.makedirs(os.path.join(self.root, "second"))
        for d in ("topic", "second"):
            self.write(d + "/README.md", page(f'F0001: "{FULL}"'))
        self.ledger(self.row(FULL), self.row(FULL, page="second/README.md"))
        get = lambda url: source(url)
        report, _ = quotes.fetch(self.root, ["topic"], get, True, "2026-12-25", covered=["topic", "second"])
        self.assertTrue(any(x.startswith("NOT RECORDED " + LETTER) for x in report))
        self.assertEqual(self.copies()[0], {})
        quotes.fetch(self.root, ["topic", "second"], get, True, "2026-12-25", covered=["topic", "second"])
        self.assertEqual(list(self.copies()[0]), [LETTER])

    def test_an_archived_page_does_not_take_the_place_of_the_live_one(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"'))
        self.ledger(self.row(FULL))
        self.fetch(write=True)
        kept = self.copies()[0]

        def get(url):
            s = quotes.Source(source(LETTER).text + " Archived.") if url == LETTER else "unreadable"
            if url == LETTER:
                s.read_at = quotes.ARCHIVE + "x"
            return s
        report, problems = quotes.fetch(self.root, ["topic"], get, True, "2026-12-25")
        self.assertTrue(any(x.startswith("READ AT ANOTHER ADDRESS") for x in report))
        self.assertEqual((problems, self.copies()[0]), ([], kept))
        version = quotes.READER
        quotes.READER = str(int(version) + 1)  # also on the day the copies are recorded again
        try:
            quotes.fetch(self.root, ["topic"], get, True, "2026-12-25")
            self.assertEqual(self.copies()[0], kept)
        finally:
            quotes.READER = version
        self.line(copy="1" * 24, read_at=quotes.ARCHIVE + "x", date="2026-12-22")
        self.fetch(write=True)
        row = self.copies()[0][LETTER]
        self.assertEqual((row["read_at"], row["copy"]), ("-", kept[LETTER]["copy"]), "the live page takes the place of an archived one")

    def test_a_line_that_cannot_be_read_is_not_lost(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"'))
        self.ledger(self.row(FULL))
        self.write(quotes.COPIES, "\t".join(quotes.COPY_HEADER) + "\nx\ty\n")
        _, problems = self.fetch(write=True)
        self.assertEqual([x.split()[0] for x in problems], ["BAD", "NOTHING"])
        with open(os.path.join(self.root, quotes.COPIES), encoding="utf-8") as fh:
            self.assertIn("x\ty", fh.read())

    def test_an_address_that_is_not_read_is_named(self):
        self.write("topic/README.md", page(f'F0001: "{FULL}"'))
        self.ledger(self.row(FULL, "not fetched", reason="gone"))
        self.line()
        report, _ = quotes.fetch(self.root, ["topic"], lambda url: "not fetched", False, "2026-12-25")
        self.assertTrue(any(x.startswith("NOT READ TODAY " + LETTER) for x in report))

    def test_ledger_that_says_more_than_the_source(self):
        self.write("topic/README.md", page(f'F0001: "{CUT}"'))
        self.ledger(self.row(CUT, "whole"))
        self.assertTrue(self.fetch()[1][0].startswith("LEDGER DIFFERS"))


class Text(unittest.TestCase):
    def test_pdf_has_no_text(self):
        self.assertEqual(quotes.plain_text(b"%PDF-1.4 words", "application/pdf"), "")

    def test_scan_page_break_and_hyphen(self):
        text = quotes.plain_text(b"one sen-\ntence that\n\n42 HEAD OF PAGE\n\ngoes on.\n\nNext.", "text/plain")
        self.assertEqual(text, "one sentence that goes on.\n\nNext.")

    def test_long_s(self):
        old = quotes.Source("The fame perfon, if he is fo. " + "Thefe perfon fuch. " * 10)
        self.assertTrue(quotes.look_up("same person, if he is so", old))
        self.assertFalse(quotes.look_up("same person, is he is so", old))

    def test_abbreviation_does_not_end_a_sentence(self):
        s = quotes.Source("It holds, cf. No. 5 of the text, if asked.")
        self.assertEqual(quotes.look_up("It holds, cf.", s)[:2], ("ends early", "later: if"))

    def test_fetcher_keeps_a_failure(self):
        with tempfile.TemporaryDirectory() as cache:
            fetcher = quotes.Fetcher(cache, pause=0)
            calls = []

            def refuse(request, timeout):
                calls.append(request.full_url)
                raise OSError("refused")
            before, quotes.urllib.request.urlopen = quotes.urllib.request.urlopen, refuse
            try:
                self.assertEqual(fetcher.source("https://example.org/a"), "not fetched")
                self.assertEqual(quotes.Fetcher(cache, pause=0).source("https://example.org/a"), "not fetched")
            finally:
                quotes.urllib.request.urlopen = before
            self.assertEqual(len(calls), 2, "the address and its archived copy, once each")

    def test_the_version_of_the_reader_goes_up_with_the_reader(self):
        """The copies are compared by the text that plain_text takes out of a download. When this fails, the text of the samples has
        changed: raise quotes.READER, put the new value here, and record the copies again (--fetch --write). It sees only what the
        samples have in them: whoever changes the reader raises the version."""
        strip = quotes.Strip
        tags = "".join(f"<{t}>in {t}</{t}> after {t} " for t in sorted(strip.BLOCK | strip.SKIP | {"td", "dd", "dt", "h4", "title", "a", "em", "nav"}))
        page_ = HTML.encode("utf-8") + f"<p>{tags}a<br>b n<sup>12</sup> e<sup>th</sup> co\u00adop [123] [1234] &amp; \u2019</p>".encode("utf-8")
        scan = (b"one sen-\ntence that\n\n42 HEAD OF PAGE\n\ngoes on [3].\n\nNext.\r\n\r\nA para-\r\ngraph; broken\n\nhere, but not.\n\nhere "
                + b"X" * 80 + b"\n\n17\n\n" + b"LONG CAPITALS " * 6 + b"\n\nSHORT CAPITALS\n\nsoft\xac\nhyphen\r\n\r\nhe said \"so\"\n\nand went on. \x93cp\x94 end \xe8")
        out = quotes.plain_text(page_, "text/html") + "\x00" + quotes.plain_text(scan, "text/plain")
        self.assertEqual((quotes.READER, quotes.copy_of(quotes.Source(out))), ("1", GOLDEN))

    def test_command_needs_a_cache(self):
        with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
            quotes.main(["--fetch"])


if __name__ == "__main__":
    unittest.main()
