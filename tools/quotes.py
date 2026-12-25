#!/usr/bin/env python3
"""quotes.py - the quotations of the pages against the texts they come from.

Lean checks that a conclusion follows from its premises. It cannot see that a premise quotes words the
source does not have, or stops before the source says "but" or "only if". This tool looks at the words.
Standard library only.

Commands:

    python3 tools/quotes.py [ROOT]
        Offline (run by verify.sh). A topic is covered when its `quotes` is `yes` in topics.tsv; with none
        covered the tool says so and exits 0. Every text between double quotation marks on a page of a covered
        topic (README.md, README.it.md, the comments of the snippets) must have a line in
        tools/quotes.tsv, found by the hash of its words and punctuation. Problems, one line each with
        file:line, exit 1:
          CHANGED        a quotation with no line, in the place of a line whose quotation is gone
          NOT IN LEDGER  a quotation with no line
          GONE           a line whose quotation is no longer on the page
          NO REASON      a line that needs a reason (see REASONED, and "before", "source" below) and has none
          SHARED REASON  one reason for two texts that are "not a quotation"
          BAD LABEL      "translation" on a page that is not README.it.md
          BAD REASON     "of HASH", where that text of README.md is missing or has the other label
          OTHER SOURCE   the source of the line is not one named beside the quotation; both ids are given
          BAD LINE       a ledger line that cannot be read; UNPAIRED: an odd quotation mark
        The counts per topic follow, and per folder the quotations that nothing covers.

    python3 tools/quotes.py --fetch --cache DIR [--only TOPIC,TOPIC] [--write] [ROOT]
        Downloads each source of the "## Sources" list once into DIR (outside the repository), looks for
        each quotation, and reads on to the end of the sentence of the source. Prints one entry for each
        quotation that is not whole, with what was left out. The words:
          CONDITION CUT  the source goes on with "but", "if", "only", "unless" ... (CONDITION)
          CUT            the source goes on; "later: if" when such a word comes further on
          AFTER A DENIAL the quotation follows "it is false that", "not", "if", "unless" ... (BEFORE);
                         "earlier: not" when other words stand between
          FOUND, LABELLED  a "translation" or "not a quotation" whose words are in a source of the page:
                         printed for a person to read, not counted as a problem
          NOT FOUND      the source was read and does not have these words
          NOT FETCHED    no copy of the source could be downloaded
          UNREADABLE     a copy was downloaded and holds no text that can be read
          LEDGER DIFFERS the text was found, and the ledger line says something else
        --write adds a ledger line only for a quotation that was found, with an empty reason where one is
        needed: a person reads the sentence and writes it. The other results are entered by hand.

The ledger, tab-separated: page, source (F-id or "-"), hash, result, before (the denial or condition that
stands before the quotation in its sentence, or "-"), goes-on (the condition word that was left out, or
"-"), date, reason. The reason has up to three parts, separated by " | ": what was left out after the
quotation or, for a label, why; "before: ..."; "source: ...", when the source is not one named beside the
quotation. On README.it.md "of HASH" says: the Italian of that text of README.md.
Named beside: the F-ids of the paragraph, list item or table row, and the authors of the "## Sources" list
who are named there outside quotation marks; when there is none, those of the last paragraph that has one.
No text of a source is stored.

The copies, tools/source-copies.tsv, tab-separated, one line for each address in which a quotation was found: address, copy
(a hash of the text taken out of the download), words (how many it has), reader (the version of the code that takes
the text out), date (the day of the download), read_at (the address of the text, when it is another: a text file
beside a scan, an archived page; else "-"). The hash is of the text and not of the file: the code of a page (scripts,
styles, attributes) can change at every download with the same text. A menu or a date that a reader of the page sees is
text, and a change of it is reported as a change of the source. --fetch compares:
          NO COPY RECORDED         the address has no line yet
          SOURCE CHANGED           the text is not the one recorded; how many of its quotations are as recorded
          READ BY ANOTHER VERSION  the line was written by another reader and cannot be compared
          READ AT ANOTHER ADDRESS  another text, read elsewhere than the recorded one (an archived page): not compared
          NOT READ TODAY           an address with a line could not be read
and a quotation that is NOT FOUND or LEDGER DIFFERS says whether its source changed. "The change is ours" is said only
when every address of the source the ledger names was read and is the copy recorded. --write records the copy of an
address whose quotations are all as recorded, and not that of an address used by a topic left out with --only.
Offline: NO COPY (a source with quotations found and no line for any of its addresses), OLD READER, BAD COPY, and GONE
(an address that no covered page names). Whether a hash is right is seen only by reading the source again. When a
source has several addresses, the ledger does not say in which one a quotation was found.

Results of the ledger: `whole`; `starts late`,
`ends early`, `elided`, joined by "; " when more than one holds; and, not checked: `not found`, `not fetched`,
`unreadable`; `translation` (words this page translated: no quotation of the original can be looked up);
`not a quotation` (a word that is mentioned, a gloss).

What it does not see: whether a quotation is fair, whether the attribution is right, a quotation in single
marks, in a block with no marks, or inside backticks and code blocks; whether a reason is true. Capitals, accents and punctuation are not compared with the source,
nor f with s where an old print was scanned.
When the words occur more than once in a source, the place reported is one where they are whole or end a
sentence, else the first; "places" gives the number.
"""
import argparse
import bisect
import collections
import datetime
import difflib
import functools
import hashlib
import html
import html.parser
import json
import os
import re
import sys
import time
import unicodedata
import urllib.request

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import topics as config  # noqa: E402

LEDGER = "tools/quotes.tsv"
COPIES = "tools/source-copies.tsv"
ARCHIVE = "https://web.archive.org/web/"
COPY_HEADER = ["address", "copy", "words", "reader", "date", "read_at"]
READER = "1"  # goes up when plain_text or Source takes another text out of the same download (a test holds it)
HEADER = ["page", "source", "hash", "result", "before", "goes_on", "date", "reason"]
NOT_TOPICS = {"tools", "docs", "assets"}
FOUND = {"whole", "starts late", "ends early", "elided"}
UNCHECKED = {"not found", "not fetched", "unreadable"}
OTHER = {"translation", "not a quotation"}
REASONED = {"ends early", "elided"} | OTHER | UNCHECKED

def by_first_word(text):
    """{first word: [phrase]}; "as_long_as" is one phrase of three words."""
    out = {}
    for p in (tuple(w.split("_")) for w in text.split()):
        out.setdefault(p[0], []).append(p)
    return out


CONDITION = by_first_word(
    "but if only unless except when provided although though however until where as_long_as so_long_as "
    "ma se solo soltanto purche salvo quando tranne eccetto benche sebbene pero finche a_meno_che")
# what turns a sentence round when it stands before the quotation
BEFORE = by_first_word(
    "not no never nor neither none nothing nobody cannot cant dont doesnt didnt isnt arent wasnt wont without "
    "false untrue deny denies denied denying doubt doubts rejects rejected refuses "
    "if unless except provided until when whether suppose supposing only as_long_as so_long_as "
    "non ne mai nessun nessuno nessuna niente senza falso falsa nega negano negare negato dubita dubbio rifiuta "
    "se salvo purche finche quando solo soltanto a_meno_che")
# words that may stand between that word and the quotation: "it is false THAT THE state may kill"
FILLER = set("that the a an to be it is of che il lo la i gli le l un uno una di e si".split())
# words that may stand before the condition word: ", even if", "and only when"
LEAD = {"and", "or", "even", "e", "o", "anche"}
ABBREV = set("cf n no nn nos p pp vol vols st art ch sec s ss mr mrs dr prof ed eds etc viz ie eg i e g "
             "op cit ibid vs cann can".split())
USER_AGENT = "Mozilla/5.0 (compatible; quotation-check)"
# sources whose entry on the page gives the address in words ("same copy")
EXTRA = {"F0193": ["F0192"], "F0194": ["F0192", "F0193"], "F0198": ["F0197"], "F0199": ["F0195"], "F0200": ["F0195"]}
MARKS = "\"\u201c\u201d\u201e\u201f\u00ab\u00bb"


# --- the quotations of a page -------------------------------------------------------------------------

def normalize(text):
    """The form that is hashed: one kind of space, quotation mark and dash."""
    text = unicodedata.normalize("NFC", text)
    text = re.sub(f"[{MARKS}]", '"', re.sub("[\u2018\u2019`]", "'", text))
    text = re.sub("[\u2010-\u2015]", "-", text).replace("\u2026", "...")
    return " ".join(text.split())


def digest(text):
    return hashlib.blake2b(normalize(text).encode("utf-8"), digest_size=12).hexdigest()


def blank(match):
    return re.sub(r"[^\n]", " ", match.group(0))


def blocks(text, lean):
    """(offset, block) for each piece of prose; the characters keep their offsets."""
    if lean:
        keep = list(re.sub(r"[^\n]", " ", text))
        for m in re.finditer(r"/-(.*?)-/|--([^\n]*)", text, re.S):
            g = 1 if m.group(1) is not None else 2
            keep[m.start(g):m.end(g)] = text[m.start(g):m.end(g)]
        text = "".join(keep)
    else:
        text = re.sub(r"^```.*?^```", blank, text, flags=re.S | re.M)
        text = re.sub(r"`[^`\n]*`", blank, text)
        text = re.sub(r"\]\([^)\n]*\)", blank, text)
        text = re.sub(r"<[a-zA-Z/!][^>]*>", blank, text)
    start, pos, out = 0, 0, []
    for line in text.splitlines(keepends=True):
        new = not line.strip() or re.match(r"\s*(\||#|[-*]\s|\d+\.\s)", line)
        if new and text[start:pos].strip():
            out.append((start, text[start:pos]))
        if new:
            start = pos
        pos += len(line)
    if text[start:].strip():
        out.append((start, text[start:]))
    return out


def entity(match):
    """A quotation mark that is written as an entity of HTML; any other entity stays."""
    char = html.unescape(match.group(0))
    return char if char in tuple(MARKS) else match.group(0)


def quotations(text, lean=False, authors=None):
    """([(line, quotation, [F-ids named beside it, by distance])], [line of an unpaired mark])."""
    found, unpaired, before = [], [], []
    if not lean:
        text = re.sub(r"&#?\w+;", entity, text)
    for start, block in blocks(text, lean):
        marks = [m.start() for m in re.finditer(f"[{MARKS}]", block)]
        if len(marks) % 2:
            unpaired.append(text.count("\n", 0, start + marks[-1]) + 1)
        ids = [(m.start(), m.group(0)) for m in re.finditer(r"\bF\d{4}\b", block)]
        outside = block
        for a, b in zip(marks[::2], marks[1::2]):
            outside = outside[:a] + " " * (b - a) + outside[b:]
        for name, works in (authors or {}).items():
            if not {i for _, i in ids} & set(works):  # an id says which work of the author; the name alone does not
                ids += [(m.start(), i) for m in re.finditer(rf"\b{name}\b", outside) for i in works]
        before = named = ids or before
        for a, b in zip(marks[::2], marks[1::2]):
            quote = block[a + 1:b]
            if not words(quote):
                continue
            near = sorted(named, key=lambda i: min(abs(i[0] - a), abs(i[0] - b)))
            line = text.count("\n", 0, start + a) + 1
            found.append((line, " ".join(quote.split()), list(dict.fromkeys(i for _, i in near))))
    return found, unpaired


def topic_pages(root, topic):
    out = [f"{topic}/{n}" for n in ("README.md", "README.it.md") if os.path.exists(os.path.join(root, topic, n))]
    folder = os.path.join(root, topic, "snippets")
    if os.path.isdir(folder):
        out += [f"{topic}/snippets/{n}" for n in sorted(os.listdir(folder)) if n.endswith(".lean")]
    return out


def read(root, rel):
    with open(os.path.join(root, rel), encoding="utf-8") as fh:
        return fh.read()


def authors_of(root, topic):
    """{surname: [F-ids]} of the "## Sources" list: "- F0184: Locke, An Essay ...", "- F0188: Grice 1941, ..."."""
    out = {}
    if os.path.exists(os.path.join(root, topic, "README.md")):
        for fid, name in re.findall(r"^- (F\d{4}): ([A-Z]\w+)(?=,| \d| and )", read(root, topic + "/README.md"), re.M):
            out.setdefault(name, []).append(fid)
    return out


def page_quotations(root, rel):
    return quotations(read(root, rel), rel.endswith(".lean"), authors_of(root, rel.split("/")[0]))


# --- offline: the pages against the ledger --------------------------------------------------------------

def parts_of(result):
    return set(result.split("; "))


def reasons(row):
    """{"": why the text is cut or labelled, "before": ..., "source": ...} of the reason of a line."""
    out = {}
    for part in filter(None, (p.strip() for p in row["reason"].split(" | "))):
        m = re.match(r"(before|source): *(.+)", part)
        out[m.group(1) if m else ""] = m.group(2) if m else part
    return out


def label_problems(rows):
    """The labels that take a text out of the look-up."""
    problems = []
    for page, lines in rows.items():
        twin = {r["hash"]: r["result"] for r in rows.get(page.replace("README.it.md", "README.md"), [])}
        shared = {}
        for row in lines:
            where, why = f"{LEDGER}:{row['line']}: {page}", reasons(row).get("", "")
            if row["result"] == "translation" and not page.endswith(".it.md"):
                problems.append(f"BAD LABEL {where}: a translation can only stand on README.it.md")
            of = re.fullmatch(r"of ([0-9a-f]{24})", why)
            if row["result"] not in OTHER or not why:
                continue
            if row["result"] == "translation" and page.endswith(".it.md") and not of:
                problems.append(f"BAD REASON {where}: a translation names the English text it translates (of HASH)")
                continue
            if of:
                if (not page.endswith(".it.md") or of.group(1) not in twin
                        or (twin[of.group(1)] == "not a quotation") != (row["result"] == "not a quotation")):
                    problems.append(f"BAD REASON {where}: \"{row['result']}\" of a text that README.md does not have, "
                                    "or has with the other label")
            elif row["result"] == "not a quotation":
                if why in shared:
                    problems.append(f"SHARED REASON {where}: the same as line {shared[why]}")
                shared.setdefault(why, row["line"])
    return problems


def read_ledger(root):
    """({page: [row]}, problems); a row is a dict with its line number."""
    rows, problems = {}, []
    path = os.path.join(root, LEDGER)
    if not os.path.exists(path):
        return rows, [f"BAD LINE {LEDGER}:1: no ledger"]
    for i, line in enumerate(read(root, LEDGER).splitlines(), 1):
        cells = line.split("\t")
        if i == 1 or not line.strip():
            if i == 1 and cells != HEADER:
                problems.append(f"BAD LINE {LEDGER}:1: the header is not {' '.join(HEADER)}")
            continue
        row = dict(zip(HEADER, cells), line=i)
        kinds = parts_of(row.get("result", ""))
        single = "whole" in kinds or not kinds <= FOUND
        if (len(cells) != len(HEADER) or not kinds <= FOUND | UNCHECKED | OTHER or (single and len(kinds) > 1)
                or not re.fullmatch(r"[0-9a-f]{24}", row["hash"])
                or not re.fullmatch(r"\d{4}-\d{2}-\d{2}", row["date"])
                or not re.fullmatch(r"F\d{4}" if kinds <= FOUND else r"F\d{4}|-", row["source"])):
            problems.append(f"BAD LINE {LEDGER}:{i}: a column, the result, the hash, the date or the source")
            continue
        if any(r["hash"] == row["hash"] for r in rows.get(row["page"], [])):
            problems.append(f"BAD LINE {LEDGER}:{i}: the same quotation of the same page twice")
            continue
        why = reasons(row)
        if (kinds & REASONED or row["goes_on"] != "-") and not why.get(""):
            problems.append(f"NO REASON {LEDGER}:{i}: {row['page']}: \"{row['result']}\" needs one")
        if row["before"] != "-" and not why.get("before"):
            problems.append(f"NO REASON {LEDGER}:{i}: {row['page']}: \"{row['before']}\" stands before the quotation, "
                            "\"before: ...\" is needed")
        rows.setdefault(row["page"], []).append(row)
    return rows, problems + label_problems(rows)


def copy_of(source):
    return hashlib.blake2b(source.text.encode("utf-8"), digest_size=12).hexdigest()


def real_day(text, today=None):
    """A day that exists, not before this record was thought of and not after tomorrow (the clock of the writer may be ahead)."""
    try:
        day = datetime.date.fromisoformat(text) if re.fullmatch(r"\d{4}-\d{2}-\d{2}", text) else None
    except ValueError:
        day = None
    last = datetime.date.fromisoformat(today) if today else datetime.date.today()
    return bool(day) and datetime.date(2026, 12, 22) <= day <= last + datetime.timedelta(days=1)


def read_copies(root, today=None):
    """({address: row} or None without the file, problems)."""
    if not os.path.exists(os.path.join(root, COPIES)):
        return None, []
    rows, problems = {}, []
    for i, line in enumerate(read(root, COPIES).splitlines(), 1):
        cells = line.split("\t")
        if i == 1:
            if cells != COPY_HEADER:
                problems.append(f"BAD COPY {COPIES}:1: the header is not {' '.join(COPY_HEADER)}")
            continue
        row = dict(zip(COPY_HEADER, cells), line=i)
        if (len(cells) != len(COPY_HEADER) or not re.match(r"https?://", row["address"]) or row["address"] in rows
                or not re.fullmatch(r"[0-9a-f]{24}", row["copy"]) or not re.fullmatch(r"[1-9]\d*", row["words"])
                or not re.fullmatch(r"[0-9]+", row["reader"]) or int(row["reader"]) > int(READER) or not real_day(row["date"], today)
                or not re.fullmatch(r"-|https?://\S+", row["read_at"])):
            problems.append(f"BAD COPY {COPIES}:{i}: a column, the date, the reader, or the same address twice")
            continue
        rows[row["address"]] = row
    return rows, problems


def topic_urls(root, topic):
    """{F-id: [address]} of the "## Sources" lists of a topic."""
    urls = {}
    for rel in topic_pages(root, topic)[:2]:
        for fid, more in (source_urls(read(root, rel)) if rel.endswith(".md") else {}).items():
            urls[fid] = list(dict.fromkeys(urls.get(fid, []) + more))
    return urls


def check_copies(root, covered, ledger):
    """(problems, report lines) of tools/source-copies.tsv, offline."""
    copies, problems = read_copies(root)
    used = {r["source"] for rows in ledger.values() for r in rows if parts_of(r["result"]) <= FOUND}
    if copies is None:
        return [f"NO COPY {', '.join(sorted(used))}: quotations were found in them, and there is no {COPIES}"] if used else [], []
    problems += [f"OLD READER {COPIES}:{r['line']}: read by version {r['reader']}, now {READER}: record the copy again (--fetch --write)"
                 for r in copies.values() if r["reader"] != READER]
    named = {}
    for topic in covered:
        for fid, urls in topic_urls(root, topic).items():
            named[fid] = named.get(fid, []) + urls
    problems += [f"NO COPY {fid}: quotations were found in it, and none of its addresses is in {COPIES}"
                 for fid in sorted(used) if fid in named and not any(u in copies for u in named[fid])]
    known = {u for urls in named.values() for u in urls}
    problems += [f"GONE {COPIES}:{r['line']}: {a} is not an address of a covered page" for a, r in copies.items() if a not in known]
    return problems, [f"quotes: {len(copies)} copies of sources recorded"]


def other_source(rel, line, quote, near, fid):
    return (f"OTHER SOURCE {rel}:{line}: beside it {', '.join(near) or 'none'}, found in {fid}: \"{quote[:90]}\"; "
            "\"source: ...\" in the ledger says why")


def compare(rel, quotes, rows):
    """Problems of one page: its quotations against its ledger lines."""
    first = {}
    for line, quote, _ in quotes:
        first.setdefault(digest(quote), (line, quote))
    page, ledger = list(first), [r["hash"] for r in rows]
    missing, gone = set(page) - set(ledger), set(ledger) - set(page)
    at = {r["hash"]: r["line"] for r in rows}
    problems = []
    for _, a, b, c, d in difflib.SequenceMatcher(None, ledger, page, autojunk=False).get_opcodes():
        old, new = [h for h in ledger[a:b] if h in gone], [h for h in page[c:d] if h in missing]
        for k, h in enumerate(new):
            line, quote = first[h]
            word, where = ("CHANGED", f" (was line {at[old[k]]} of the ledger)") if k < len(old) else ("NOT IN LEDGER", "")
            problems.append(f"{word} {rel}:{line}: \"{quote[:90]}\"{where}")
        for h in old[len(new):]:
            problems.append(f"GONE {LEDGER}:{at[h]}: its quotation is no longer on {rel}")
    found = {r["hash"]: r for r in rows if parts_of(r["result"]) <= FOUND and "source" not in reasons(r)}
    for line, quote, near in quotes:
        row = found.get(digest(quote))
        if row and row["source"] not in near:
            problems.append(other_source(rel, line, quote, near, row["source"]))
    return problems


def tally(rows):
    """{result: lines, "found": lines, "lines": lines}; a line with two results counts under both."""
    count = dict.fromkeys(["lines", "found", *FOUND, *UNCHECKED, *OTHER], 0)
    for row in rows:
        kinds = parts_of(row["result"])
        for kind in kinds:
            count[kind] += 1
        count["lines"] += 1
        count["found"] += kinds <= FOUND
    return count


def covered_topics(root, covered=None):
    """The topics given, else those that topics.tsv puts under this check."""
    return config.covered("quotes", root) if covered is None else covered


def totals(root, covered=None):
    """The tally of all the covered topics: the counts of the README."""
    ledger = read_ledger(root)[0]
    return tally(r for t in covered_topics(root, covered) for rel in topic_pages(root, t) for r in ledger.get(rel, []))


def check(root, covered=None):
    """(problems, report lines)."""
    covered = covered_topics(root, covered)
    ledger, problems = read_ledger(root)
    report, seen = [], set()
    for topic in covered:
        pages = topic_pages(root, topic)
        for rel in pages:
            seen.add(rel)
            quotes, unpaired = page_quotations(root, rel)
            problems += [f"UNPAIRED {rel}:{n}: an odd number of quotation marks" for n in unpaired]
            problems += compare(rel, quotes, ledger.get(rel, []))
        count = tally(r for rel in pages for r in ledger.get(rel, []))
        report.append(f"quotes {topic}: {count['lines']} in the ledger, found in the source {count['found']} "
                      f"(whole {count['whole']}, starts late {count['starts late']}, "
                      f"ends early {count['ends early']}, elided {count['elided']}){others(count)}")
    problems += [f"GONE {LEDGER}:{rows[0]['line']}: {rel} is not a page of a covered topic"
                 for rel, rows in ledger.items() if rel not in seen]
    more, said = check_copies(root, covered, ledger)
    problems += more
    count = totals(root, covered)
    report.append(f"quotes: {len(covered)} topic(s), {count['found']} of {count['lines']} quoted texts found in a source{others(count)}")
    report += said
    return problems, report + uncovered(root, seen)


def others(count):
    return "".join(f", {k} {count[k]}" for k in sorted(UNCHECKED | OTHER) if count[k])


def uncovered(root, seen):
    """One line per folder: quotations on pages that no ledger covers."""
    out = []
    for top in sorted(os.listdir(root)):
        path = os.path.join(root, top)
        if top.startswith(".") or top in NOT_TOPICS or not os.path.isdir(path):
            continue
        count = 0
        for folder, dirs, files in os.walk(path):
            dirs.sort()
            for name in files:
                rel = os.path.relpath(os.path.join(folder, name), root).replace(os.sep, "/")
                if name.endswith((".md", ".lean")) and rel not in seen:
                    count += len({digest(q) for _, q, _ in page_quotations(root, rel)[0]})
        if count:
            out.append(f"quotes {top}: NOT COVERED {count}")
    return out


# --- the text of a source -------------------------------------------------------------------------------

class Strip(html.parser.HTMLParser):
    BLOCK = {"p", "div", "li", "ul", "ol", "br", "h1", "h2", "h3", "h4", "h5", "h6", "td", "th", "tr", "table",
             "blockquote", "section", "article", "title", "hr", "dd", "dt"}
    SKIP = {"script", "style", "noscript", "template", "svg"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out, self.skip, self.sup = [], 0, None

    def handle_starttag(self, tag, attrs):
        if tag in self.SKIP:
            self.skip += 1
        elif tag == "sup":
            self.sup = len(self.out)
        elif tag in self.BLOCK:
            self.out.append(" " if tag == "br" else "\n\n")

    def handle_endtag(self, tag):
        if tag in self.SKIP:
            self.skip = max(0, self.skip - 1)
        elif tag == "sup" and self.sup is not None:
            if re.fullmatch(r"[\s\[\](),*\d]*", "".join(self.out[self.sup:])):
                del self.out[self.sup:]
            self.sup = None
        elif tag in self.BLOCK:
            self.out.append("\n\n")

    def handle_data(self, data):
        if not self.skip:
            self.out.append(re.sub(r"\s+", " ", data))


def plain_text(data, kind=""):
    """The text of a download, paragraphs separated by an empty line; "" when there is none to read."""
    if data[:5] == b"%PDF-" or b"\x00" in data[:2000]:
        return ""
    meta = re.search(rb"charset=[\"']?([\w-]+)", data[:3000])
    for name in ([meta.group(1).decode()] if meta else []) + ["utf-8", "cp1252", "latin-1"]:
        try:
            text = data.decode(name)
            break
        except (UnicodeDecodeError, LookupError):
            continue
    if "html" in kind or re.search(r"<(html|body|p)\b", text[:5000], re.I):
        strip = Strip()
        strip.feed(text)
        strip.close()
        text = "".join(strip.out)
    else:
        text = text.replace("\r\n", "\n")
        # running heads and page numbers of a scan stand in the middle of a sentence
        lines = [x for x in text.split("\n") if not x.strip() or len(x) > 75 or re.search(r"[a-z]", x)]
        text = re.sub(r"[-\u00ac]\s*\n\s*(?=[a-z])", "", "\n".join(lines))
        text = re.sub(r"(?<![.?!:;\"')\u201d])\s*\n\s*\n\s*(?=[a-z])", " ", text)
    text = re.sub(r"\[\s*\d{1,3}\s*\]", "", text)
    paragraphs = (" ".join(p.split()) for p in re.split(r"\n\s*\n", text))
    return "\n\n".join(p for p in paragraphs if p)



@functools.lru_cache(maxsize=None)
def fold_one(ch):
    if ch in "'\u2018\u2019":
        return "\x00"
    special = {"\u2010": "-", "\u2011": "-", "\u017f": "s", "\u00e6": "\x01", "\u0153": "\x02"}
    return (special.get(ch.lower()) or unicodedata.normalize("NFKD", ch)[0]).lower()[0]


def fold(text):
    """Lower case, no accents, one output character for each input character."""
    return "".join(map(fold_one, text))


def spans(text):
    """[(word, start, end)]: an apostrophe or hyphen inside a word is dropped, ae and oe are written out."""
    out = []
    for m in re.finditer("[a-z0-9\x00\x01\x02]+(?:-[a-z][a-z0-9\x00\x01\x02]*)*", fold(text)):
        word = m.group(0)
        if not word.isalpha():
            word = re.sub("[\x00-]", "", word).replace("\x01", "ae").replace("\x02", "oe")
            word = re.sub(r"(?<=[a-z]{3})\d{1,2}$", "", word)  # the number of a note
        if word:
            out.append((word, m.start(), m.end()))
    return out


def words(text):
    return [w for w, _, _ in spans(text)]


def long_s(word):
    """A scan of an old print reads the long s as f: from three letters on, f and s count as one letter."""
    return {"fo": "so"}.get(word, word) if len(word) < 3 else word.replace("f", "s")


class Source:
    """A text that quotations are looked up in."""

    def __init__(self, text):
        self.text, self.spans = text, spans(text)
        self.old_print = len(re.findall(r"\b(?:thefe|perfon|himfelf|fuch|muft|effe|poffe|ipfe)\b", text)) > 20
        if self.old_print:
            self.spans = [(long_s(w), a, b) for w, a, b in self.spans]
        self.joined, self.starts, pos = "", [], 1
        for w, _, _ in self.spans:
            self.starts.append(pos)
            pos += len(w) + 1
        self.joined = " " + " ".join(w for w, _, _ in self.spans) + " "

    def places(self, needle, low=0):
        """Word ranges (first, last + 1) where the words stand, from word `low` on."""
        want, at = " " + " ".join(map(long_s, needle) if self.old_print else needle) + " ", 0
        if low:
            at = self.starts[low] - 1 if low < len(self.starts) else len(self.joined)
        while (at := self.joined.find(want, at)) >= 0:
            first = bisect.bisect_left(self.starts, at + 1)
            yield first, first + len(needle)
            at += 1

    def sentence(self, start, end):
        """Offsets of the sentence(s) around text[start:end]."""
        left = max((m.end() for m in ENDS.finditer(self.text, max(0, start - 6000), start) if real_end(self.text, m)),
                   default=max(0, start - 6000))
        for m in ENDS.finditer(self.text, max(0, end - 1)):
            if real_end(self.text, m):
                return left, m.end()
        return left, len(self.text)


ENDS = re.compile("\n\n|[.?!][\"'\u201d\u2019)\\]\u00bb]*(?=\\s+[\"'\u201c\u2018(\\[\u00ab]*[A-Z0-9\u00c0-\u00de]|\\s*$|\\s*\n)")


def real_end(text, m):
    if m.group(0)[0] != ".":
        return True
    before = re.search(r"(\w+)$", text[max(0, m.start() - 12):m.start()])
    return not (before and (before.group(1).lower() in ABBREV or re.fullmatch(r"[A-Z]", before.group(1))))


GAP = re.compile(r"\[[^\]]*\]|\.\.\.|\u2026")


Hit = collections.namedtuple("Hit", "result goes_on left right before places")


def look_up(quote, source):
    """None, or a Hit: left and right are the rest of the sentence, `before` the denial or condition in left."""
    pieces = [w for w in (words(p) for p in GAP.split(quote)) if w]
    if not pieces:
        return None
    hits = []
    for first, last in source.places(pieces[0]):
        cursor, inner = last, []
        for piece in pieces[1:]:
            step = next(source.places(piece, cursor), None)
            if step is None or step[0] - cursor > 400:
                break
            inner += [w for w, _, _ in source.spans[cursor:step[0]]]
            cursor = step[1]
        else:
            start, end = source.spans[first][1], source.spans[cursor - 1][2]
            a, b = source.sentence(start, end)
            before, after = source.text[a:start], source.text[end:b]
            kinds = (["starts late"] * bool(words(before)) + ["ends early"] * bool(words(after))
                     + ["elided"] * bool(GAP.search(quote)))
            hits.append(("; ".join(kinds) or "whole", condition(words(after), inner),
                         before.strip(), after.strip(), turned(words(before))))
    if not hits:
        return None
    best = next((h for h in hits if h[0] == "whole"), next((h for h in hits if "ends early" not in h[0]), hits[0]))
    return Hit(*best, len(hits))


def phrase(text, at, phrases):
    """The phrase of the list that stands at word `at`, or None."""
    if at >= len(text):
        return None
    return next((" ".join(p) for p in phrases.get(text[at], ()) if tuple(text[at:at + len(p)]) == p), None)


def condition(after, inner=()):
    """The condition word that was left out: "if" when it comes next, "later: if" further on, or "-"."""
    lead, text = 0, list(inner) + after
    while lead < len(after) and after[lead] in LEAD:
        lead += 1
    late = next(filter(None, (phrase(text, i, CONDITION) for i in range(len(text)))), None)
    return phrase(after, lead, CONDITION) or (f"later: {late}" if late else "-")


def turned(left):
    """The last denial or condition before the quotation: "not" when it stands next to it, else "earlier: not", or "-"."""
    for at in range(len(left) - 1, -1, -1):
        word = phrase(left, at, BEFORE)
        if word:
            rest = left[at + len(word.split()):]
            near = set(rest) <= FILLER or (len(rest) < 4 and rest[-1] in ("that", "che"))  # "do not hold that"
            return word if near else f"earlier: {word}"
    return "-"


# --- fetch ----------------------------------------------------------------------------------------------

def source_urls(text):
    """{F-id: [URL]} of the "## Sources" list of a page."""
    out = {}
    part = re.split(r"^## (?:Sources|Fonti)\b.*$", text, flags=re.M)[-1].split("\n## ")[0]
    for item in re.split(r"^- (?=F\d{4}\b)", part, flags=re.M)[1:]:
        item = item.split("\n\n")[0]
        out[item[:5]] = [u.rstrip(".,;)") for u in re.findall(r"https?://[^\s`]+", item)]
    for fid in out:
        for extra in EXTRA.get(fid, []):
            out[fid] = out[fid] + (out.get(extra, []) if extra.startswith("F") else [extra])
    return out


class Fetcher:
    """One request at a time, each address once; a failure is kept too."""

    def __init__(self, cache, pause=2.0):
        self.cache, self.pause, self.memory, self.dated = cache, pause, {}, {}
        os.makedirs(cache, exist_ok=True)

    def get(self, url):
        """(bytes or None, content type)."""
        path = os.path.join(self.cache, hashlib.blake2b(url.encode(), digest_size=12).hexdigest())
        if not os.path.exists(path + ".json"):
            time.sleep(self.pause)
            info = {"url": url, "date": datetime.date.today().isoformat(), "type": "", "error": ""}
            try:
                request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
                with urllib.request.urlopen(request, timeout=90) as answer:
                    info["type"] = answer.headers.get("Content-Type", "")
                    data = answer.read()
                with open(path, "wb") as fh:
                    fh.write(data)
            except (OSError, ValueError) as err:
                info["error"] = str(err) or type(err).__name__
            with open(path + ".json", "w", encoding="utf-8") as fh:
                json.dump(info, fh)
        with open(path + ".json", encoding="utf-8") as fh:
            info = json.load(fh)
        self.dated[url] = info["date"]
        if info["error"]:
            return None, info["error"]
        with open(path, "rb") as fh:
            return fh.read(), info["type"]

    def address(self, url):
        """Where the plain text of an address is: a scan and a book have a text file beside the page."""
        m = re.match(r"https://archive\.org/details/([^/?#]+)", url)
        if m:
            data, _ = self.get(f"https://archive.org/metadata/{m.group(1)}/files")
            files = json.loads(data)["result"] if data else []
            name = next((f["name"] for f in files if f["name"].endswith("_djvu.txt")), None)
            return f"https://archive.org/download/{m.group(1)}/{urllib.request.quote(name)}" if name else url
        m = re.match(r"https://www\.gutenberg\.org/ebooks/(\d+)$", url)
        return f"https://www.gutenberg.org/cache/epub/{m.group(1)}/pg{m.group(1)}.txt" if m else url

    def source(self, url):
        """A Source, or the word that says why there is none."""
        if url not in self.memory:
            target = self.address(url)
            data, kind = self.get(target)
            if data is None and "archive.org" not in target:
                target = ARCHIVE + "2025id_/" + target
                data, kind = self.get(target)
            text = "" if data is None else plain_text(data, kind)
            self.memory[url] = "not fetched" if data is None else Source(text) if len(text) > 500 else "unreadable"
            if isinstance(self.memory[url], Source):
                self.memory[url].date, self.memory[url].read_at = self.dated[target], target
        return self.memory[url]


def examine(quote, near, urls, get):
    """(result, F-id, look_up tuple or None): the nearest cited source first, then the others of the page."""
    order = [f for f in near if f in urls] + [f for f in urls if f not in near]
    states = {}
    for fid in order:
        for url in urls[fid]:
            source = get(url)
            if isinstance(source, str):
                states.setdefault(fid, source)
                continue
            hit = look_up(quote, source)
            if hit:
                return hit[0], fid, hit
    fid = order[0] if order else "-"
    return states.get(fid, "not found"), fid, None


def fetch(root, topics, get, write=False, today=None, covered=None):
    """(report lines, problems): every quotation of the topics looked up in its source."""
    today = today or datetime.date.today().isoformat()
    ledger, _ = read_ledger(root)
    report, problems = [], []
    left_out = {u for t in covered or () if t not in topics for urls in topic_urls(root, t).values() for u in urls}
    seen, addresses = Copies(root, get, today, left_out), {}
    for topic in topics:
        urls = topic_urls(root, topic)
        addresses.update((u, 1) for more in urls.values() for u in more)
        for rel in topic_pages(root, topic):
            old = {r["hash"]: r for r in ledger.get(rel, [])}
            new, done, last = [], set(), []
            for line, quote, near in page_quotations(root, rel)[0]:
                key = digest(quote)
                if key in done:
                    continue
                done.add(key)
                row = old.get(key)
                if row and row["result"] in OTHER:
                    new.append(row)
                    _, fid, hit = examine(quote, near, urls, seen.get)
                    if hit:
                        report.append(f"FOUND, LABELLED {row['result']} {rel}:{line}: {fid}: \"{quote}\"; places: {hit.places}; "
                                      f"{LEDGER}:{row['line']} says: {row['reason']}")
                    continue
                # the sources named beside the quotation (first the one of the ledger, when it is one of them or has
                # a reason), then the ledger's own, then that of the quotation before
                known = [row["source"]] if row else []
                order = [f for f in known if f in near or "source" in reasons(row)] + near + known + last
                result, fid, hit = examine(quote, list(dict.fromkeys(order)), urls, seen.get)
                where = f"{rel}:{line}: {fid}: \"{quote}\""
                if hit is None:
                    settled = bool(row) and row["result"] == result
                    since = "" if settled or not row else seen.since(urls.get(row["source"], []))
                    (report if settled else problems).append(f"{result.upper()} {where}{since}")
                    if row and not settled:
                        seen.unsettled(urls.get(row["source"], []))
                    new += [row] if row else []
                    continue
                goes_on, last = hit.goes_on, [fid]
                address = next(u for u in urls[fid] if seen.has(u, quote))
                word = "whole" if result == "whole" else "CUT" if goes_on == "-" or goes_on.startswith("later") else "CONDITION CUT"
                if result != "whole":
                    report.append(f"{word} {where}\n    {result}; before it: {hit.before}; goes on: {goes_on}; places: {hit.places}\n"
                                  f"    BEFORE: {hit.left[-700:]}\n    AFTER: {hit.right[:900]}")
                found = (fid, result, hit.before, goes_on)
                if row and (row["source"], row["result"], row["before"], row["goes_on"]) != found:
                    problems.append(f"LEDGER DIFFERS {where}: {result}, before it: {hit.before}, goes on: {goes_on}; "
                                    f"{LEDGER}:{row['line']} says {row['source']} {row['result']}, {row['before']}, {row['goes_on']}{seen.since(urls.get(row['source'], []))}")
                    seen.unsettled([address, *urls.get(row["source"], [])])
                else:
                    seen.good[address] += 1
                if not row and word == "CONDITION CUT":
                    problems.append(f"CONDITION CUT {where}: the source goes on with \"{goes_on}\"")
                if not row and hit.before != "-":
                    problems.append(f"AFTER A DENIAL {where}: the source has \"{hit.before}\" before it")
                if fid not in near and "source" not in (reasons(row) if row else {}):
                    problems.append(other_source(rel, line, quote, near, fid))
                new.append(row or dict(page=rel, source=fid, hash=key, result=result, before=hit.before, goes_on=goes_on,
                                       date=today, reason=""))
            ledger[rel] = new
    report += seen.lines(addresses)
    if seen.broken:
        problems += seen.broken + ([f"NOTHING RECORDED in {COPIES}: a line of it cannot be read, and writing would lose it"] if write else [])
    if write:
        save(root, ledger)
        if not seen.broken:
            seen.save()
    return report, problems


class Copies:
    """The sources as they are read now beside the copies recorded before. elsewhere: addresses used by covered topics left out of this run."""

    def __init__(self, root, get, today, elsewhere=()):
        self.root, self.fetch, self.today, self.elsewhere = root, get, today, set(elsewhere)
        old, self.broken = read_copies(root, today)
        self.old = old or {}
        self.now, self.good, self.bad = {}, collections.Counter(), set()

    def get(self, url):
        source = self.fetch(url)
        if isinstance(source, Source):
            self.now[url] = source
        return source

    def has(self, url, quote):
        return url in self.now and bool(look_up(quote, self.now[url]))

    def read_at(self, url):
        at = getattr(self.now[url], "read_at", url)
        return "-" if at == url else at

    def state(self, url):
        """"same", "changed", "new" (no line), "unread", or not comparable: "elsewhere" (an archived page now, the live one in the line),
        "moved" (another address, and not an archived page in the place of a live one), "reader"."""
        if url not in self.now and not isinstance(self.get(url), Source):
            return "unread"
        row = self.old.get(url)
        if not row:
            return "new"
        at = self.read_at(url)
        if row["reader"] == READER and row["copy"] == copy_of(self.now[url]):
            return "same"
        if row["read_at"] != at:
            return "elsewhere" if at.startswith(ARCHIVE) else "moved"
        return "changed" if row["reader"] == READER else "reader"

    def since(self, urls):
        """Whose the change is, when a result is not the recorded one. urls: every address of the source the ledger names.
        It is ours only when all of them were read and are the copies recorded."""
        states = {u: self.state(u) for u in urls}
        changed = [self.old[u]["date"] for u in urls if states[u] == "changed"]
        if changed:
            return f"; the source changed since {min(changed)}"
        if urls and set(states.values()) == {"same"}:
            return f"; the source is the same copy as on {max(self.old[u]['date'] for u in urls)}: the change is ours"
        why = {"unread": "not read today", "new": "with no copy recorded", "reader": "recorded by another reader", "elsewhere": "read at another address", "moved": "read at another address"}
        return "; whose change it is cannot be told: " + (", ".join(sorted({why[x] for x in states.values() if x != "same"})) or "no address")

    def unsettled(self, urls):
        self.bad.update(urls)

    def lines(self, urls):
        """The addresses of the topics read, those that have a line or a quotation."""
        out = []
        for url in urls:
            if not self.good[url] and url not in self.old:
                continue
            state, row = self.state(url), self.old.get(url)
            count = self.good[url]
            tail = f"not all as recorded, {count} are" if url in self.bad else f"all {count} as recorded"
            if state == "unread":
                out.append(f"NOT READ TODAY {url}: the copy of {row['date']} stays")
            elif state == "new":
                out.append(f"NO COPY RECORDED {url}: {len(self.now[url].spans)} words")
            elif state == "changed":
                out.append(f"SOURCE CHANGED {url}: since {row['date']}, {row['words']} words then, {len(self.now[url].spans)} now; quotations in it: {tail}")
            elif state == "elsewhere":
                out.append(f"READ AT ANOTHER ADDRESS {url}: {self.read_at(url)}, not {row['read_at']}; the copy of {row['date']} stays; quotations in it: {tail}")
            elif state == "moved":
                out.append(f"READ AT ANOTHER ADDRESS {url}: {self.read_at(url)}, not {row['read_at']}; quotations in it: {tail}")
            elif state == "reader":
                out.append(f"READ BY ANOTHER VERSION {url}: {row['reader']} then, {READER} now; quotations in it: {tail}")
            if state in ("new", "changed", "moved", "reader") and url in self.elsewhere:
                out.append(f"NOT RECORDED {url}: a topic that was not read uses it too")
        return out

    def save(self):
        """A copy is recorded when every quotation the ledger has in it was looked up and is as recorded; else its line stays."""
        rows = dict(self.old)
        for url, source in self.now.items():
            if self.good[url] and url not in self.bad and url not in self.elsewhere and self.state(url) in ("new", "changed", "moved", "reader"):
                rows[url] = dict(address=url, copy=copy_of(source), words=str(len(source.spans)), reader=READER,
                                 date=getattr(source, "date", self.today), read_at=self.read_at(url))
        with open(os.path.join(self.root, COPIES), "w", encoding="utf-8", newline="\n") as fh:
            fh.write("\t".join(COPY_HEADER) + "\n")
            for _, row in sorted(rows.items()):
                fh.write("\t".join(row[c] for c in COPY_HEADER) + "\n")


def save(root, ledger):
    with open(os.path.join(root, LEDGER), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\t".join(HEADER) + "\n")
        for rows in ledger.values():
            for row in rows:
                fh.write("\t".join(row[c] for c in HEADER) + "\n")


def main(argv=None):
    parser = argparse.ArgumentParser(description="quotations of the pages against their sources")
    parser.add_argument("root", nargs="?", help="the repository; by default the one tools/topics.py finds")
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--cache", help="folder for the downloads, outside the repository")
    parser.add_argument("--only", help="topics, separated by commas")
    parser.add_argument("--write", action="store_true", help="add a ledger line for what was found")
    args = parser.parse_args(argv)
    if args.fetch and not args.cache:
        parser.error("--fetch needs --cache DIR")
    root = args.root or config.find_root()
    try:
        topics = args.only.split(",") if args.fetch and args.only else covered_topics(root)
    except config.ConfigError as e:
        print(f"quotes: {e}")
        return 1
    if not topics:
        ledger = os.path.join(root, LEDGER)
        if os.path.exists(ledger):
            with open(ledger, encoding="utf-8") as f:
                kept = sum(1 for line in f if line.strip()) - 1
            if kept > 0:
                print(f"quotes: {LEDGER} has {kept} record(s) and no topic of topics.tsv is under this check")
                return 1
        print("quotes: no topic of topics.tsv is under this check, nothing to do")
        return 0
    if not args.fetch:
        problems, report = check(root, topics)
        print("\n".join(problems + report))
        print(f"quotes: {len(problems)} problem(s)")
        return 1 if problems else 0
    report, problems = fetch(root, topics, Fetcher(args.cache).source, args.write, covered=covered_topics(root))
    print("\n".join(report + ["", "TO SETTLE:"] + problems))
    print(f"quotes: {len(problems)} to settle")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
