#!/usr/bin/env python3
"""steps.py - whose step it is, when a conclusion does not follow.

INVALID says that some premises can hold while a conclusion does not. It does not say who passes from those premises
to that conclusion. tools/steps.tsv says it, one line per INVALID theorem, written by hand after reading the passage
(rule 3.4 of docs/METHOD.md, docs/adr/0009-whose-step.md). This tool checks the form of the lines, never the reading.
Standard library only, no network.

    python3 tools/steps.py [ROOT]            the check (run by verify.sh); exit 1 on a problem

Columns of tools/steps.tsv; a cell with nothing to say is `-`:
    id, theorem        a row of the register of this repository, and an INVALID theorem of its snippet
    whose              text: a passage read takes the step and states no other premise for it
                       pointed: a passage read says that these premises do not give this conclusion
                       ours: no text read states the step in this form
    source, passage    a source id, or an address that the topic page gives; and the place in that text. `-` for ours
    step_en, step_it   the step in plain words, one sentence
    note_en, note_it   to whom the passage gives the step, on which reading; required for text
    repair             Theorem:premise+premise, several separated by `;`: a VALID theorem of the same row in which the
                       conclusion follows once those premises are added

Problems, one line each with file:line: BAD LINE, BAD VALUE, UNKNOWN ID, DUPLICATE, NO SOURCE, SOURCE NOT ON RECORD,
A SOURCE FOR OURS, NOT READ, NO NOTE, ONE LANGUAGE, BAD SENTENCE. With no tools/steps.tsv there is nothing to do.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import claims  # noqa: E402
import sources  # noqa: E402
import topics as config  # noqa: E402

STEPS = "tools/steps.tsv"
HEADER = ["id", "theorem", "whose", "source", "passage", "step_en", "step_it", "note_en", "note_it", "repair"]
TEXT, POINTED, OURS = VALUES = ("text", "pointed", "ours")
LONGEST = 240
# words that turn a sentence on a step into a judgement on a person
JUDGING = re.compile(r"\b(?:wrong(?:ly)?|mistake[ns]?|errors?|fallac(?:y|ies|ious)|flaw(?:s|ed)?|refute[ds]?|"
                     r"sbagli\w*|error[ei]|erroneamente|errat[oaie]|fallaci[ae]?|fallace|difett[oi]|confuta(?:t[oaie])?)\b", re.I)


def read_steps(root):
    """([record, with its line], problems)"""
    lines = claims.read(STEPS).splitlines()
    if not lines or lines[0].split("\t") != HEADER:
        return [], [f"{STEPS}:1: BAD LINE: the header is not " + " ".join(HEADER)]
    records, problems = [], []
    for n, line in enumerate(lines[1:], 2):
        cells = line.split("\t")
        if len(cells) != len(HEADER) or not all(c.strip() for c in cells):
            problems.append(f"{STEPS}:{n}: BAD LINE: {len(HEADER)} non-empty cells expected")
        else:
            records.append(dict(zip(HEADER, cells), line=n))
    return records, problems


def unread(root):
    """the sources whose record in tools/sources.tsv says that they were not read"""
    if not os.path.exists(os.path.join(root, sources.SOURCES)):
        return set()
    return {r["id"] for _, r in sources.table(root, sources.SOURCES) if r and r["read"] == "no"}


def sentence_problems(r):
    for name in ("step", "note"):
        en, it = r[name + "_en"], r[name + "_it"]
        if (en == "-") != (it == "-") or en == it != "-" or name == "step" and en == "-":
            yield f"ONE LANGUAGE: {name}_en and {name}_it are one sentence in two languages"
            continue
        for cell, text in ((name + "_en", en), (name + "_it", it)):
            said = text != "-" and [why for why, bad in (
                ("not ASCII", cell.endswith("_en") and not text.isascii()),
                ("no full stop at its end", not text.endswith(".")),
                ("a double quotation mark", re.search('["\u201c\u201d\u201e\u00ab\u00bb]', text)),
                (f"longer than {LONGEST} characters", len(text) > LONGEST),
                ("a word that judges", JUDGING.search(text))) if bad]
            if said:
                yield f"BAD SENTENCE: {cell}: " + ", ".join(said)


def form_problems(r, register, not_read, page):
    """what a line gets wrong by itself: the value, the source, the sentences"""
    source, passage = r["source"], r["passage"]
    if r["whose"] not in VALUES:
        yield f"BAD VALUE {r['whose']}: one of " + ", ".join(VALUES)
    elif r["whose"] == OURS:
        if (source, passage) != ("-", "-"):
            yield "A SOURCE FOR OURS: no text states a form of ours, what was read goes in the note"
    elif "-" in (source, passage):
        yield f"NO SOURCE of {r['theorem']}: `{r['whose']}` needs the text and the passage"
    elif source not in register and source not in register.elsewhere and \
            source not in {u.rstrip(".,;") for u in sources.URL.findall(page)}:
        yield f"SOURCE NOT ON RECORD: {source} is no source id of a register and no address of the topic page"
    if r["whose"] == TEXT:
        if source in not_read:
            yield f"NOT READ: {source}, says {sources.SOURCES}"
        if (r["note_en"], r["note_it"]) == ("-", "-"):
            yield "NO NOTE: `text` needs the reading on which the passage takes the step"
    yield from sentence_problems(r)


def check(root):
    """(records, problems)"""
    records, problems = read_steps(root)
    arguments, register, not_read = claims.arguments(), sources.Register(root), unread(root)
    pages = {topic: claims.read(pair[0]) for topic, pair in claims.TABLE_PAGES.items()}
    seen = {}
    for r in records:
        at = f"{STEPS}:{r['line']}: "
        if r["id"] not in arguments:
            problems.append(at + f"UNKNOWN ID {r['id']}: not a row of the register of this repository")
            continue
        key = (r["id"], r["theorem"])
        if key in seen:
            problems.append(at + f"DUPLICATE {' '.join(key)}, already on line {seen[key]}")
            continue
        seen[key] = r["line"]
        problems += [at + p for p in form_problems(r, register, not_read, pages[arguments[r["id"]][0]])]
    return records, problems


def main(argv):
    root = os.path.abspath(argv[0]) if argv else config.find_root()
    try:
        claims.configure(root)
        if not os.path.exists(os.path.join(root, STEPS)):
            print(f"steps: no {STEPS}, nothing to do")
            return 0
        records, problems = check(root)
    except config.ConfigError as e:
        print(f"steps: {e}")
        return 1
    print("\n".join(problems + [f"steps: {len(records)} step(s), {len(problems)} problem(s)"]))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
