#!/usr/bin/env python3
"""steps.py - whose step it is, when a conclusion does not follow.

INVALID says that some premises can hold while a conclusion does not. It does not say who passes from those premises
to that conclusion. tools/steps.tsv says it, one line per INVALID theorem, written by hand after reading the passage
(rule 3.4 of docs/METHOD.md, docs/adr/0009-whose-step.md). This tool checks the form of the lines, never the reading.
Standard library only, no network.

    python3 tools/steps.py [ROOT]            the check (run by verify.sh); exit 1 on a problem
    python3 tools/steps.py report [ROOT]     per topic, how many INVALID theorems have a line, and those that have none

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
A SOURCE FOR OURS, NOT READ, NO NOTE, ONE LANGUAGE, BAD SENTENCE; and against the snippets:
    NO SUCH THEOREM                  the snippet of the row does not declare it
    NOT AN INVALID THEOREM           neither its comment nor its line "-- NAME (INVALID)" says INVALID or countermodel
    LEADING ROW WITHOUT A RECORD     the header `Verdict:` of a row starts with INVALID and the row has no line
    ROW HALF RECORDED                a row has a line, and another theorem whose comment says INVALID has none
A theorem is known as INVALID by a word in its comment: one whose comment has neither word is not asked for a line.
With no tools/steps.tsv there is nothing to do.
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


def said_of(text):
    """{full name of a theorem: what its comment and its line "-- NAME (VERDICT)" say} of a snippet"""
    out, seen = {}, {}
    for kind, full in claims.declarations(text):
        if kind not in ("theorem", "lemma"):
            continue
        name = full.split(".")[-1]
        found = [m.group(1) or "" for m in re.finditer(
            r"^(?:(/--(?:(?!-/).)*-/)\s*)?(?:@\[[^\]]*\]\s*)?(?:(?:private|protected)\s+)*(?:theorem|lemma)\s+(?:[\w']+\.)*%s(?![\w'.])"
            % re.escape(name), text, re.S | re.M)]
        n = seen[name] = seen.get(name, -1) + 1  # the same short name in two namespaces: in their order
        listed = re.findall(r"^-- %s \(([^)]*)\)" % re.escape(name), text, re.M)
        out[full] = " ".join([found[n] if n < len(found) else "", *listed])
    return out


def rows():
    """{id: (topic, whether its verdict starts with INVALID, {theorem: what is said of it})} of this repository"""
    out = {}
    for aid, (topic, _) in claims.arguments().items():
        text = claims.read(claims.snippet_path(topic, aid))
        verdict = re.search(r"^\s*Verdict:\s*(.*)$", text, re.M)
        out[aid] = (topic, bool(verdict and re.match(r"INVALID\b", verdict.group(1))), said_of(text))
    return out


def invalid(said):
    return [name for name, words in said.items() if re.search(r"\bINVALID\b", words)]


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
    if problems:  # a line that cannot be read would be reported again as a row with no line
        return records, problems
    known, register, not_read = rows(), sources.Register(root), unread(root)
    pages = {topic: claims.read(pair[0]) for topic, pair in claims.TABLE_PAGES.items()}
    seen = {}
    for r in records:
        at = f"{STEPS}:{r['line']}: "
        if r["id"] not in known:
            problems.append(at + f"UNKNOWN ID {r['id']}: not a row of the register of this repository")
            continue
        topic, _, said = known[r["id"]]
        full = [name for name in said if r["theorem"] in (name, name.split(".")[-1])]
        if len(full) != 1:
            problems.append(at + f"NO SUCH THEOREM {r['theorem']} in {claims.snippet_path(topic, r['id'])}")
            continue
        r["full"] = full[0]
        key = (r["id"], r["full"])
        if key in seen:
            problems.append(at + f"DUPLICATE {' '.join(key)}, already on line {seen[key]}")
            continue
        seen[key] = r["line"]
        if not re.search(r"\bINVALID\b|\bcountermodel\b", said[r["full"]], re.I):
            problems.append(at + f"NOT AN INVALID THEOREM {r['theorem']}: its comment says neither INVALID nor countermodel")
        problems += [at + p for p in form_problems(r, register, not_read, pages[topic])]
    done = {r["full"] for r in records if "full" in r}
    for aid, (topic, leading, said) in known.items():
        at = claims.snippet_path(topic, aid) + ": "
        if any(name in done for name in said):
            problems += [at + f"ROW HALF RECORDED: {aid} has a line in {STEPS}, and {name.split('.')[-1]} has none"
                         for name in invalid(said) if name not in done]
        elif leading:
            problems.append(at + f"LEADING ROW WITHOUT A RECORD: {aid} opens with INVALID and has no line in {STEPS}")
    return records, problems


def count(known, records):
    """[(topic, INVALID theorems with a line, all of them, [(ids, theorem) with none])], a theorem of two rows once"""
    done, out = {r["full"] for r in records if "full" in r}, []
    for topic in claims.TOPICS:
        where = {}
        for aid, (t, _, said) in known.items():
            for name in invalid(said) if t == topic else []:
                where.setdefault(name, []).append(aid)
        rest = [(ids, name) for name, ids in where.items() if name not in done]
        out.append((topic, len(where) - len(rest), len(where), rest))
    return out


def report(root):
    counted = count(rows(), check(root)[0] if os.path.exists(os.path.join(root, STEPS)) else [])
    for topic, done, total, rest in counted:
        if total:
            print(f"{topic}: {done} of {total} theorems whose comment says INVALID have a line")
        for ids, name in rest:
            print(f"  {', '.join(ids)} {name.split('.')[-1]}")
    print(f"all: {sum(c[1] for c in counted)} of {sum(c[2] for c in counted)}")


def main(argv):
    args = [a for a in argv if a != "report"]
    root = os.path.abspath(args[0]) if args else config.find_root()
    try:
        claims.configure(root)
        if "report" in argv:
            report(root)
            return 0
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
