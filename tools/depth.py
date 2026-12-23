#!/usr/bin/env python3
"""depth.py - depth and review status of every argument row, and the status line of each topic page.

Two measures are kept per argument in ids.tsv (columns `depth`, `review`, `status_note`):

  depth   how far the analysis of the row goes, on a fixed scale; a row has depth n when it meets
          the criteria 1 to n (the scale is cumulative):
            1  the thesis is formalized: a snippet with the verdict (verify.sh compiles it)
            2  every premise has a source or is a declared definition or moral premise
            3  objections and replies are formalized, as rows or as theorems
            4  the verdict is calibrated against a published formal result
  review  who checked the row: `lean` (machine-checked only), `human` (fidelity to the sources
          reviewed by a person), `peer` (peer-reviewed). No row has been reviewed by a person yet.

The values are DERIVED from what the repository states, never guessed. When a criterion cannot be
established from the files, it counts as not met and `status_note` says why. The rules:

  2  A bullet of a section of the topic page about premises and their sources ("Premises in
     words and their sources") names the row; or the snippet tags its premises by kind (`[definition]`, `[moral premise]`, `[legal premise]`,
     `[fact]`, `[fact, stipulated]`, `[fact, by computation]`, `[EMPIRICAL ...]`, `[<author>'s
     premise]`), and every `[fact]` or `[EMPIRICAL ...]` tag carries a source on its own line (a URL,
     a DOI, a year, a source id F0001.. that ids.tsv registers). A snippet with no tag does not
     meet it, even when the row has a source column: that column cites the text, not each premise.
     Tags are counted per line. The tag lines of a theorem are those above it or beside its
     binders; once one of its hypotheses is tagged (or a comment names it), a hypothesis of that
     theorem without a tag line of its own does not meet it. Hypotheses declared by `variable`
     are not checked.
     Where tools/premises.tsv has a record of the premises of the row, it is read too, whichever way the row met
     the criterion: a premise recorded as "fact without a source" fails it, unless its tag declares a condition of
     the case (`[fact, stipulated]`, `[condition of the case]`). Two more groups are counted by `derive` and change
     nothing: premises reconstructed by us, and premises whose source is not stated, under another tag than
     definition or moral premise.
  3  The row (in the English table of its topic) names an objection, reply, answer or response
     together with something Lean checks (a backticked name, a code such as BC1, another row id);
     or another row of the same table names this row in such a sentence; or (`pairs` is `yes` in
     topics.tsv) the row pairs a thesis with its published answer (`E7 / C7`), both formalized; or
     the snippet declares a theorem whose doc comment says, in its first sentence, that it is an
     objection, reply, answer or response (the theorem is named in the note).
  4  Where topics.tsv says `agree` (field `calibration`): the `agree` column starts with "yes",
     does not say "outcome only", and the published verdict is formal (the cell says
     "machine-checked", or does not say "informal" or "NEW formal work"), and the prose of the page
     above the table does not call the comparison of that row
     informal: the clause that names the row most narrowly (fewest ids, a range A0043-A0046 counts
     each id) must not say "informal" or that no machine-checked formalization was found; a clause
     naming no id continues the clause before it in the same paragraph. Where it says `section`: a
     bullet of a "## Calibration" section of the topic page names the row, says it agrees, and
     does not call the source informal.
  review  `lean` unless tools/reviews.tsv has an evidence row for the id (columns id, review,
     evidence: who reviewed what, where); a `human` or `peer` value in ids.tsv with no evidence
     row is a difference, not a value kept.

Commands (standard library only):

    python3 tools/depth.py derive           compare the derived values with ids.tsv; exit 1 on a difference
    python3 tools/depth.py derive --write   write the derived values into ids.tsv
    python3 tools/depth.py lines            check the status line of every topic page (EN and IT)
    python3 tools/depth.py lines --write    write the status lines
    python3 tools/depth.py line <topic> [en|it]   print the status line of a topic

The status line sits right under the title of <topic>/README.md and <topic>/README.it.md and is
generated from ids.tsv, so it cannot drift from the registry. The topics, their table pages and the two
per-topic rules above come from topics.tsv (tools/topics.py) of the repository the tool is run from.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import claims  # noqa: E402  (text-only helpers: declarations, theorem hypotheses)
import sources  # noqa: E402  (the words of a status in tools/premises.tsv)
import topics as config  # noqa: E402  (topics.tsv)

ROOT = os.environ.get("TOLLENS_IDS_ROOT") or config.find_root()
try:
    CONFIG = {r["topic"]: r for r in config.load(ROOT)}  # the rows of topics.tsv, in their order
except config.ConfigError as e:
    sys.exit(f"depth.py: {e}")
DEPTHS = ("1", "2", "3", "4")
REVIEWS = ("lean", "human", "peer")
ROW_RE = re.compile(r"^\|\s*(A\d{4})\b")
TAG_RE = re.compile(r"\[(definition|moral premise|legal premise|fact(?:, [a-z ]+)?|EMPIRICAL[^\]]*|condition of the case|[A-Z][a-z]+'s premise)\]")
SOURCE_RE = re.compile(r"https?://|doi:|\b(1[5-9]\d\d|20\d\d)\b")
SOURCE_ID_RE = re.compile(r"\bF\d{4}\b")
OBJ_RE = re.compile(r"\b(objections?|repl(?:y|ies|ied)|answer(?:s|ed)?|respons(?:e|es)|rebuttals?)\b", re.I)
FORMAL_RE = re.compile(r"`[A-Za-z_][A-Za-z0-9_.']*`|\b[A-Z]{1,4}\d+[a-z]?\b|\bA\d{4}\b")
PAIR_RE = re.compile(r"\bE\d+\s*/\s*C\d+\b")
DOC_THM_RE = re.compile(r"/--((?:(?!-/).)*)-/\s*(?:@\[[^\]]*\]\s*)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)", re.S)
ID_RANGE_RE = re.compile(r"\bA(\d{4})(?:\s*-\s*A(\d{4}))?\b")
# the first line of a declaration (theorem, def, structure, ...), which closes the tag block above it
DECL_LINE_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                          r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|example)\b")
INFORMAL_RE = re.compile(r"\binformal\b|\bno machine-checked formali[sz]ation\b[^.;]*\bfound\b", re.I)
REVIEW_FILE = "tools/reviews.tsv"
STATUS_PREFIX = {"en": "Status of the analysis:", "it": "Stato dell'analisi:"}
DEPTH_IT = "profondit" + chr(0xE0)  # Italian "depth"; the source file stays ASCII


def read(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
        return f.read()


def registry():
    lines = read("ids.tsv").split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    return lines[0].split("\t"), [l.split("\t") for l in lines[1:]]


def arguments():
    """id -> topic for every argument of ids.tsv."""
    _, rows = registry()
    return {r[0]: r[3].split("/snippets/")[0] for r in rows if len(r) > 3 and r[1] == "argument"}


def cells(line):
    return [c.strip() for c in line.strip().strip("|").split("|")]


def table(topic):
    """(header cells, {id: row line}) of the English table of a topic."""
    header, rows = None, {}
    for line in read(CONFIG[topic]["page_en"]).splitlines():
        m = ROW_RE.match(line)
        if m:
            rows[m.group(1)] = line
        elif line.startswith("|") and header is None and not set(line) <= set("|-: "):
            header = [c.lower() for c in cells(line)]
    return header or [], rows


def section_bullets(topic, heading_test):
    """Bullets (continuation lines joined) of the '## '/'### ' sections of the English topic page
    whose heading satisfies heading_test(lowercase heading)."""
    out, inside, cur = [], False, None
    for line in read(f"{topic}/README.md").splitlines():
        if line.startswith("## ") or line.startswith("### "):
            if cur:
                out.append(cur)
            cur = None
            inside = heading_test(line.lstrip("#").strip().lower())
            continue
        if not inside:
            continue
        if line.startswith("- "):
            if cur:
                out.append(cur)
            cur = line
        elif cur is not None and line.startswith(" "):
            cur += " " + line.strip()
        elif cur is not None:
            out.append(cur)
            cur = None
    if cur:
        out.append(cur)
    return out


def named_in(aid, bullets):
    return next((b for b in bullets if re.search(r"\b" + aid + r"\b", b)), None)


def snippet(aid, topic):
    return read(f"{topic}/snippets/{aid}.lean")


def first_sentence(doc):
    """The first sentence of a doc comment (what the declaration is), abbreviations kept."""
    text = " ".join(doc.split())
    m = re.search(r"(?<!\be\.g)(?<!\bi\.e)(?<!\bcf)(?<!\bp)(?<!\bpp)(?<!\bSec)\.\s+(?=[A-Z(])", text)
    return text[:m.start() + 1] if m else text


def ids_in(text):
    """Argument ids a clause names; a range A0043-A0046 names each id in it."""
    out = set()
    for a, b in ID_RANGE_RE.findall(text):
        lo = int(a)
        hi = int(b) if b and int(b) >= lo else lo
        out |= {f"A{i:04d}" for i in range(lo, hi + 1)}
    return out


def top_level_split(text, seps):
    """Split text at the characters of seps that are outside parentheses and quotes."""
    out, depth, cur = [], 0, ""
    for i, ch in enumerate(text):
        depth += 1 if ch == "(" else -1 if ch == ")" and depth > 0 else 0
        if depth == 0 and ch in seps and (ch != "." or text[i + 1:i + 3].strip()[:1].isupper()
                                            or i + 1 == len(text)):
            out.append(cur + ch)
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur)
    return [c.strip() for c in out if c.strip()]


def prose_clauses(topic):
    """(ids, clause) for every clause of the paragraphs above the first table of the English page;
    a clause naming no id carries the ids of the clause before it in the same paragraph."""
    text = read(CONFIG[topic]["page_en"]).split("\n|", 1)[0]
    out = []
    for para in re.split(r"\n\s*\n", text):
        para = " ".join(para.split())
        last = set()
        for clause in top_level_split(para, ".;"):
            ids = ids_in(clause) or last
            last = ids
            if ids:
                out.append((ids, clause))
    return out


def informal_on_page(aid, topic):
    """The clause of the page prose that names aid most narrowly, when it calls the comparison
    informal; None otherwise."""
    named = [(len(ids), c) for ids, c in prose_clauses(topic) if aid in ids]
    if not named:
        return None
    least = min(n for n, _ in named)
    return next((c for n, c in named if n == least and INFORMAL_RE.search(c)), None)


_RECORDS = {}


def records(aid):
    """The records of tools/premises.tsv for the premises of a row, none where its topic is not covered."""
    if ROOT not in _RECORDS:
        held = _RECORDS[ROOT] = {}
        for _, r in sources.table(ROOT, sources.PREMISES) if os.path.exists(os.path.join(ROOT, sources.PREMISES)) else []:
            if r:
                held.setdefault(r["id"], []).append(r)
    return _RECORDS[ROOT].get(aid, [])


def of_the_case(record):
    return record["tag"] == sources.CASE or "stipulated" in record["tag"]


def other_groups():
    """[(words, ids)]: what criterion 2 does not ask and `derive` counts"""
    out = []
    for status, words in ((sources.RECONSTRUCTED, "reconstructed by us"), (sources.NOT_STATED, "whose source is not stated")):
        found = [aid for aid in sorted(arguments()) if any(
            r["status"] == status and not re.match(r"definition\b|moral premise\b", r["tag"]) and not r["premise"].startswith("(unnamed")
            for r in records(aid))]
        out.append((words, found))
    return out


def premises(aid, topic):
    """(met, note) for criterion 2."""
    bare = list(dict.fromkeys(r["premise"] for r in records(aid) if r["status"] == sources.BARE_FACT and not of_the_case(r)))
    if bare:
        return False, f"{len(bare)} premise(s) recorded as a fact without a source ({', '.join(bare[:4])}{', ...' if len(bare) > 4 else ''})"
    page = named_in(aid, section_bullets(topic, lambda h: "premises" in h and "source" in h))
    if page:
        return True, "premises sourced on the topic page (premises and their sources)"
    text = snippet(aid, topic)
    tags, unsourced, known = 0, [], source_ids()
    for ln, line in enumerate(text.splitlines(), 1):
        for m in TAG_RE.finditer(line):
            tags += 1
            t = m.group(1)
            if (t == "fact" or t.startswith("EMPIRICAL")) and not sourced(line, known):
                name = re.match(r"^\s*-*\s*([A-Za-z0-9_']+)\s*\[", line)
                unsourced.append(name.group(1) if name else f"line {ln}")
    if tags == 0:
        return False, "premises not tagged by kind in the snippet"
    # a tag is bound to its premise: every hypothesis of a theorem the tag lines document (one of
    # its hypotheses is tagged by name, or a comment names the theorem) needs its own tag line, so
    # deleting the comment of an unsourced [fact] leaves an untagged premise, never a better result.
    # The tag lines of a theorem are those above it, after the declaration before it, and those
    # beside its binders; the binders of the theorem before it close that window, so a binder of
    # the same name tagged for another theorem (`claim`) does not count. Every theorem is found by
    # its position, so two theorems of one short name (in two namespaces) and a theorem behind an
    # attribute or a modifier (`protected theorem`) are each checked on their own binders.
    lines = text.splitlines()
    code = claims.strip_comments(text)  # the same lines, comments removed
    starts = [i for i, l in enumerate(code.splitlines()) if DECL_LINE_RE.match(l)]
    any_tags = set(re.findall(r"^\s*--\s*([A-Za-z0-9_']+)\s*\[", text, re.M))
    comments = "\n".join(l for l in lines if l.lstrip().startswith("--"))
    untagged, floor = [], -1
    for m in re.finditer(claims.THEOREM_PREFIX + r"([^\s(:{\[]+)", code, re.M):
        short = m.group(1).split(".")[-1]
        hyps, end = claims.hypotheses_from(code, m.end())
        at, last = code.count("\n", 0, m.start()), code.count("\n", 0, end)
        prev = max([i for i in starts if i < at] + [floor])
        floor = last
        own = set(re.findall(r"^\s*--\s*([A-Za-z0-9_']+)\s*\[", "\n".join(lines[prev + 1:last + 1]), re.M))
        if any(h in any_tags for h in hyps) or re.search(r"\b" + re.escape(short) + r"\b", comments):
            untagged += [h for h in hyps if h not in own and h not in untagged]
    if unsourced:
        shown = ", ".join(unsourced[:4]) + (", ..." if len(unsourced) > 4 else "")
        return False, f"{len(unsourced)} [fact] premise(s) without a source on their line ({shown})"
    if untagged:
        shown = ", ".join(untagged[:4]) + (", ..." if len(untagged) > 4 else "")
        return False, f"{len(untagged)} premise(s) without a tag line ({shown})"
    return True, f"{tags} premise tags, every fact sourced"


_SOURCE_IDS = {}


def source_ids():
    """The source ids (F0001, ...) that ids.tsv registers."""
    if ROOT not in _SOURCE_IDS:
        _SOURCE_IDS[ROOT] = {r[0] for r in registry()[1] if len(r) > 1 and r[1] == "source"}
    return _SOURCE_IDS[ROOT]


def sourced(line, known):
    """A tag line carries a source: a URL, a DOI, a year, or a source id that ids.tsv registers
    (an F-id the registry does not hold, such as a typo, is not a source)."""
    if SOURCE_RE.search(line):
        return True
    return any(f in known for f in SOURCE_ID_RE.findall(line))


def objections(aid, topic, rows):
    """(met, note) for criterion 3."""
    line = rows.get(aid, "")
    body = "|".join(cells(line)[1:])
    if CONFIG[topic]["pairs"] == "yes" and PAIR_RE.search(body):
        return True, "thesis and published answer paired (" + PAIR_RE.search(body).group(0) + ")"
    if OBJ_RE.search(body) and FORMAL_RE.search(body):
        return True, "row names " + OBJ_RE.search(body).group(0).lower() + " with a formal reference"
    for other, oline in sorted(rows.items()):
        if other == aid:
            continue
        obody = "|".join(cells(oline)[1:])
        if re.search(r"\b" + aid + r"\b", obody) and OBJ_RE.search(obody):
            return True, f"{other} names it with " + OBJ_RE.search(obody).group(0).lower()
    for doc, name in DOC_THM_RE.findall(snippet(aid, topic)):
        m = OBJ_RE.search(first_sentence(doc))
        if m:
            return True, f"snippet theorem `{name}` states the {m.group(0).lower()}"
    return False, "no objection or reply formalized"


def calibration_bullets(topic):
    """Bullets of the '## Calibration' sections of the topic page (English)."""
    return section_bullets(topic, lambda h: h.startswith("calibration"))


def calibrated(aid, topic, header, rows):
    """(met, note) for criterion 4."""
    if CONFIG[topic]["calibration"] == "agree":
        c = cells(rows.get(aid, ""))
        k = header.index("agree") if "agree" in header else None
        agree = c[k] if k is not None and k < len(c) else ""
        low = agree.lower()
        if not low.startswith("yes"):
            return False, "published verdict: " + (agree.split(":")[0].split("(")[0].strip() or "none") + ", not agreement"
        if "outcome only" in low:
            return False, "agrees with the published verdict on the outcome only"
        if "machine-checked" in low or ("informal" not in low and "new formal work" not in low):
            clause = informal_on_page(aid, topic)
            if clause:
                return False, "the page calls the comparison informal (" + clause[:60].rstrip() + " ...)"
            return True, "agrees with a published formal verdict"
        return False, "agrees with an informal published verdict only"
    for b in calibration_bullets(topic):
        if re.search(r"\b" + aid + r"\b", b) and re.search(r"\bagree", b, re.I) and "informal" not in b.lower():
            return True, "named in an agreeing calibration bullet"
    return False, "no calibration against a published formal result"


def reviews():
    """id -> (review, evidence) from tools/reviews.tsv (header id, review, evidence)."""
    path = os.path.join(ROOT, REVIEW_FILE)
    if not os.path.exists(path):
        return {}
    out = {}
    for line in read(REVIEW_FILE).splitlines()[1:]:
        c = line.split("\t")
        if len(c) >= 3 and c[1] in ("human", "peer") and c[2].strip():
            out[c[0]] = (c[1], c[2].strip())
    return out


def derive():
    """id -> (depth, review, note) for every argument."""
    args = arguments()
    revs = reviews()
    out = {}
    for aid, topic in sorted(args.items()):
        if topic not in CONFIG:
            raise config.ConfigError(f"ids.tsv: {aid} lies in {topic}/, which is no declared topic")
    tables = {t: table(t) for t in CONFIG}
    for aid, topic in sorted(args.items()):
        header, rows = tables[topic]
        crit = [premises(aid, topic), objections(aid, topic, rows), calibrated(aid, topic, header, rows)]
        depth = 1
        for met, _ in crit:
            if not met:
                break
            depth += 1
        parts = []
        for n, (met, why) in enumerate(crit, start=2):
            if n <= depth:
                continue
            parts.append(f"{n} {'met' if met else 'not met'}: {why}")
        note = "; ".join(parts) if parts else "all four criteria met"
        out[aid] = (str(depth), revs.get(aid, ("lean",))[0], note)
    return out


def cmd_derive(write):
    header, rows = registry()
    want = derive()
    base = header[:6]
    new_header = base + ["depth", "review", "status_note"]
    lines, diffs = ["\t".join(new_header)], []
    for r in rows:
        r = r + [""] * (9 - len(r))
        if r[1] == "argument":
            d = want.get(r[0], ("", "", ""))
            # review is derived too: `human`/`peer` only with an evidence row in tools/reviews.tsv
            new = r[:6] + [d[0], d[1], d[2]]
        else:
            new = r[:6] + ["", "", ""]
        if new != r[:9]:
            diffs.append(f"{r[0]}: ids.tsv has depth={r[6] or '-'} review={r[7] or '-'}, derived depth={new[6]} review={new[7]}"
                         + ("" if r[8] == new[8] else " (note differs)"))
        lines.append("\t".join(new))
    for words, found in other_groups():
        print(f"counted, not a criterion: {len(found)} row(s) with a premise {words} under another tag than definition or moral premise"
              + (f" ({', '.join(found)})" if found else ""))
    if header != new_header:
        diffs.insert(0, "ids.tsv header has no depth/review/status_note columns")
    if write:
        with open(os.path.join(ROOT, "ids.tsv"), "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
        print(f"depth: {len(want)} arguments written to ids.tsv")
        return 0
    for d in diffs:
        print("DEPTH FAIL: " + d)
    print(f"depth: {len(want)} arguments, {len(diffs)} difference(s) from the derived values")
    return 1 if diffs else 0


def criteria_counts(topic):
    """How many rows of the topic meet each criterion on its own (sources, objections, calibration).

    The depth level is cumulative, so a row with calibration but untagged premises shows depth 1;
    these counts keep that row's calibration visible on the status line."""
    args = arguments()
    header, rows = table(topic)
    met = [0, 0, 0]
    for aid, t in args.items():
        if t != topic:
            continue
        crit = [premises(aid, topic), objections(aid, topic, rows), calibrated(aid, topic, header, rows)]
        for i, (ok, _) in enumerate(crit):
            met[i] += 1 if ok else 0
    return met


def status_line(topic, lang):
    _, rows = registry()
    mine = [r for r in rows if len(r) >= 9 and r[1] == "argument" and r[3].startswith(topic + "/snippets/")]
    src, obj, cal = criteria_counts(topic)
    total = len(mine)
    counts = {}
    for r in mine:
        counts[r[6]] = counts.get(r[6], 0) + 1
    word = {"en": ("row", "rows"), "it": ("riga", "righe")}[lang]
    dist = []
    for k, d in enumerate(sorted(counts, reverse=True)):
        n = counts[d]
        dist.append(f"{d}: {n}" + (" " + (word[0] if n == 1 else word[1]) if k == 0 else ""))
    human = sum(1 for r in mine if r[7] in ("human", "peer"))
    peer = sum(1 for r in mine if r[7] == "peer")
    if lang == "en":
        hum = "none yet" if human == 0 else f"{human} of {len(mine)} rows"
        tail = "; peer review: none" if peer == 0 else f"; peer review: {peer} of {len(mine)} rows"
        return (f"{STATUS_PREFIX['en']} depth {', '.join(dist)} (criteria met on their own, of {total} rows: "
                f"every premise sourced {src}, objections and replies {obj}, calibrated against a published "
                f"result {cal}); review: machine-checked; "
                f"human review: {hum}{tail}; breadth: not yet measured.")
    hum = "nessuna per ora" if human == 0 else f"{human} righe su {len(mine)}"
    tail = "; revisione paritaria: nessuna" if peer == 0 else f"; revisione paritaria: {peer} righe su {len(mine)}"
    return (f"{STATUS_PREFIX['it']} {DEPTH_IT} {', '.join(dist)} (criteri soddisfatti singolarmente, su {total} "
            f"righe: fonte per ogni premessa {src}, obiezioni e repliche {obj}, taratura su un risultato "
            f"pubblicato {cal}); revisione: verificata dalla macchina; "
            f"revisione umana: {hum}{tail}; ampiezza: non ancora misurata.")


def page(topic, lang):
    return f"{topic}/README.md" if lang == "en" else f"{topic}/README.it.md"


def with_status(text, line, lang):
    """The page text with the status line right under the title (inserted or replaced)."""
    lines = text.split("\n")
    t = next((i for i, l in enumerate(lines) if l.startswith("# ")), None)
    if t is None:
        return None
    rest = lines[t + 1:]
    while rest and rest[0] == "":
        rest.pop(0)
    if rest and rest[0].startswith(STATUS_PREFIX[lang]):
        rest.pop(0)
        while rest and rest[0] == "":
            rest.pop(0)
    return "\n".join(lines[:t + 1] + ["", line, ""] + rest)


def cmd_lines(write):
    bad = 0
    for topic in CONFIG:
        for lang in ("en", "it"):
            p = page(topic, lang)
            text = read(p)
            want = with_status(text, status_line(topic, lang), lang)
            if want is None:
                print(f"STATUS FAIL: {p}: no title line")
                bad += 1
            elif want != text:
                if write:
                    with open(os.path.join(ROOT, p), "w", encoding="utf-8") as f:
                        f.write(want)
                    print(f"status line written: {p}")
                else:
                    print(f"STATUS FAIL: {p}: the status line under the title is missing or differs from "
                          f"`python3 tools/depth.py line {topic} {lang}`")
                    bad += 1
    if not write:
        print(f"status lines: {2 * len(CONFIG)} pages, {bad} problem(s)")
    return 1 if bad else 0


def main(argv):
    a = argv[1:]
    if a[:1] == ["derive"] and a[1:] in ([], ["--write"]):
        try:
            return cmd_derive(a[1:] == ["--write"])
        except config.ConfigError as e:
            print(f"DEPTH FAIL: {e}")
            return 1
    if a[:1] == ["lines"] and a[1:] in ([], ["--write"]):
        return cmd_lines(a[1:] == ["--write"])
    if a[:1] == ["line"] and len(a) in (2, 3) and a[1] in CONFIG and (len(a) == 2 or a[2] in ("en", "it")):
        print(status_line(a[1], a[2] if len(a) == 3 else "en"))
        return 0
    print(__doc__.strip() if a[:1] in (["-h"], ["--help"]) else
          "usage: depth.py derive [--write] | lines [--write] | line <topic> [en|it]", file=sys.stderr)
    return 0 if a[:1] in (["-h"], ["--help"]) else 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
