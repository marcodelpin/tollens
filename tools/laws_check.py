#!/usr/bin/env python3
"""Checks the pages of legal systems: the `laws` column of topics.tsv, and the Italian twin of each.

Usage: python3 tools/laws_check.py [ROOT]     (all checks below)
       python3 tools/laws_check.py verification [PAGE ...] [--only SYSTEM,SYSTEM]
                                               (the verification check only, on the named pages)
Exit 0 = no problem, 1 = problems printed (one line each). With no page declared it says so and exits 0.

Standard library only. Checks, on both language editions:
- verification: a row that carries a verdict has a P-only verification cell: it starts with
  level P, names level P and no S, P/S or partial (Italian: parziale) for any provision; a row
  whose verdict cell is empty or starts with "not classified" / "non classificato" carries no
  verdict and is exempt; a row without the columns of the header fails. Labelled "reported, not
  verified" material may be named in the cell as long as it is not given a level;
- census: every "N rows" / "N righe" equals the number of table rows, every "N T5 rows" /
  "N righe T5" equals the computed T5 count, and every summary entry "N LABEL (names)" names
  exactly the rows whose verdict cell carries LABEL, N of them (a clause between semicolons that
  reports rows dropping the label, e.g. "Spain and France dropped", is not a list of members);
- twins: the two editions have the same rows, with the same labels and the same verification
  status, row by row;
- term pairs: listed rows keep a material qualification in both languages (TERM_PAIRS);
- internal references: no reference to working documents that the repository does not publish
  ("L<n> brief", "mandato di L<n>")."""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import topics as config  # noqa: E402

NO_PAGE = "no topic of topics.tsv declares a page of legal systems, nothing to do"
HEADER_FIRST = {"en": "System", "it": "Ordinamento"}
HEADERS = tuple("| %s |" % h for h in HEADER_FIRST.values())
# A verification level written as a standalone token: "P", "S", "P/S", "partial", "parziale".
LEVEL = re.compile(r"(?<![\w/.])(P/S|P|S|partial|parziale)(?![\w/])")
LABELS = ["INCONSISTENT", "CONDITIONAL", "CS1", "T5", "TENSION", "C3", "COHERENT"]
UNCLASSIFIED = ("not classified", "non classificato")
ROWS_RE = {"en": re.compile(r"\b(\d+)\s+rows\b"), "it": re.compile(r"\b(\d+)\s+righe\b(?!\s+T5)")}
T5_RE = {"en": re.compile(r"\b(\d+)\s+T5\s+rows\b"), "it": re.compile(r"\b(\d+)\s+righe\s+T5\b")}
# A summary clause (between semicolons) that reports rows LEAVING a label does not name members.
DROPPED_RE = re.compile(r"\b(dropped|lose|loses|tolte|tolti|perde|perdono)\b", re.I)
SUMMARY_START = {"en": "Summary (", "it": "Riepilogo ("}
BANNED = [re.compile(r"\bL\d+ brief\b", re.I), re.compile(r"\bmandato di L\d+\b", re.I)]

# Row (by its English name) -> list of (english term, italian term) that must both be present,
# plus Italian words that must not appear in that row (a broader term that loses the qualification).
TERM_PAIRS = {
    "California": {
        "pairs": [("murder", "*murder*"), ("malice aforethought", "malice aforethought")],
        "it_forbidden": ["omicidio"],
    },
    "Japan": {
        "pairs": [("art. 14(2)", "art. 14(2)"), ("spouse", "coniuge"),
                  ("the woman's consent alone suffices where the spouse is unknown or cannot express a decision",
                   None)],
        # the exception of art. 14(2) in the Italian page, by its key words in order (consent alone;
        # spouse unknown; cannot express): reversing it keeps the article number but not these
        "it_regex": [r"14\(2\):[^;]*\bsolo consenso\b[^;]*\bignoto\b[^;]*\besprimere\b"],
        "it_forbidden": [],
    },
}

# The Italian name of every row, by its English name: the twin of a row must carry this name, so a
# swap of two Italian names (rows that share labels, theorem cell and level) fails.
COUNTRY_IT = {
    "Argentina": "Argentina", "Mexico (Chihuahua)": "Messico (Chihuahua)", "Poland": "Polonia",
    "USA (federal)": "USA (federale)", "California": "California", "Spain": "Spagna",
    "Colombia": "Colombia", "England and Wales (UK)": "Inghilterra e Galles (Regno Unito)",
    "India": "India", "Australia (NSW)": "Australia (NSW)", "France": "Francia", "Italy": "Italia",
    "Hungary": "Ungheria", "Chile": "Cile", "Brazil": "Brasile", "Kenya": "Kenya",
    "El Salvador": "El Salvador", "Philippines": "Filippine", "Netherlands": "Paesi Bassi",
    "Sweden": "Svezia", "Japan": "Giappone", "Germany": "Germania", "Austria": "Austria",
    "Malta": "Malta", "Ireland": "Irlanda", "Canada": "Canada", "New Zealand": "Nuova Zelanda",
    "Israel": "Israele", "Russia": "Russia", "South Korea": "Corea del Sud", "South Africa": "Sudafrica",
}
# a provision or number of a row (`s.313`, `art. 14(2)`, `20` weeks): the same in both languages.
# Both ends of a range count (`13-20` gives 13 and 20, so `13-29` differs); a number glued to a word
# by a hyphen (`a1-08`, `C-13`) is part of a name, not a number of the row. A range may end after a
# subsection or an ordinal (`312(1)-317`, `13a-20a` with the feminine ordinal sign), and a
# provision may carry a letter (`243B`)
PROVISION_RE = re.compile(r"(?<![\w,])(?<![^\d)\u00aa\u00ba]-)\d+(?:\.\d+)?"
                          r"(?:[A-Za-z](?![A-Za-z0-9\u00aa\u00ba]))?(?:\([0-9a-z]+\))*")
# an Italian ordinal of a week (`12a settimana`, `13a-20a settimana`) is the number, not a provision
# with a letter
ORDINAL_IT_RE = re.compile(r"(\d)[a\u00aa](?=\s*-\s*\d|\s+settiman)")


def provisions(text):
    """The provisions and numbers of a text, the Italian decimal comma read as a point."""
    text = ORDINAL_IT_RE.sub(r"\1", re.sub(r"(\d),(\d)", r"\1.\2", text))
    return sorted(PROVISION_RE.findall(text))
LEDGER_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}\b")


def cells(line):
    return [c.strip() for c in line.strip().strip("|").split("|")]


def table_rows(text, lang):
    """Rows of the main table: list of (line number, cells)."""
    lines = text.splitlines()
    out, inside = [], False
    for i, line in enumerate(lines, 1):
        if not inside:
            if line.startswith("|") and cells(line)[0] == HEADER_FIRST[lang]:
                inside = True
            continue
        if not line.startswith("|"):
            break
        c = cells(line)
        if set(c[0]) <= set("-: "):
            continue
        out.append((i, c))
    return out


def strip_parens(text):
    out, depth = [], 0
    for ch in text:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth = max(0, depth - 1)
        elif depth == 0:
            out.append(ch)
    return "".join(out)


def labels_of(verdict):
    """Verdict labels: upper-case keywords outside parentheses, in the first sentence."""
    if verdict.lower().startswith(UNCLASSIFIED):
        return set()
    head = strip_parens(verdict).split(". ")[0]
    return {lab for lab in LABELS if re.search(r"(?<![\w.])" + lab + r"(?![\w])", head)}


def has_verdict(verdict):
    return not verdict.lower().startswith(UNCLASSIFIED)


def p_only(verif):
    """True when the verification cell claims P for everything: starts with P, and carries
    no P/S, no standalone S and no partial read."""
    if not re.match(r"P(\s|$|\()", verif):
        return False
    if "P/S" in verif or re.search(r"(?<![\w.])S(?![\w.])", verif):
        return False
    return not re.search(r"partial|parziale", verif, re.I)


def system_rows(text):
    """(line number, cells) for every row of the systems table of a LAWS page, cells None for a
    row that does not have the columns of the header; None when the table is missing."""
    lines = text.split("\n")
    start = next((i for i, line in enumerate(lines) if line.startswith(HEADERS)), None)
    if start is None:
        return None
    width = len(cells(lines[start]))
    rows = []
    for i in range(start + 2, len(lines)):
        if not lines[i].startswith("|"):
            break
        c = cells(lines[i])
        rows.append((i + 1, c if len(c) == width else None))
    return rows


def verification_problems(text, page, only=None):
    """The verification check on one page; `only` restricts it to the named systems."""
    rows = system_rows(text)
    if rows is None:
        return ["%s: no systems table (header %s)" % (page, " or ".join(HEADERS))]
    problems = []
    for ln, c in rows:
        if c is None:
            problems.append("%s:%d: row does not have the columns of the header" % (page, ln))
            continue
        system, verdict, verif = c[0], c[3], c[-1]
        if only is not None and system not in only:
            continue
        if not verdict.strip() or not has_verdict(verdict):
            continue
        levels = LEVEL.findall(verif)
        bad = sorted(set(lv for lv in levels if lv != "P"))
        if bad:
            why = "names " + ", ".join(bad)
        elif "P" not in levels:
            why = "names no level P"
        elif not p_only(verif):
            why = "does not start with level P"
        else:
            continue
        problems.append("%s:%d: %s: row has a verdict but its verification cell is not P-only (%s): %s"
                        % (page, ln, system, why, verif[:80]))
    return problems


def aliases(name):
    """Names a row can be cited by in the census: the full name, the name without its
    parenthesis, and the parenthesis itself (Mexico (Chihuahua) -> Chihuahua)."""
    out = {name}
    m = re.match(r"(.*?)\s*\((.*)\)\s*$", name)
    if m:
        out.update({m.group(1).strip(), m.group(2).strip()})
    return {a for a in out if a}


def mentioned(name, text):
    return any(re.search(r"(?<![\w])" + re.escape(a) + r"(?![\w])", text) for a in aliases(name))


def summary_text(text, lang):
    i = text.find(SUMMARY_START[lang])
    if i < 0:
        return None
    j = text.find("\n\n", i)
    return " ".join(text[i:j if j > 0 else len(text)].split())


def summary_entries(summary):
    """Yield (count, label, names text) for each 'N LABEL (...)' or 'N LABEL ...;' entry."""
    for m in re.finditer(r"\b(\d+) (" + "|".join(LABELS) + r")\b", summary):
        rest = summary[m.end():]
        names = ""
        if rest.startswith(" ("):
            depth, k = 0, 1
            for k in range(1, len(rest)):
                if rest[k] == "(":
                    depth += 1
                elif rest[k] == ")":
                    depth -= 1
                    if depth == 0:
                        break
            names = rest[2:k]
        yield int(m.group(1)), m.group(2), names


def check_page(text, lang, path):
    problems = []
    rows = table_rows(text, lang)
    if not rows:
        return [f"{path}: main table not found"], rows
    n = len(rows)
    t5 = sum(1 for _, c in rows if "T5" in labels_of(c[3]))
    problems += verification_problems(text, path)
    for m in ROWS_RE[lang].finditer(text):
        if int(m.group(1)) != n:
            ln = text[:m.start()].count("\n") + 1
            problems.append(f"{path}:{ln}: census says '{' '.join(m.group(0).split())}', "
                            f"the table has {n} rows")
    for m in T5_RE[lang].finditer(text):
        if int(m.group(1)) != t5:
            ln = text[:m.start()].count("\n") + 1
            problems.append(f"{path}:{ln}: census says '{' '.join(m.group(0).split())}', "
                            f"the table has {t5} T5 rows")
    summary = summary_text(text, lang)
    if summary is None:
        problems.append(f"{path}: summary paragraph not found")
    else:
        for count, label, names in summary_entries(summary):
            have = [c[0] for _, c in rows if label in labels_of(c[3])]
            if count != len(have):
                problems.append(f"{path}: summary says {count} {label}, the table has {len(have)}: "
                                f"{', '.join(have)}")
            if names:
                kept = "; ".join(x for x in names.split(";") if not DROPPED_RE.search(x))
                named = [c[0] for _, c in rows if mentioned(c[0], kept)]
                if set(named) != set(have):
                    problems.append(f"{path}: summary {label} names {sorted(named)}, "
                                    f"the table has {sorted(have)}")
    for k, line in enumerate(text.splitlines(), 1):
        for rx in BANNED:
            for m in rx.finditer(line):
                problems.append(f"{path}:{k}: internal reference '{m.group(0)}'")
    return problems, rows


def check_twins(en_rows, it_rows):
    problems = []
    if len(en_rows) != len(it_rows):
        return [f"twins: {len(en_rows)} English rows vs {len(it_rows)} Italian rows"]
    for (eln, e), (iln, i) in zip(en_rows, it_rows):
        if labels_of(e[3]) != labels_of(i[3]):
            problems.append(f"twins: {e[0]} (EN line {eln}) labels {sorted(labels_of(e[3]))} vs "
                            f"IT line {iln} {sorted(labels_of(i[3]))}")
        if p_only(e[5]) != p_only(i[5]):
            problems.append(f"twins: {e[0]} verification status differs (EN line {eln}, IT line {iln})")
        if e[4] != i[4]:
            problems.append(f"twins: {e[0]} theorem cell differs: '{e[4]}' vs '{i[4]}'")
        want = COUNTRY_IT.get(e[0])
        if want is None:
            problems.append(f"twins: {e[0]} (EN line {eln}) has no Italian name in COUNTRY_IT")
        elif i[0] != want:
            problems.append(f"twins: {e[0]} (EN line {eln}) is '{i[0]}' at IT line {iln}, expected '{want}'")
        # the provisions and numbers of the constitution, law, verdict and verification cells
        en_p = provisions(" ".join([e[1], e[2], e[3], e[5]]))
        it_p = provisions(" ".join([i[1], i[2], i[3], i[5]]))
        if en_p != it_p:
            only_en = sorted(set(en_p) - set(it_p)) or en_p
            only_it = sorted(set(it_p) - set(en_p)) or it_p
            problems.append(f"twins: {e[0]} cites other provisions in Italian (IT line {iln}): "
                            f"EN {only_en[:6]}, IT {only_it[:6]}")
    return problems


HOST_RE = re.compile(r"\b(?:[a-z0-9-]+\.)+[a-z]{2,6}\b")


def ledger_entries(text):
    """[(names, level after, whole entry text)] of the verification ledger, in page order; names =
    the row cell and the same with one or two trailing parentheses removed (`Mexico (Chihuahua)
    (residual)`, `Austria (constitution)`)."""
    out = []
    for line in text.split("\n"):
        if not line.startswith("|"):
            continue
        c = cells(line)
        if len(c) >= 4 and LEDGER_DATE_RE.match(c[0]) and "->" in c[3]:
            names, name = {c[1]}, c[1]
            for _ in range(2):
                name = re.sub(r"\s*\([^()]*\)\s*$", "", name).strip()
                names.add(name)
            out.append((names, c[3].split("->")[-1].strip(), " ".join(c)))
    return out


def check_ledger(text, lang, path, rows):
    """A row whose verification cell is P-only must rest on the ledger: its last entry ends at P, and
    every host the cell names as the place it was read (`at njt.jog.gov.hu`) appears in an entry
    for that row that ends at P. Removing the entry that records the reading fails."""
    entries = ledger_entries(text)
    problems = []
    for ln, c in rows:
        if not p_only(c[5]):
            continue
        mine = [(level, whole) for names, level, whole in entries if names & aliases(c[0])]
        if not mine or not p_only(mine[-1][0]):
            problems.append(f"{path}:{ln}: {c[0]}: verification P but the last ledger entry does not end "
                            f"at P (last: {mine[-1][0] if mine else 'none'})")
            continue
        for host in HOST_RE.findall(c[5]):
            if not any(host in whole for level, whole in mine if p_only(level)):
                problems.append(f"{path}:{ln}: {c[0]}: verification cites {host}, no ledger entry ending "
                                f"at P records a reading there")
    return problems


def check_terms(en_rows, it_rows):
    problems = []
    for (eln, e), (iln, i) in zip(en_rows, it_rows):
        spec = TERM_PAIRS.get(e[0])
        if not spec:
            continue
        en_text, it_text = " ".join(e), " ".join(i)
        for en_term, it_term in spec["pairs"]:
            if en_term not in en_text:
                problems.append(f"terms: {e[0]} (EN line {eln}) lacks '{en_term}'")
            if it_term is not None and it_term not in it_text:
                problems.append(f"terms: {e[0]} (IT line {iln}) lacks '{it_term}'")
        for rx in spec.get("it_regex", []):
            if not re.search(rx, it_text):
                problems.append(f"terms: {e[0]} (IT line {iln}) does not match /{rx}/")
        for word in spec["it_forbidden"]:
            if re.search(r"\b" + word, it_text, re.I):
                problems.append(f"terms: {e[0]} (IT line {iln}) uses '{word}', broader than the "
                                f"English term it translates")
    for name in TERM_PAIRS:
        if not any(e[0] == name for _, e in en_rows):
            problems.append(f"terms: row '{name}' not found")
    return problems


def declared_pages(root):
    """[{"en": page, "it": its twin}], one per topic with a `laws` page in topics.tsv."""
    return [{"en": r["laws"], "it": re.sub(r"\.md$", ".it.md", r["laws"])}
            for r in config.load(root) if r["laws"] != "-"]


def check(root):
    return [p for pages in declared_pages(root) for p in check_pair(root, pages)]


def check_pair(root, pages):
    problems, rows = [], {}
    for lang, rel in pages.items():
        with open(os.path.join(root, rel), encoding="utf-8") as fh:
            text = fh.read()
        p, rows[lang] = check_page(text, lang, rel)
        problems += p
        problems += check_ledger(text, lang, rel, rows[lang])
    if rows["en"] and rows["it"]:
        problems += check_twins(rows["en"], rows["it"])
        problems += check_terms(rows["en"], rows["it"])
    return problems


def main_verification(args):
    only = None
    if "--only" in args:
        i = args.index("--only")
        only = set(s.strip() for s in args[i + 1].split(",") if s.strip())
        del args[i:i + 2]
    root = config.find_root()
    pages = args or [os.path.join(root, p) for pair in declared_pages(root) for p in pair.values()]
    if not pages:
        print("laws verification: " + NO_PAGE)
        return 0
    problems = []
    for page in pages:
        with open(page, encoding="utf-8") as fh:
            problems += verification_problems(fh.read(), os.path.relpath(page, root), only)
    for p in problems:
        print("LAWS FAIL: " + p)
    print("laws verification: %d problem(s)" % len(problems))
    return 1 if problems else 0


def main(argv):
    try:
        return run(argv)
    except config.ConfigError as e:
        print(f"laws: {e}")
        return 1


def run(argv):
    if len(argv) > 1 and argv[1] == "verification":
        return main_verification(list(argv[2:]))
    root = argv[1] if len(argv) > 1 else config.find_root()
    if not declared_pages(root):
        print("laws: " + NO_PAGE)
        return 0
    problems = check(root)
    for p in problems:
        print(p)
    print(f"laws: {len(problems)} problem(s)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
