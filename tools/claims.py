#!/usr/bin/env python3
"""claims.py - tie what the Markdown tables publish to what verify.sh checks.

verify.sh compiles one snippet and one negative control per argument id of ids.tsv. On its own that
would not prove that the published tables say what was checked: a row could be printed with no id,
an id could be missing from a table, a row could cite a theorem its snippet does not contain, and a
snippet could drift from the library declaration it says it copies. This tool closes those gaps.
Standard library only.

Commands:

    python3 tools/claims.py rows
        Every table page (EN and IT) is read. Each published row (a table line starting with an id,
        `| A0045 (was K18) | ...`) must be an argument of ids.tsv whose snippet lives in the same
        topic directory, with the same old code; every argument of ids.tsv must be published exactly
        once in its table, in both languages. Every Lean name a row cites (a backticked name, or a
        name or code in the Theorems column of the positions table) that is a declaration of the
        library must be declared in the row's snippet: a citation that the snippet does not check
        fails. A plain name that is a premise (an explicit binder `(kills : ...)`) of the snippet
        counts as declared there. The check is strict (docs/adr/0001-verifier-contract.md): in a
        table whose header starts with `#` or `id`, a row with an empty or malformed id cell fails,
        and so does an argument row that a blank line has cut off from its table header (Markdown
        prints it as text); a name in a proof-citing position (the Theorems column, a code that
        opens a parenthesized group even when text follows it, `(ME1, with ...)`, a backticked
        name in parentheses in the Lean-verdict column) that is declared neither in the snippet
        nor in the library is an unknown name and fails. The snippet header must match the row:
        `Check:` names the snippet's own path; every verdict cell holds a verdict keyword (VALID,
        INVALID, INCONSISTENT, CONSISTENT, CONDITIONAL, or the Italian form), the Italian cell the
        same keywords as the English one; the header `Verdict:` equals the verdict cell where
        topics.tsv calls the table `positions` (a verdict-only column), and names the same
        keywords as the cell in the other tables.
        Exit 1 on any problem.

    python3 tools/claims.py coverage
        REPORT ONLY, exit 0. Per topic: the cited theorems, their hypotheses, and how many of the
        hypotheses are never named in the English pages of the topic.

    python3 tools/claims.py copies-prepare <workdir>
        For every snippet, write <workdir>/<id>.lean = the snippet unchanged, followed by
        `set_option pp.all true` and one `#check @N` (theorems) or `#print N` (definitions,
        structures, inductives) per declaration it makes; write <workdir>/Library.lean = the
        import of the library that topics.tsv names (`import Proofs`) followed by the same commands
        for all declarations. Line numbers of the snippet are unchanged (the commands are appended).

    python3 tools/claims.py copies-compare <workdir>
        Read <workdir>/<id>.out (the output of `lean --json <workdir>/<id>.lean`) and
        <workdir>/Library.out (the output of `lake env lean --json <workdir>/Library.lean`) and compare, declaration by
        declaration, the fully elaborated statement (pp.all, so implicit arguments, instances and
        universe levels are printed). For a theorem the statement (its type) is compared, for a
        definition its type and body. A declaration missing from the library, or with a different
        elaborated form, fails. Exit 1 on any problem.

    python3 tools/claims.py lean-text <json output> <file name shown> <max line>
        Print a `lean --json` output as plain `lean` prints it, dropping the messages of lines past
        <max line>. JSON is needed because plain `lean` prints info messages (`#check`, `#print`)
        without a position, so they cannot be matched to the command that produced them.

    python3 tools/claims.py control <id> <control file> <lean output of the control>
        The control's `-- CONTROL <label>` blocks must be exactly the blocks listed for <id> in
        tools/controls.tsv, in order; each block must declare the listed declaration, and the set of
        reasons its errors give (unsolved-goals, omega, decide, type-mismatch, ...) must be exactly
        the listed one. Any other failure (a different proof error, an unknown name, a parse error)
        is a WRONG-REASON. Prints OK or the first mismatch.

    python3 tools/claims.py control-claims
        The last column of tools/controls.tsv says what each block claims (ADR 0001, rule 2):
        `proof-only` (the published proof uses the premise) or `model:<declaration>[@<id>]` (a
        named model or countermodel, declared in the snippet or the control, or in the snippet of
        row <id>). Fails on a model not declared there or not named by the block's marker, on a
        proof-only block whose marker speaks of a model or of necessity, and on a twin `X_twin`
        whose conclusion states another property than the block `X_control`. Prints the count
        of blocks per class.

    python3 tools/claims.py controls-record <workdir>
        Rewrite tools/controls.tsv from the control outputs <workdir>/<id>.ctl.out (verify.sh keeps
        them when KEEP=<dir> is set). Only when a control is added or changed on purpose; review
        the diff.

Why elaborated statements and not the source text: the snippets inline the Core definitions they
use and are reformatted; what must be equal is what Lean understood, and pp.all prints exactly that.
Proof terms of theorems are not compared: a proof may legitimately differ (the theorem is re-proved
by `lean` itself in the snippet), the claim is about the statement.

The topics, their pages and the library come from topics.tsv (tools/topics.py) of the repository the
tool is run from. Where that repository has the engine only as a Lake dependency, the shared
definitions under .lake/packages/tollens/Proofs/Core belong to its library too.
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import topics as config  # noqa: E402  (topics.tsv: the topics, their pages, the library)

# where a repository that has the engine as a Lake dependency finds the shared definitions
ENGINE_CORE = os.path.join(".lake", "packages", "tollens", "Proofs", config.CORE)


def configure(root):
    """Read the topics of the repository at root; every command works on it."""
    global ROOT, TOPICS, TABLE_PAGES, POSITIONS, LIBRARY
    rows = config.load(root)
    ROOT = root
    TOPICS = [r["topic"] for r in rows]
    TABLE_PAGES = {r["topic"]: [r["page_en"], r["page_it"]] for r in rows}
    # topics whose table has a Theorems column and a verdict-only column
    POSITIONS = {r["topic"] for r in rows if r["table"] == "positions"}
    LIBRARY = rows[0]["lean"].split("/")[0]
    _OTHER.clear()


_OTHER = {}  # id -> names declared in its snippet (see other_full)
try:
    configure(config.find_root())
except config.ConfigError as e:
    sys.exit(f"claims.py: {e}")
ROW_RE = re.compile(r"^\|\s*(A\d{4})\s*(?:\((?:was|era)\s+([A-Z]+\d+)\))?\s*\|")
DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([^\s(:{\[]+)?")
IDENT = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"


def read(path):
    with open(os.path.join(ROOT, path), encoding="utf-8") as f:
        return f.read()


def arguments():
    """id -> (topic, alias) for every argument of ids.tsv."""
    out = {}
    lines = read("ids.tsv").splitlines()
    for line in lines[1:]:
        cols = line.split("\t")
        if len(cols) < 6 or cols[1] != "argument":
            continue
        topic = cols[3].split("/snippets/")[0]
        out[cols[0]] = (topic, cols[5])
    return out


def strip_comments(text):
    """Remove Lean comments, keeping line structure (newlines inside block comments are kept)."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def premise_names(text):
    """Names of the explicit binders `(name : T)` / `(n1 n2 : T)` of a Lean file (comments removed):
    the premises of its theorems, which a row may cite by name (`kills`)."""
    names = set()
    for group in re.findall(r"\(\s*([A-Za-z_][A-Za-z0-9_']*(?:\s+[A-Za-z_][A-Za-z0-9_']*)*)\s*:(?!=)",
                            strip_comments(text)):
        names.update(group.split())
    return names


def declarations(text):
    """[(kind, fully qualified name)] of the named declarations of a Lean file, in order.

    Tracks `namespace X` / `section` / `end`; anonymous instances and `example` are skipped."""
    scopes, out = [], []
    for line in strip_comments(text).splitlines():
        s = line.strip()
        m = re.match(r"^namespace\s+(\S+)", line)
        if m:
            scopes.append(("ns", m.group(1)))
            continue
        if re.match(r"^section\b", line):
            scopes.append(("sec", ""))
            continue
        if re.match(r"^end\b", line) and scopes:
            scopes.pop()
            continue
        if line != s:
            continue  # indented: not a top-level declaration
        m = DECL_RE.match(line)
        if not m or not m.group(2) or m.group(1) == "instance":
            continue
        kind, name = m.group(1), m.group(2)
        if name.startswith("_root_."):
            full = name[len("_root_."):]
        else:
            full = ".".join([v for k, v in scopes if k == "ns"] + [name])
        out.append((kind, full))
    return out


def library_names():
    """Short (last component) and full names declared in the library of the repository, and in the
    shared definitions of the engine where it is a dependency."""
    short, full = set(), set()
    for top in (LIBRARY, ENGINE_CORE):
        for dirpath, _, files in os.walk(os.path.join(ROOT, top)):
            for f in files:
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(dirpath, f), ROOT)
                    for _, name in declarations(read(rel)):
                        full.add(name)
                        short.add(name.split(".")[-1])
    return short, full


def other_full(aid, args):
    """Fully qualified names declared in the snippet of another argument (empty if unknown)."""
    if aid not in _OTHER:
        p = snippet_path(args[aid][0], aid) if aid in args else ""
        _OTHER[aid] = ({n for _, n in declarations(read(p))}
                       if p and os.path.exists(os.path.join(ROOT, p)) else set())
    return _OTHER[aid]


def snippet_path(topic, aid):
    return f"{topic}/snippets/{aid}.lean"


CODE = r"[A-Z][A-Za-z]*\d+[a-z]?"
# the words that join two codes or two verdicts, in both languages ('TR1 and DR7', 'TR1 o DR7')
CONNECTOR = r"\b(?:and|or|ed|e|o|oppure)\b"
CODE_SEP = r"(?:,|/|" + CONNECTOR + r")"
CONNECTOR_RE = re.compile(CONNECTOR)
# a parenthesized group that opens with one or more codes, possibly followed by text:
# '(ME1)', '(ME1, with the clinical premise ...)', '(M5 and EQ4 are separate VALID steps)'
PAREN_CODES_RE = re.compile(r"^\s*(" + CODE + r"(?:\s*" + CODE_SEP + r"\s*" + CODE + r")*)(?=$|[\s,;:.])")
# a run of codes anywhere in a cell, with the connectors between them ('CN1', 'TR1 and DR7')
CODE_RUN_RE = re.compile(r"\b" + CODE + r"(?:\s*" + CODE_SEP + r"\s*" + CODE + r")*\b")
# Lean names a row may cite that are not declared in this repository (Lean core); a cited name
# that is neither here, nor in a snippet, nor in the library is an unknown name and fails.
EXTERNAL = {"Classical.choice", "Function.cantor_injective", "Nat.succ",
            "decide",  # the Lean tactic: '(`condorcet_cycle`, by `decide`)'
            "Arrow", "Arrow_Order"}  # Nipkow's Isabelle theory and theorem, cited for calibration
SEP_RE = re.compile(r"^\|[\s:|-]+\|?\s*$")


def paren_codes(row):
    """Codes that open a parenthesized group of the row, with or without trailing text. Argument
    ids (A0013) and their old-code notes ('was C8') are not codes."""
    out = set()
    for group in re.findall(r"\(([^()]*)\)", row):
        m = PAREN_CODES_RE.match(group)
        if m:
            out.update(t for t in re.split(r"\s*" + CODE_SEP + r"\s*", m.group(1).strip()) if t
                       and not re.fullmatch(r"[AF]\d{4}", t))
    return out


def cells_of(row):
    """The cells of a table line as a GFM renderer splits them: an optional leading and trailing
    pipe, cells separated by unescaped pipes, `\\|` kept as a literal pipe inside a cell."""
    s = row.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith("\\|"):
        s = s[:-1]
    return [c.strip().replace("\\|", "|") for c in re.split(r"(?<!\\)\|", s)]


DELIM_CELL_RE = re.compile(r"^:?-+:?$")
# a line that starts another block and so ends a table (GFM): a blank line, an ATX heading, a block
# quote, a fence, a list item, an HTML block, or a line indented as code
BLOCK_START_RE = re.compile(r"^\s*$|^ {0,3}(?:#{1,6}(?:\s|$)|>|```|~~~|[-*+]\s|\d{1,9}[.)]\s|<)|^(?: {4,}|\t)")
# a line that looks like an argument row; outside a table Markdown prints it as text
ROW_LIKE_RE = re.compile(r"^\s*\|\s*A\d{4}\b")
ID_CELL_RE = re.compile(r"^(A\d{4})\s*(?:\((?:was|era)\s+([A-Z]+\d+)\))?$")


def is_delimiter(line):
    if "|" not in line or not re.match(r"^ {0,3}\S", line):
        return False
    return all(DELIM_CELL_RE.match(c) for c in cells_of(line))


def markdown_tables(lines):
    """Events of a Markdown page read as a GFM renderer reads tables: ('header', ln, cells) for the
    header of a table, ('row', ln, cells) for every line the renderer puts in its body (indented by
    up to three spaces, with or without a leading pipe, until a blank line or the start of another
    block), ('text', ln, line) for every other line. A header whose cell count differs from the
    delimiter row below it is not a table: both lines are text."""
    i, n, in_table = 0, len(lines), False
    while i < n:
        line, ln = lines[i], i + 1
        if in_table:
            if BLOCK_START_RE.match(line):
                in_table = False
            else:
                yield "row", ln, cells_of(line)
                i += 1
                continue
        if (re.match(r"^ {0,3}\S", line) and i + 1 < n and is_delimiter(lines[i + 1])
                and len(cells_of(line)) == len(cells_of(lines[i + 1]))):
            yield "header", ln, cells_of(line)
            in_table = True
            i += 2
            continue
        yield "text", ln, line
        i += 1


def resolves(name, fulls):
    """True if name (a short or qualified name, or a code such as DR8 standing for `DR8_...`) names
    one of the fully qualified declarations fulls: the last component matches, and the qualifier,
    if any, is the run of namespaces directly above it, so that the name is a contiguous suffix of
    the declared one (`Arguments.C3` and `Topic.Arguments.C3` for
    `Topic.Arguments.C3_viability_vs_intrinsic_status`; `Topic.C3`, which skips a namespace,
    and `TypoNamespace.C3` name nothing)."""
    parts = name.split(".")
    qual, last = parts[:-1], parts[-1]
    is_code = re.fullmatch(CODE, last) is not None
    for f in fulls:
        fp = f.split(".")
        if not (fp[-1] == last or (is_code and fp[-1].startswith(last + "_"))):
            continue
        ns = fp[:-1]
        if not qual or (len(qual) <= len(ns) and ns[len(ns) - len(qual):] == qual):
            return True
    return False


RANGE_RE = re.compile(r"([A-Z][A-Za-z]*)(\d+)-\1?(\d+)")


def theorem_tokens(cell):
    """The names of a Theorems cell. A range `E1-E5` stands for each of its members, every one of
    which must resolve; a token that is neither a name nor a range is kept as it is (and fails as
    an unknown name)."""
    out = []
    for tok in re.split(r"[,;\s]+", cell):
        tok = tok.strip("`()")
        if not tok:
            continue
        m = RANGE_RE.fullmatch(tok)
        if m:
            lo, hi = int(m.group(2)), int(m.group(3))
            members = range(lo, hi + 1) if lo <= hi and hi - lo <= 100 else (lo, hi)
            out.extend(f"{m.group(1)}{k}" for k in members)
        else:
            out.append(tok)
    return out


def cited_names(row, topic, theorems_col, verdict_col=None):
    """(names, strict) for a table row. names = the Lean names it cites: backticked identifiers,
    plus the Theorems column and the codes in parentheses (positions table). strict = the subset in
    a proof-citing position, which must resolve to a declaration (or a premise) of the snippet or of
    a row it names by id: every token of the Theorems column, every code opening a parenthesized
    group, and every backticked name inside a parenthesized group of the Lean-verdict column
    ('... repeats for ever (`recurrence_forever`)'). A backticked name elsewhere in the row (a
    premise label in prose, a name of another formalization in the published-verdict column) is
    only checked against the library."""
    names = set(re.findall(r"`(" + IDENT + r")`", row))
    strict = set()
    cells = cells_of(row)
    if theorems_col is not None:
        if theorems_col < len(cells):
            strict.update(theorem_tokens(cells[theorems_col]))
        # a code in parentheses anywhere in the row is the proof of the claim next to it:
        # 'with "never kill an INNOCENT": no contradiction (CL1)'; text after the code does not
        # hide it: '(ME1, with the clinical premise that ...)' cites ME1
        strict.update(paren_codes(row))
    if verdict_col is not None and verdict_col < len(cells):
        for group in re.findall(r"\(([^()]*)\)", cells[verdict_col]):
            strict.update(re.findall(r"`(" + IDENT + r")`", group))
    names.update(strict)
    return names, strict


# the verdict keywords; a verdict cell (and a snippet header `Verdict:`) must hold at least one
# (the Italian pages may print the Italian form, which counts as the same keyword)
VERDICT_KW_RE = re.compile(r"\b(VALID|INVALID|INCONSISTENT|CONSISTENT|CONDITIONAL"
                           r"|VALIDO|INVALIDO|INCONSISTENTE|CONSISTENTE|CONDIZIONALE)\b")
VERDICT_IT = {"VALIDO": "VALID", "INVALIDO": "INVALID", "INCONSISTENTE": "INCONSISTENT",
              "CONSISTENTE": "CONSISTENT", "CONDIZIONALE": "CONDITIONAL"}


def verdict_keywords(text):
    return {VERDICT_IT.get(k, k) for k in VERDICT_KW_RE.findall(text)}


def verdict_signature(cell):
    """The language-independent content of a verdict cell, which the English and the Italian cell
    must share: the verdict keywords in order, the cited names (backticked names and codes in
    parentheses), the numbers, and, for each verdict keyword, whether its clause qualifies it with
    words (bare `INCONSISTENT` against `INCONSISTENT with an added premise ... (CN1)` differs). A
    clause runs from its keyword to the next one; the text before the first keyword belongs to the
    first clause. Codes and the connectors between them (`and`/`e`, `or`/`o`) are not qualifiers."""
    kws = tuple(VERDICT_IT.get(k, k) for k in VERDICT_KW_RE.findall(cell))
    names = tuple(sorted(set(re.findall(r"`(" + IDENT + r")`", cell)) | paren_codes(cell)))
    plain = re.sub(r"`[^`]*`", " ", cell)
    # a number is language-independent once the decimal comma is read as a point (1,1 = 1.1); a
    # digit run inside a word or a decade ('1970s', "'70") is not a number of the claim
    nums = tuple(sorted(n.replace(",", ".") for n in
                        re.findall(r"(?<![A-Za-z_0-9.,'])\d+(?:[.,]\d+)?(?![A-Za-z_0-9'])", plain)))
    # the letters of a code ('CN1', 'TR1 and DR7') are not words that qualify the verdict: a cell
    # reduced to `INCONSISTENT (CN1)` is bare. Each clause is judged on its own, so a qualifier
    # left on one verdict does not cover another verdict of the cell cut to its code
    parts = VERDICT_KW_RE.split(plain)  # [before, keyword, clause, keyword, clause, ...]
    clauses = [(parts[0] if k == 1 else "") + parts[k + 1] for k in range(1, len(parts), 2)]
    qualified = tuple(bool(re.search(r"[^\W\d_]{2,}", CONNECTOR_RE.sub(" ", CODE_RUN_RE.sub(" ", c))))
                      for c in clauses)
    return {"keywords": kws, "names": names, "numbers": nums, "qualified": qualified}


def snippet_header(text):
    """(verdict, check path) of the header comment of a snippet (None where a line is missing):
    `  Verdict: <text>` and `  Check: `lean <path>` ...`."""
    m = re.match(r"\s*/-(.*?)-/", text, re.S)
    head = m.group(1) if m else ""
    # the verdict may wrap: it runs to the first blank line or the next `Label:` line (`Reading:`)
    v = re.search(r"^[ \t]*Verdict:[ \t]*(.*?)\n(?=[ \t]*\n|[ \t]*[A-Z][A-Za-z]*:\s)", head + "\n\n",
                  re.M | re.S)
    c = re.search(r"^\s*Check:\s*`lean\s+([^`\s]+)`", head, re.M)
    verdict = " ".join(v.group(1).split()) if v else None
    return verdict, (c.group(1) if c else None)


def header_problems(page, ln, aid, snip, text, cell, exact):
    """Problems of the snippet header against the row that cites it. The `Check:` path must be the
    snippet's own path. Where the verdict column holds only the verdict (a table with a Theorems
    column: `positions` in topics.tsv) the header `Verdict:` must equal the cell; where the cell also
    carries the theorem names and the explanation (the other tables) the header is a summary and
    must name the same verdict keywords as the cell."""
    out = []
    verdict, check = snippet_header(text)
    if check is None:
        out.append(f"{snip}: header has no `Check: `lean <path>`` line")
    elif check != snip:
        out.append(f"{snip}: header `Check:` names {check}, not the snippet's own path {snip}")
    if verdict is None:
        out.append(f"{snip}: header has no `Verdict:` line")
    elif cell is not None:
        if exact and verdict != " ".join(cell.split()):
            out.append(f"{page}:{ln}: {aid} row verdict '{cell[:70]}' differs from the header `Verdict:` "
                       f"of {snip} '{verdict[:70]}'")
        elif not exact and verdict_keywords(verdict) != verdict_keywords(cell):
            out.append(f"{page}:{ln}: {aid} row verdict names {sorted(verdict_keywords(cell))}, the header "
                       f"`Verdict:` of {snip} names {sorted(verdict_keywords(verdict))}")
    return out


def table_header(line):
    """(id column?, Theorems column, Lean-verdict column) of a table header (a line or its cells)."""
    cells = [c.lower() for c in (cells_of(line) if isinstance(line, str) else line)]
    theorems = next((k for k, c in enumerate(cells) if c in ("theorems", "teoremi")), None)
    verdict = next((k for k, c in enumerate(cells) if re.match(r"(our |nostro )?(verdict|verdett)", c)), None)
    return cells[0] in ("#", "id"), theorems, verdict


def cmd_rows():
    args = arguments()
    _, lib_full = library_names()
    problems = []
    en_signature = {}
    for topic, pages in TABLE_PAGES.items():
        want = {a for a, (t, _) in args.items() if t == topic}
        for page in pages:
            seen = {}
            id_table, theorems_col, verdict_col = False, None, None
            lines = read(page).splitlines()
            for kind, ln, item in markdown_tables(lines):
                if kind == "text":
                    if ROW_LIKE_RE.match(item):
                        # Markdown renders it as text, not as a row (a blank line ended the table, or
                        # the header and delimiter above it do not make a table)
                        problems.append(f"{page}:{ln}: argument row outside a table (no header and separator "
                                        f"above it): {item.strip()[:60]}")
                    continue
                if kind == "header":
                    id_table, theorems_col, verdict_col = table_header(item)
                    if topic not in POSITIONS:
                        theorems_col = None
                    if id_table and verdict_col is None:
                        problems.append(f"{page}:{ln}: argument table with no verdict column "
                                        f"(Verdict / Our verdict / Verdetto): {' | '.join(item)[:80]}")
                    if id_table and topic in POSITIONS and theorems_col is None:
                        problems.append(f"{page}:{ln}: positions table with no Theorems column: "
                                        f"{' | '.join(item)[:80]}")
                    continue
                cells = item
                line = "| " + " | ".join(cells) + " |"
                m = ID_CELL_RE.match(cells[0])
                if not m:
                    if id_table:
                        # an argument table publishes only argument rows: a row with an empty or
                        # malformed id cell is a published claim that nothing checks
                        problems.append(f"{page}:{ln}: row of an argument table without a valid id "
                                        f"(`| A0000 | ...`): {line[:60]}")
                    elif re.match(r"^(?:A|F)\d{4}\b", cells[0]) or re.match(r"^[A-Z]{1,2}\d+\b", cells[0]):
                        problems.append(f"{page}:{ln}: table row with an id that is not a published argument row: {line[:60]}")
                    continue
                if not id_table:
                    problems.append(f"{page}:{ln}: argument row in a table whose header does not start with "
                                    f"`#` or `id`: {line[:60]}")
                    continue
                aid, old = m.group(1), m.group(2)
                if aid in seen:
                    problems.append(f"{page}:{ln}: {aid} published twice (first at line {seen[aid]})")
                seen[aid] = ln
                if aid not in args:
                    problems.append(f"{page}:{ln}: {aid} is published but is not an argument of ids.tsv")
                    continue
                t, alias = args[aid]
                if t != topic:
                    problems.append(f"{page}:{ln}: {aid} is published in the {topic} table but ids.tsv puts it in {t}")
                    continue
                if old and old != alias:
                    problems.append(f"{page}:{ln}: {aid} says old code {old}, ids.tsv says {alias or '(none)'}")
                if alias and not old:
                    problems.append(f"{page}:{ln}: {aid} does not show its old code {alias}")
                snip = snippet_path(topic, aid)
                if not os.path.exists(os.path.join(ROOT, snip)):
                    continue  # verify.sh reports the missing file
                sdecl = [n for _, n in declarations(read(snip))]
                spremises = premise_names(read(snip))
                cell = cells[verdict_col] if verdict_col is not None and verdict_col < len(cells) else None
                if verdict_col is not None and not verdict_keywords(cell or ""):
                    problems.append(f"{page}:{ln}: {aid} verdict cell holds no verdict keyword "
                                    f"(VALID, INVALID, INCONSISTENT, CONSISTENT, CONDITIONAL): {(cell or '')[:60]}")
                if page == pages[0]:  # the snippet headers are English: compared with the English row
                    problems.extend(header_problems(page, ln, aid, snip, read(snip), cell, theorems_col is not None))
                    en_signature[aid] = verdict_signature(cell or "")
                    en_signature[aid]["theorems"] = theorems_of(cells, theorems_col)
                elif aid in en_signature:
                    ours, theirs = verdict_signature(cell or ""), en_signature[aid]
                    # the Theorems cells cite the same theorems in both languages (in any order)
                    mine = theorems_of(cells, theorems_col)
                    if mine != theirs["theorems"]:
                        problems.append(f"{page}:{ln}: {aid} Theorems cell differs from the English row: "
                                        f"{list(mine)} here, {list(theirs['theorems'])} in English")
                    for key in ("keywords", "names", "numbers", "qualified"):
                        if ours[key] != theirs[key]:
                            problems.append(f"{page}:{ln}: {aid} verdict cell differs from the English row in its "
                                            f"{key}: {ours[key]} here, {theirs[key]} in English")
                names, strict = cited_names(line, topic, theorems_col, verdict_col)
                for name in sorted(names):
                    last = name.split(".")[-1]
                    # a declaration of the snippet; a short code (DR8, M5) names the theorem `DR8_...`;
                    # a qualifier must be a run of its namespaces
                    if resolves(name, sdecl):
                        continue
                    # a premise of a theorem of the snippet, cited by its binder name (`kills`)
                    if "." not in name and name in spremises:
                        continue
                    # a cross-reference: the name belongs to another row this row names by id
                    others = [other_full(o, args) for o in re.findall(r"\bA\d{4}\b", line) if o != aid]
                    if any(resolves(name, o) for o in others):
                        continue
                    if resolves(name, lib_full) or (name not in strict and resolves(last, lib_full)):
                        problems.append(f"{page}:{ln}: {aid} cites {name}, which its snippet {snip} does not declare")
                        continue
                    if name in strict and name not in EXTERNAL:
                        problems.append(f"{page}:{ln}: {aid} cites {name}, an unknown name (declared neither in its "
                                        f"snippet {snip} nor in the library)")
            for aid in sorted(want - set(seen)):
                problems.append(f"{page}: argument {aid} of ids.tsv is not published in this table")
    for p in problems:
        print("ROWS FAIL: " + p)
    print(f"rows: {len(args)} arguments, {len(problems)} problem(s)")
    return 1 if problems else 0


def theorems_of(cells, theorems_col):
    """The theorem names of the Theorems cell of a row, as a sorted tuple (empty where the table
    has no Theorems column)."""
    if theorems_col is None or theorems_col >= len(cells):
        return ()
    return tuple(sorted(set(theorem_tokens(cells[theorems_col]))))


# the start of a theorem declaration, attributes and modifiers included (`@[simp] protected theorem`)
THEOREM_PREFIX = r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+"


def theorem_hypotheses(text, name):
    """Explicit binders `(h : T)` of theorem <name> (short name) of a Lean file that are hypotheses:
    T states something (it contains an arrow, a quantifier, a relation, or applies a predicate to
    arguments). Binders of a type, a predicate symbol (`(P : Act -> Prop)`) or a plain object
    (`(a : Act)`) are vocabulary, not hypotheses. Returns None if the theorem is not found."""
    text = strip_comments(text)
    m = re.search(THEOREM_PREFIX + r"(?:\S+\.)?" + re.escape(name) + r"\b", text, re.M)
    if not m:
        return None
    return hypotheses_from(text, m.end())[0]


def hypotheses_from(text, pos):
    """(hypotheses, offset where the binders end) of the theorem whose name ends at offset pos of
    text, a Lean file with its comments removed (see theorem_hypotheses)."""
    # the propositions in scope: a binder of type Prop of this theorem (`(Aborted : Prop)`) or a
    # file-level `def`/`axiom`/`opaque`/`variable` of type Prop; a binder whose type is one of them
    # is a proof the theorem uses (`(aborted : Aborted)`), a hypothesis, not vocabulary
    props = set()
    for decl in re.finditer(r"^(?:def|axiom|opaque|abbrev)\s+(\S+)\s*:\s*Prop\b", text, re.M):
        props.add(decl.group(1).split(".")[-1])
    for group in re.finditer(r"^variable\b.*$", text, re.M):
        for names in re.findall(r"\(([^():]+):\s*Prop\s*\)", group.group(0)):
            props.update(names.split())
    i, n, depth, hyps = pos, len(text), 0, []
    while i < n:
        ch = text[i]
        if depth == 0 and (text.startswith(":=", i) or ch == ":"):
            break  # the conclusion
        if ch in "({[":
            if depth == 0:
                start, opener = i, ch
            depth += 1
        elif ch in ")}]":
            depth -= 1
            if depth == 0 and opener == "(":
                group = text[start + 1:i]
                if ":" in group:
                    names, typ = group.split(":", 1)
                    typ = " ".join(typ.split())
                    if typ == "Prop":
                        props.update(names.split())
                    vocabulary = (re.fullmatch(r"[A-Za-z_][\w'.]*", typ) or re.search(r"(?:Prop|Type\w*)$", typ))
                    if typ.split(".")[-1] in props:
                        vocabulary = False
                    # a function symbol (`Impairment : Act -> Nat`): a chain of plain names whose
                    # result is not a proposition in scope
                    chain = [p.strip() for p in split_top(typ, "->")]
                    if (len(chain) > 1 and all(re.fullmatch(r"[A-Za-z_][\w'.]*", p) for p in chain)
                            and chain[-1].split(".")[-1] not in props and chain[-1] != "False"):
                        vocabulary = True
                    if not vocabulary and not typ.startswith("="):
                        hyps.extend(names.split())
        i += 1
    return hyps, i


def cmd_coverage():
    """REPORT ONLY (exit 0). For each theorem a published row cites from its own snippet, the
    hypotheses (explicit premise binders) whose name appears nowhere in the English pages of the
    topic (a row that names no theorem of its snippet counts every theorem of the snippet): the premises a reader of the pages is never told the proof uses by that name. Totals
    per topic; an audit decides which of them the pages describe in other words."""
    args = arguments()
    grand = [0, 0, 0]
    for topic, pages in TABLE_PAGES.items():
        prose = "\n".join(read(os.path.join(topic, f)) for f in sorted(os.listdir(os.path.join(ROOT, topic)))
                          if f.endswith(".md") and not f.endswith(".it.md"))
        words = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", prose))
        theorems = hyps = unnamed = 0
        theorems_col, verdict_col = None, None
        for kind, ln, item in markdown_tables(read(pages[0]).splitlines()):
            if kind == "header":
                _, theorems_col, verdict_col = table_header(item)
                if topic not in POSITIONS:
                    theorems_col = None
                continue
            if kind != "row":
                continue
            m = ID_CELL_RE.match(item[0])
            if not m or m.group(1) not in args:
                continue
            line = "| " + " | ".join(item) + " |"
            snip = snippet_path(topic, m.group(1))
            if not os.path.exists(os.path.join(ROOT, snip)):
                continue
            text = read(snip)
            sshort = [n.split(".")[-1] for k, n in declarations(text) if k in ("theorem", "lemma")]
            names, _ = cited_names(line, topic, theorems_col, verdict_col)
            cited = set()
            for name in names:
                last = name.split(".")[-1]
                cited.update(s for s in sshort if s == last or (re.fullmatch(CODE, last) and s.startswith(last + "_")))
            if not cited:  # a row that names no theorem rests on every theorem of its snippet
                cited = set(sshort)
            for thm in sorted(cited):
                hs = theorem_hypotheses(text, thm) or []
                theorems += 1
                hyps += len(hs)
                unnamed += sum(1 for h in hs if h not in words)
        print(f"premise coverage {topic}: {theorems} cited theorem(s), {hyps} hypotheses, "
              f"{unnamed} never named in the English pages")
        for k, v in enumerate((theorems, hyps, unnamed)):
            grand[k] += v
    print(f"premise coverage total: {grand[0]} cited theorem(s), {grand[1]} hypotheses, "
          f"{grand[2]} never named in the English pages (report only, not a failure)")
    return 0


def snippet_files():
    args = arguments()
    for aid in sorted(args):
        topic = args[aid][0]
        p = snippet_path(topic, aid)
        if os.path.exists(os.path.join(ROOT, p)):
            yield aid, p


def probe(kind, name):
    return f"#check @{name}" if kind in ("theorem", "lemma") else f"#print {name}"


def cmd_copies_prepare(work):
    os.makedirs(work, exist_ok=True)
    lib_lines = ["import " + LIBRARY, "set_option pp.all true"]
    seen = set()
    for aid, p in snippet_files():
        text = read(p)
        if not text.endswith("\n"):
            text += "\n"
        decls = declarations(text)
        extra = ["set_option pp.all true"] + [probe(k, n) for k, n in decls]
        with open(os.path.join(work, aid + ".lean"), "w", encoding="utf-8") as f:
            f.write(text + "\n".join(extra) + "\n")
        with open(os.path.join(work, aid + ".decls"), "w", encoding="utf-8") as f:
            base = text.count("\n") + 1  # line of `set_option`
            for k, (kind, name) in enumerate(decls, 1):
                f.write(f"{base + k}\t{kind}\t{name}\n")
        for kind, name in decls:
            if name not in seen:
                seen.add(name)
                lib_lines.append(probe(kind, name))
    with open(os.path.join(work, "Library.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(lib_lines) + "\n")
    with open(os.path.join(work, "Library.decls"), "w", encoding="utf-8") as f:
        for k, line in enumerate(lib_lines[2:], 3):
            f.write(f"{k}\t{line.split()[-1].lstrip('@')}\n")
    return 0


def json_messages(out_text):
    """[(line, severity, text)] of a `lean --json` output, plus (None, 'raw', line) for any line
    that is not a JSON message (a crash report on stderr)."""
    res = []
    for raw in out_text.splitlines():
        try:
            m = json.loads(raw)
        except ValueError:
            if raw.strip():
                res.append((None, "raw", raw))
            continue
        if not isinstance(m, dict) or "pos" not in m:
            res.append((None, "raw", raw))
            continue
        sev = {"information": "info"}.get(m.get("severity"), m.get("severity"))
        res.append((m["pos"]["line"], sev, m.get("data", "")))
    return res


def messages(out_text):
    """line -> [(severity, text)] for every message of a `lean --json` output."""
    res = {}
    for ln, sev, text in json_messages(out_text):
        if ln is not None:
            res.setdefault(ln, []).append((sev, text))
    return res


def cmd_lean_text(json_path, path_shown, max_line):
    """Print a `lean --json` output the way plain `lean` prints it (info messages bare, errors and
    warnings as `<file>:<line>:<col>: <severity>: <text>`), keeping only the messages of lines
    <= max_line; lines that are not JSON messages are printed unchanged."""
    max_line = int(max_line)
    for raw in open(json_path, encoding="utf-8", errors="replace").read().splitlines():
        try:
            m = json.loads(raw)
        except ValueError:
            print(raw)
            continue
        if not isinstance(m, dict) or "pos" not in m:
            print(raw)
            continue
        if m["pos"]["line"] > max_line:
            continue
        sev = m.get("severity")
        data = m.get("data", "")
        if sev == "information":
            print(data)
        else:
            print(f"{path_shown}:{m['pos']['line']}:{m['pos']['column']}: {sev}: {data}")
    return 0


AUX_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*\.(match|proof|eq)_\d+")


def normal(text):
    """Whitespace collapsed, and compiler-generated auxiliary names (`f.match_1`, `f.proof_2`)
    replaced by their kind: Lean names a pattern-matcher after the first definition that needs it and
    reuses it for an identical match elsewhere, so the same body can mention `prof.match_1` in one
    file and `prof2.match_1` in another. The matcher's patterns and arguments are still compared."""
    return AUX_RE.sub(lambda m: "<aux." + m.group(1) + ">", " ".join(text.split()))


def cmd_copies_compare(work):
    problems, ndecl = [], 0
    lib_out = os.path.join(work, "Library.out")
    if not os.path.exists(lib_out):
        print("COPY FAIL: no library output " + lib_out)
        return 1
    lib_msgs = messages(open(lib_out, encoding="utf-8").read())
    lib = {}
    for line in open(os.path.join(work, "Library.decls"), encoding="utf-8"):
        ln, name = line.rstrip("\n").split("\t")
        lib[name] = lib_msgs.get(int(ln), [])
    for aid, _ in snippet_files():
        out_p = os.path.join(work, aid + ".out")
        if not os.path.exists(out_p):
            problems.append(f"{aid}: no snippet output")
            continue
        msgs = messages(open(out_p, encoding="utf-8").read())
        for line in open(os.path.join(work, aid + ".decls"), encoding="utf-8"):
            ln, kind, name = line.rstrip("\n").split("\t")
            ndecl += 1
            s = msgs.get(int(ln), [])
            l = lib.get(name, [])
            if not s or s[0][0] != "info":
                problems.append(f"{aid}: {name}: the snippet did not print it ({s[0][1][:80] if s else 'no output'})")
            elif not l or l[0][0] != "info":
                problems.append(f"{aid}: {name}: not a declaration of the library ({l[0][1][:80] if l else 'no output'})")
            elif normal(s[0][1]) != normal(l[0][1]):
                a, b = normal(s[0][1]), normal(l[0][1])
                k = next((i for i in range(min(len(a), len(b))) if a[i] != b[i]), min(len(a), len(b)))
                problems.append(f"{aid}: {name}: {kind} differs from the library at char {k}:"
                                f" snippet ...{a[max(0, k - 40):k + 60]}... library ...{b[max(0, k - 40):k + 60]}...")
    for p in problems:
        print("COPY FAIL: " + p)
    print(f"copies: {ndecl} declarations compared, {len(problems)} problem(s)")
    return 1 if problems else 0


# --- negative controls: the expected failing blocks and the expected reason of each ---------------

CONTROLS_TSV = "tools/controls.tsv"
MARK_RE = re.compile(r"^-- CONTROL (\S+)")
ERR_RE = re.compile(r"^(?:[^\s:]+|[A-Za-z]:[^\s:]+):(\d+):\d+: error(?:\([^)]*\))?: ?(.*)$")
REASONS = [
    ("unsolved-goals", r"^unsolved goals"),
    ("app-type-mismatch", r"^[Aa]pplication type mismatch"),
    ("type-mismatch", r"^[Tt]ype mismatch"),
    ("omega", r"^omega could not prove the goal"),
    ("decide", r"^(Tactic `decide`|decide failed)"),
    ("linarith", r"^linarith failed"),
    ("simp-no-progress", r"^`?simp`? made no progress"),
    ("rfl", r"^The rfl tactic failed"),
    ("failed", r"^failed$"),
]


def reason(msg):
    for key, rx in REASONS:
        if re.search(rx, msg):
            return key
    m = re.match(r"^Tactic `([^`]+)` (failed|proved that the proposition)", msg)
    if m:
        return "tactic-" + m.group(1)
    return "other:" + msg[:50]


def control_blocks(ctl_path, out_text):
    """[(label, declaration, sorted reasons)] per marker block, in file order."""
    lines = read(ctl_path).splitlines()
    marks = [(i + 1, MARK_RE.match(l).group(1)) for i, l in enumerate(lines) if MARK_RE.match(l)]
    blocks = []
    for k, (ln, label) in enumerate(marks):
        end = marks[k + 1][0] if k + 1 < len(marks) else len(lines) + 1
        decl = next((m.group(2) for l in lines[ln:end - 1] for m in [DECL_RE.match(l)] if m and m.group(2)), "")
        rs = set()
        for o in out_text.splitlines():
            m = ERR_RE.match(o)
            if m and ln <= int(m.group(1)) < end:
                rs.add(reason(m.group(2)))
        blocks.append((label, decl, ",".join(sorted(rs))))
    return blocks


def expected_controls():
    """id -> [(label, declaration, reason, claim)] from tools/controls.tsv."""
    exp = {}
    for line in read(CONTROLS_TSV).splitlines()[1:]:
        if line.strip():
            cols = line.split("\t")
            aid, label, decl, why = cols[:4]
            claim = cols[4] if len(cols) > 4 else ""
            exp.setdefault(aid, []).append((label, decl, why, claim))
    return exp


def cmd_control(aid, ctl_path, out_path):
    """Print OK, or the first mismatch between the control's blocks and tools/controls.tsv."""
    got = control_blocks(ctl_path, open(out_path, encoding="utf-8", errors="replace").read())
    want = expected_controls().get(aid, [])
    if [b[0] for b in got] != [w[0] for w in want]:
        print(f"BLOCKS file=[{' '.join(b[0] for b in got)}] expected=[{' '.join(w[0] for w in want)}]")
        return 1
    for (label, decl, rs), (_, wdecl, wrs, *_) in zip(got, want):
        if decl != wdecl:
            print(f"BLOCK {label} declares {decl or '(nothing)'}, expected {wdecl}")
            return 1
        if rs != wrs:
            print(f"BLOCK {label} fails with [{rs or 'no error'}], expected [{wrs}]")
            return 1
    print("OK")
    return 0


def cmd_controls_record(work):
    """Write tools/controls.tsv from the control outputs in <workdir> (<id>.ctl.out): run it only when
    a control is added or changed on purpose, then review the diff of the file."""
    rows = ["id\tblock\tdeclaration\treason\tclaim"]
    args = arguments()
    for aid in sorted(args):
        ctl = f"{args[aid][0]}/controls/{aid}_control.lean"
        outp = os.path.join(work, aid + ".ctl.out")
        if os.path.exists(os.path.join(ROOT, ctl)) and os.path.exists(outp):
            text = read(ctl)
            for label, decl, rs in control_blocks(ctl, open(outp, encoding="utf-8", errors="replace").read()):
                rows.append(f"{aid}\t{label}\t{decl}\t{rs}\t{derived_claim(marker_text(text, label))}")
    with open(os.path.join(ROOT, CONTROLS_TSV), "w", encoding="utf-8") as f:
        f.write("\n".join(rows) + "\n")
    print(f"{len(rows) - 1} control blocks written to {CONTROLS_TSV}")
    return 0


# --- what a control claims: proof use only, or necessity resting on a named model (ADR 0001 rule 2) -

CLAIM_ID = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
# A name in prose counts as a declaration name only if it looks like one: an underscore or an inner
# capital (`constant_model`, `seqWeak`); a plain word (`permissible`) never does.
DECL_LIKE = re.compile(r"_|[a-z][A-Z]")
MODEL_PATTERNS = [
    re.compile(rf"^({CLAIM_ID}): (?:claim|add (?:a|the) premise the (?:counter)?model violates)"),
    re.compile(rf"({CLAIM_ID})(?:, (A\d{{4}}),)? is a (?:counter)?model\b"),
    re.compile(rf"\bmodel of ({CLAIM_ID})(?:, (A\d{{4}}))?"),
    re.compile(rf"\bcountermodel[:,] ({CLAIM_ID})"),
    re.compile(rf"\(({CLAIM_ID}), (A\d{{4}})\)"),
    re.compile(rf"\(({CLAIM_ID}): "),
    re.compile(rf"\(({CLAIM_ID})\)\s*$"),
]
TOP_DECL_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected)\s+)*"
                         r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|example|axiom|opaque)"
                         r"\b\s*([^\s(:{\[]+)?")
MODEL_WORDS = re.compile(r"\b(?:counter)?models?\b|\bnecess(?:ary|ity)\b", re.I)
CLAIM_RE = re.compile(rf"^(?:proof-only|model:({CLAIM_ID})(?:@(A\d{{4}}))?)$")


def marker_text(ctl_text, label):
    """The text of the `-- CONTROL <label>` marker after the label, or None."""
    for line in ctl_text.splitlines():
        m = MARK_RE.match(line)
        if m and m.group(1) == label:
            return line[m.end():].strip()
    return None


def marker_model(text):
    """(declaration, other id or '') of the model a marker names, or None."""
    for rx in MODEL_PATTERNS:
        for m in rx.finditer(text):
            name = m.group(1)
            if DECL_LIKE.search(name.split(".")[-1]):
                return name, (m.group(2) or "") if rx.groups > 1 else ""
    return None


def marker_claims_model(text):
    """True if the marker's prose (quoted premise names and declaration names removed) speaks of a
    model, a countermodel or necessity: the block then claims more than proof use."""
    prose = re.sub(r'"[^"]*"', " ", text)
    prose = " ".join(w for w in prose.split() if "_" not in w)
    return bool(MODEL_WORDS.search(prose))


def derived_claim(text):
    found = marker_model(text or "")
    if not found:
        return "proof-only"
    return "model:" + found[0] + ("@" + found[1] if found[1] else "")


def file_short_names(path):
    """Short and full names declared in a Lean file (empty if the file does not exist)."""
    if not os.path.exists(os.path.join(ROOT, path)):
        return set()
    names = set()
    for _, full in declarations(read(path)):
        names.add(full)
        names.add(full.split(".")[-1])
    return names


def theorem_conclusion(text, name):
    """The statement after the last top-level `:` of declaration `name` (comments removed), with
    whitespace normalised, or None."""
    text = strip_comments(text)
    m = re.search(r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected)\s+)*"
                  r"(?:theorem|lemma|def|abbrev)\s+" + re.escape(name) + r"(?=[\s(:{\[])", text, re.M)
    if not m:
        return None
    s, depth, last = text[m.end():], 0, None
    for i, ch in enumerate(s):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif depth == 0 and s.startswith(":=", i):
            return " ".join(s[last + 1:i].split()) if last is not None else None
        elif depth == 0 and ch == ":":
            last = i
    return None


def split_top(text, sep):
    parts, depth, cur, i = [], 0, "", 0
    while i < len(text):
        ch = text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if depth == 0 and text.startswith(sep, i):
            parts.append(cur)
            cur, i = "", i + len(sep)
            continue
        cur += ch
        i += 1
    return parts + [cur]


def property_heads(concl):
    """The properties a conclusion states: per top-level conjunct, its head symbol, with `Not` and
    outer parentheses removed; for an equation, the head of its left side (`deg D 1 = D` -> deg)."""
    heads = set()
    for part in split_top(concl, "/\\"):
        p = part.strip()
        while True:
            if p.startswith("(") and p.endswith(")") and len(split_top(p[1:-1], ")")) == 1:
                p = p[1:-1].strip()
            elif re.match(r"^(?:Not\b|\u00ac)", p):
                p = re.sub(r"^(?:Not\b|\u00ac)\s*", "", p)
            else:
                break
        p = split_top(p, "=")[0].strip()
        while p.startswith("(") and p.endswith(")"):
            p = p[1:-1].strip()
        m = re.match(r"^(forall|exists|\u2200|\u2203|" + IDENT + ")", p)
        if m:
            heads.add(m.group(1))
    return heads


def same_property(twin, block, marker):
    """True if a twin's conclusion states the property of its block's conclusion: the same text, or
    a shared head (`IIA ...` and `IIA ...`, with `Not`, conjunctions and equations looked through).
    A block whose marker says it replaces an object (`replace X by Y`) states the same property of
    another object: there the two conclusions may differ in exactly one name."""
    if twin == block or property_heads(twin) & property_heads(block):
        return True
    if re.search(r"\breplace\b", marker):
        a, b = re.findall(IDENT + "|\\S", twin), re.findall(IDENT + "|\\S", block)
        return len(a) == len(b) and sum(x != y for x, y in zip(a, b)) == 1
    return False


def claim_problems(aid, topic, label, decl, claim):
    """Problems of one control block's claim column (ADR 0001 rule 2)."""
    ctl = f"{topic}/controls/{aid}_control.lean"
    snip = snippet_path(topic, aid)
    text = read(ctl) if os.path.exists(os.path.join(ROOT, ctl)) else ""
    marker = marker_text(text, label)
    where = f"{aid} {label}"
    m = CLAIM_RE.match(claim)
    if not m:
        return [f"{where}: claim `{claim}` is neither proof-only nor model:<declaration>"]
    out = []
    if marker is None:
        return [f"{where}: no `-- CONTROL {label}` marker in {ctl}"]
    if m.group(1):
        name, other = m.group(1), m.group(2)
        if other:
            otopic = arguments().get(other, (None,))[0]
            names = file_short_names(snippet_path(otopic, other)) if otopic else set()
        else:
            names = file_short_names(snip) | file_short_names(ctl)
        if name not in names:
            out.append(f"{where}: model `{name}` is declared in neither the snippet nor the control"
                       + (f" of {other}" if other else ""))
        if name not in marker:
            out.append(f"{where}: claim names model `{name}`, the marker does not")
    elif marker_claims_model(marker):
        out.append(f"{where}: the marker claims a model or necessity, the claim column says proof-only"
                   f" (name the model declaration, or reword the marker): {marker}")
    # the block ends with its control declaration: its last top-level declaration is named and is
    # the manifest declaration or a `..._control` one; nothing (no `example`) follows it, so an
    # error the manifest expects cannot come from a declaration added after the control
    lines = text.splitlines()
    start = next((k for k, l in enumerate(lines) if MARK_RE.match(l) and MARK_RE.match(l).group(1) == label), None)
    if start is not None:
        end = next((k for k in range(start + 1, len(lines)) if MARK_RE.match(lines[k])), len(lines))
        tops = [TOP_DECL_RE.match(lines[k]) for k in range(start + 1, end)]
        tops = [(m.group(1), m.group(2) or "") for m in tops if m]
        last_kind, last_name = tops[-1] if tops else ("", "")
        if (not tops or last_kind == "example" or not last_name
                or not (last_name == decl or "control" in last_name.split(".")[-1])):
            out.append(f"{where}: block does not end with its control declaration (declarations: "
                       f"{', '.join((k + ' ' + n).strip() for k, n in tops) or 'none'})")
    # twin rule: the twin `X_twin` of block `X_control` must state the same property
    if decl.endswith("_control"):
        twin = decl[:-len("_control")] + "_twin"
        tc, cc = theorem_conclusion(text, twin), theorem_conclusion(text, decl)
        if tc is not None and cc is not None and not same_property(tc, cc, marker):
            out.append(f"{where}: twin `{twin}` proves {sorted(property_heads(tc))}, the block asserts"
                       f" {sorted(property_heads(cc))}: a twin must state the property of its block")
    return out


def cmd_control_claims():
    """Check the claim column of tools/controls.tsv; print the count per class."""
    args, problems, counts = arguments(), [], {"proof-only": 0, "model": 0}
    for aid, blocks in sorted(expected_controls().items()):
        if aid not in args:
            problems.append(f"{aid}: in {CONTROLS_TSV}, not an argument of ids.tsv")
            continue
        for label, decl, _, claim in blocks:
            counts["model" if claim.startswith("model:") else "proof-only"] += 1
            problems += claim_problems(aid, args[aid][0], label, decl, claim)
    for p in problems:
        print("CONTROL-CLAIM FAIL: " + p)
    print(f"control claims: {counts['proof-only']} blocks proof-only (the published proof depends"
          f" on what the block changes), {counts['model']} blocks model:<declaration> (a named model or countermodel)")
    return 1 if problems else 0


def main(argv):
    if len(argv) >= 2 and argv[1] == "rows":
        return cmd_rows()
    if len(argv) == 2 and argv[1] == "coverage":
        return cmd_coverage()
    if len(argv) == 3 and argv[1] == "copies-prepare":
        return cmd_copies_prepare(argv[2])
    if len(argv) == 3 and argv[1] == "copies-compare":
        return cmd_copies_compare(argv[2])
    if len(argv) == 5 and argv[1] == "lean-text":
        return cmd_lean_text(argv[2], argv[3], argv[4])
    if len(argv) == 5 and argv[1] == "control":
        return cmd_control(argv[2], argv[3], argv[4])
    if len(argv) == 2 and argv[1] == "control-claims":
        return cmd_control_claims()
    if len(argv) == 3 and argv[1] == "controls-record":
        return cmd_controls_record(argv[2])
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
