#!/usr/bin/env python3
"""steps.py - whose step it is, when a conclusion does not follow.

INVALID says that some premises can hold while a conclusion does not. It does not say who passes from those premises
to that conclusion. tools/steps.tsv says it, one line per INVALID theorem, written by hand after reading the passage
(rule 3.4 of docs/METHOD.md, docs/adr/0009-whose-step.md). This tool checks the form of the lines, never the reading.
Standard library only, no network.

    python3 tools/steps.py [ROOT]            the check (run by verify.sh); exit 1 on a problem
    python3 tools/steps.py --write [ROOT]    write docs/STEPS.md and docs/STEPS.it.md again from the table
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
and against tools/ablation.tsv, tools/ablation-report.tsv and tools/premises.tsv:
    BAD REPAIR                       not a VALID theorem of the row, or not a premise the report has for it
    REPAIR RESTATES THE CONCLUSION   the added premise and the conclusion are the same text
    TEXT STATES IT                   the step is `text`, and the record of the added premise says that the same source
                                     states it
and STALE: docs/STEPS.md or its twin is not what the table gives.
A theorem is known as INVALID by a word in its comment: one whose comment has neither word is not asked for a line.
With no tools/steps.tsv there is nothing to do.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import claims  # noqa: E402
import ids  # noqa: E402
import sources  # noqa: E402
import topics as config  # noqa: E402

STEPS = "tools/steps.tsv"
HEADER = ["id", "theorem", "whose", "source", "passage", "step_en", "step_it", "note_en", "note_it", "repair"]
TEXT, POINTED, OURS = VALUES = ("text", "pointed", "ours")
PAGES = {"en": "docs/STEPS.md", "it": "docs/STEPS.it.md"}
LONGEST = 240
NUMBER = {2: ("two", "due"), 3: ("three", "tre"), 4: ("four", "quattro")}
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


def statement(text, name):
    """({premise: its type}, conclusion) of a theorem, as text with single spaces; ({}, "") when it is not found"""
    code = claims.strip_comments(text)
    m = re.search(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected)\s+)*(?:theorem|lemma)\s+(?:[\w']+\.)*%s(?![\w'.])" % re.escape(name),
                  code, re.M)
    premises, depth, start = {}, 0, None
    for i in range(m.end() if m else len(code), len(code)):
        c = code[i]
        if depth == 0 and code.startswith(":=", i):
            return (premises, " ".join(code[start:i].split())) if start else ({}, "")
        if depth == 0 and c == ":" and start is None:
            start = i + 1
        if c in "([{":
            opened, depth = i + 1 if depth == 0 else opened, depth + 1
        elif c in ")]}":
            depth -= 1
            if depth == 0 and start is None:
                names, colon, said = code[opened:i].partition(":")
                premises.update({n: " ".join(said.split()) for n in names.split()} if colon else {})
    return {}, ""


class Evidence:
    """what Lean and the records of the premises say of the theorems that a step names as a repair"""
    def __init__(self, root):
        def lines(rel):
            return [r for _, r in sources.table(root, rel) if r] if os.path.exists(os.path.join(root, rel)) else []
        self.valid = {(r["id"], r["theorem"]) for r in lines("tools/ablation.tsv") if r["verdict"] == "VALID"}
        self.words = {}
        for r in lines("tools/ablation-report.tsv"):
            self.words.setdefault((r["id"], r["theorem"]), {})[r["premise"]] = r["word"]
        self.premises = {(r["id"], r["theorem"], r["premise"]): r for r in lines(sources.PREMISES)}


def repairs(r, evidence):
    """([(theorem, [added premise])], problems) of the column `repair`"""
    out, problems = [], []
    for part in r["repair"].split(";") if r["repair"] != "-" else []:
        name, _, added = part.strip().partition(":")
        added = added.split("+")
        full = [t for aid, t in evidence.valid if aid == r["id"] and name in (t, t.split(".")[-1])]
        words = evidence.words.get((r["id"], full[0]), {}) if len(full) == 1 else {}
        if len(full) != 1:
            problems.append(f"BAD REPAIR: {name or part!r} is not listed VALID for {r['id']} in tools/ablation.tsv")
        elif not all(p in words and re.fullmatch(r"[\w']+", p) for p in added):
            problems.append(f"BAD REPAIR: {'+'.join(added) or 'no premise'}: tools/ablation-report.tsv has other premises for {name}")
        else:
            out.append((full[0], added))
    return out, problems


def repair_problems(r, evidence, text):
    found, problems = repairs(r, evidence)
    yield from problems
    for theorem, added in found:
        premises, conclusion = statement(text, theorem.split(".")[-1])
        for p in added:
            if conclusion and premises.get(p) == conclusion:
                yield f"REPAIR RESTATES THE CONCLUSION: {p} of {theorem.split('.')[-1]}"
            record = evidence.premises.get((r["id"], theorem, p))
            if r["whose"] == TEXT and record and record["status"] == sources.STATED and r["source"] in record["sources"].split(","):
                yield f"TEXT STATES IT: {r['source']} states {p}, says {sources.PREMISES}, and the step is `{TEXT}`"


def together(names, lang):
    """`a`, `b` and `c`"""
    return ", ".join(names[:-1]) + {"en": " and ", "it": " e "}[lang] + names[-1] if len(names) > 1 else names[0]


def repair_text(r, evidence, lang):
    """for each repair of a step the sentences on it, with the words of the report as they are"""
    en, out = lang == "en", []
    for theorem, added in repairs(r, evidence)[0]:
        words, named = evidence.words[(r["id"], theorem)], []
        for p in added:
            record = evidence.premises.get((r["id"], theorem, p))
            status = record and (record["status"] if en else sources.STATUS_IT[record["status"]])
            named.append(f"`{p}` ({status})" if status else f"`{p}`")
        name, one = theorem.split(".")[-1], len(added) == 1
        said = ", ".join(f"`{p}` {words[p]}" for p in added)
        others = [f"`{p}`" for p, word in words.items() if word == "NEEDED" and p not in added]
        if en:
            text = f"Follows in `{name}` once {together(named, lang)} {'is' if one else 'are'} added. The report says: {said}"
            text += f"; all the premises {words['(all together)']}." if "(all together)" in words else "."
            if others:
                text += f" {together(others, lang)} {'is' if len(others) == 1 else 'are'} NEEDED too: " + \
                    (f"`{added[0]}` alone does" if one else f"those {NUMBER.get(len(added), (len(added),))[0]} alone do") + " not give the conclusion."
        else:
            text = f"Segue in `{name}` una volta aggiunt{'a' if one else 'e'} {together(named, lang)}. Il rapporto dice: {said}"
            text += f"; tutte le premesse {words['(all together)']}." if "(all together)" in words else "."
            if others:
                text += f" Anche {together(others, lang)} {chr(232) if len(others) == 1 else 'sono'} NEEDED: " + \
                    (f"`{added[0]}` da sola non d{chr(224)}" if one else f"da sole quelle {NUMBER.get(len(added), (0, len(added)))[1]} non danno") + " la conclusione."
        out.append(text)
    return out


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
    if source in not_read:
        yield f"NOT READ: {source}, says {sources.SOURCES}"
    if r["whose"] == TEXT:
        if (r["note_en"], r["note_it"]) == ("-", "-"):
            yield "NO NOTE: `text` needs the reading on which the passage takes the step"
    yield from sentence_problems(r)


def check(root, known):
    """(records, problems)"""
    records, problems = read_steps(root)
    if problems:  # a line that cannot be read would be reported again as a row with no line
        return records, problems
    register, not_read = sources.Register(root), unread(root)
    pages = {topic: claims.read(pair[0]) for topic, pair in claims.TABLE_PAGES.items()}
    seen, evidence = {}, Evidence(root)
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
        problems += [at + p for p in repair_problems(r, evidence, claims.read(claims.snippet_path(topic, r["id"])))]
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


SHOWN = {"en": {TEXT: "IN THE TEXT", POINTED: "POINTED OUT BY THE TEXT", OURS: "A FORM OF OURS"},
         "it": {TEXT: "NEL TESTO", POINTED: "SEGNALATO DAL TESTO", OURS: "UNA FORMA NOSTRA"}}
OPENING = {"en": """**English** | [Italiano](STEPS.it.md)

<!-- generated by tools/steps.py from tools/steps.tsv: change the table, then run --write -->

# Whose step it is, when a conclusion does not follow

The arguments of this repository are written as premises and a conclusion, and a program, Lean, checks whether the
conclusion follows. INVALID is the word for one result: the premises can all hold while the conclusion does not. It does
not say that the conclusion is false. It does not say who passes from those premises to that conclusion, or whether
anyone does.

This page says whose step it is, for {done} of the {total} INVALID results of this repository.{rest}

The answers are declared by us after reading the passage. A program checks their form, not the reading. There are three:

- {text}. In the passages read, the text draws this conclusion from these premises and states no other premise for it.
  This says nothing against the conclusion, and the author may hold a premise that those passages do not state.
- {pointed}. The text itself says that these premises do not give the conclusion. INVALID agrees with the
  text: it is not a finding about its author.
- {ours}. No text read here states the step in this form. We wrote it: a shorter form, one reading among
  several, or a common form for which no text is named. INVALID concerns the form, and does not say that nobody holds it.

On this page: {counts}.
""", "it": """[English](STEPS.md) | **Italiano**

<!-- generated by tools/steps.py from tools/steps.tsv: change the table, then run --write -->

# Di chi \u00e8 il passo, quando una conclusione non segue

Gli argomenti di questo repository sono scritti come premesse e una conclusione, e un programma, Lean, verifica se la
conclusione segue. INVALID \u00e8 la parola per uno degli esiti: le premesse possono valere tutte mentre la conclusione no. Non
dice che la conclusione sia falsa. Non dice chi passa da quelle premesse a quella conclusione, n\u00e9 se qualcuno lo fa.

Questa pagina dice di chi \u00e8 il passo, per {done} dei {total} risultati INVALID di questo repository.{rest}

Le risposte sono dichiarate da noi dopo aver letto il brano. Un programma ne controlla la forma, non la lettura. Sono tre:

- {text}. Nei brani letti il testo trae questa conclusione da queste premesse e non ne dichiara altre. Questo non dice
  nulla contro la conclusione, e l'autore pu\u00f2 sostenere una premessa che quei brani non dichiarano.
- {pointed}. \u00c8 il testo stesso a dire che queste premesse non danno la conclusione. INVALID concorda con il
  testo: non \u00e8 un rilievo sul suo autore.
- {ours}. Nessun testo letto qui enuncia il passo in questa forma. L'abbiamo scritta noi: una forma pi\u00f9 breve,
  una lettura fra pi\u00f9 d'una, o una forma comune per cui non \u00e8 nominato alcun testo. INVALID riguarda la forma, e non
  dice che nessuno la sostenga.

In questa pagina: {counts}.
"""}
REST = {"en": " The others are listed at the end, with no answer yet.", "it": " Gli altri sono elencati in fondo, ancora senza risposta."}
FOLLOWS = {"en": "\"Follows in\" names another result about the same argument, in which the conclusion follows once a premise is added. The names in\n"
                 "code type are those of the Lean files; this page does not put them in words yet. The words in\n"
                 "capitals after it are those of [a report that Lean writes](PREMISES.md):\n",
           "it": "\"Segue in\" indica un altro risultato sullo stesso argomento, in cui la conclusione segue una volta aggiunta una premessa. I\n"
                 "nomi in carattere di codice sono quelli dei file Lean; questa pagina non li spiega ancora a parole. Le\n"
                 "parole in maiuscolo che lo accompagnano sono quelle di [un rapporto scritto da Lean](PREMISES.it.md):\n"}
WORDS = {"en": {"NEEDED": "without this premise the others do not give the conclusion", "IDLE": "the others give the conclusion without it",
                "TOGETHER": "all the premises can hold at once", "UNKNOWN": "the search found no answer",
                "OUT OF REACH": "the search cannot ask the question"},
         "it": {"NEEDED": "senza questa premessa le altre non danno la conclusione", "IDLE": "le altre danno la conclusione anche senza di essa",
                "TOGETHER": "tutte le premesse possono valere insieme", "UNKNOWN": "la ricerca non ha trovato una risposta",
                "OUT OF REACH": "la ricerca non sa porre la domanda"}}
LAST = {"en": "## No answer yet", "it": "## Ancora senza risposta"}


def titles(lang):
    """{topic: the title of its page, up to the first dash}"""
    out = {}
    for topic, pair in claims.TABLE_PAGES.items():
        m = re.search(r"^# (.+)$", claims.read(pair[lang == "it"]), re.M)
        out[topic] = m.group(1).split(" - ")[0].strip() if m else topic
    return out


def cited(r, authors):
    """the text and the passage of a step, as the page shows them"""
    if not ids.ID_RE.match(r["source"]):
        return f"[{r['passage']}]({r['source']})"
    author = authors.get(r["source"], "")
    return (f"{author}, " if author and not r["passage"].startswith(author) else "") + f"{r['passage']} ({r['source']})"


def page(root, known, records, evidence, lang):
    counted, named = count(known, records), titles(lang)
    done, total = (sum(c[i] for c in counted) for i in (1, 2))
    shown = SHOWN[lang]
    counts = ", ".join(f"{shown[v]} {sum(r['whose'] == v for r in records)}" for v in VALUES)
    authors = {r["id"]: r["author"] for _, r in sources.table(root, sources.SOURCES) if r} \
        if os.path.exists(os.path.join(root, sources.SOURCES)) else {}
    body, used = [], set()
    for topic in claims.TOPICS:
        entries = [r for r in records if known[r["id"]][0] == topic]
        if entries:
            body += [f"## {named[topic]}", ""]
        for r in entries:
            for theorem, added in repairs(r, evidence)[0]:
                words = evidence.words[(r["id"], theorem)]
                used |= {words[p] for p in added} | {words.get("(all together)")} | ({"NEEDED"} & set(words.values()))
            link = os.path.relpath(claims.TABLE_PAGES[topic][lang == "it"], "docs").replace(os.sep, "/")
            value = shown[r["whose"]] + (f": {cited(r, authors)}." if r["whose"] != OURS else ".")
            parts = [f"**[{r['id']}]({link})** `{r['full'].split('.')[-1]}`.", r["step_" + lang], value, r["note_" + lang]]
            follows = [f"- {said}" for said in repair_text(r, evidence, lang)]
            body += [" ".join(p for p in parts if p != "-"), "", *follows, *([""] if follows else [])]
    if any(c[3] for c in counted):
        body += [LAST[lang], ""]
        body += [f"- {named[topic]}, {len(rest)}: " + "; ".join(f"{', '.join(i)} `{name.split('.')[-1]}`" for i, name in rest)
                 for topic, _, _, rest in counted if rest]
    words = [f"- {w}: {said}." for w, said in WORDS[lang].items() if w in used]
    text = OPENING[lang].format(done=done, total=total, rest=REST[lang] if done < total else "", counts=counts,
                                **{v: shown[v] for v in VALUES})
    return "\n".join([text, *([FOLLOWS[lang], *words, ""] if words else []), *body]).rstrip("\n") + "\n"


def report(root):
    known = rows()
    counted = count(known, check(root, known)[0] if os.path.exists(os.path.join(root, STEPS)) else [])
    for topic, done, total, rest in counted:
        if total:
            print(f"{topic}: {done} of {total} theorems whose comment says INVALID have a line")
        for ids, name in rest:
            print(f"  {', '.join(ids)} {name.split('.')[-1]}")
    print(f"all: {sum(c[1] for c in counted)} of {sum(c[2] for c in counted)}")


def main(argv):
    args = [a for a in argv if a not in ("report", "--write")]
    root = os.path.abspath(args[0]) if args else config.find_root()
    try:
        claims.configure(root)
        if "report" in argv:
            report(root)
            return 0
        if not os.path.exists(os.path.join(root, STEPS)):
            print(f"steps: no {STEPS}, nothing to do")
            return 0
        known = rows()
        records, problems = check(root, known)
        command = os.path.relpath(os.path.abspath(__file__), root).replace(os.sep, "/")  # under .lake/ in another repository
        command = "tools/steps.py" if command.startswith("..") else command
        made = {} if problems else {rel: page(root, known, records, Evidence(root), lang) for lang, rel in PAGES.items()}
        for rel, text in made.items():
            path = os.path.join(root, rel)
            if "--write" in argv:
                os.makedirs(os.path.dirname(path), exist_ok=True)
                with open(path, "w", encoding="utf-8", newline="\n") as fh:
                    fh.write(text)
            elif not os.path.exists(path) or claims.read(rel) != text:
                problems.append(f"{rel}: STALE, run python3 {command} --write")
    except config.ConfigError as e:
        print(f"steps: {e}")
        return 1
    print("\n".join(problems + [f"steps: {len(records)} step(s), {len(problems)} problem(s)"]))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
