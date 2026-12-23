#!/usr/bin/env python3
"""The topics of a repository, read from `topics.tsv` and `repo.tsv` at its root.

    python3 tools/topics.py check          the folders, the pages, the library and ids.tsv agree
    python3 tools/topics.py list           the topics, one per line, in the order of the file
    python3 tools/topics.py get TOPIC FIELD
    python3 tools/topics.py repo KEY

No other tool names a topic. `topics.tsv` has one row per topic, in the order in which verify.sh
prints them:

    topic        folder at the root; the first part of the paths in ids.tsv
    lean         library folder, `Proofs/Classics`; its first part is the library (`import Proofs`)
    page_en      page with the table of the arguments; page_it is its Italian twin
    heading      title of the section in the output of verify.sh, or `-` for none
    noun         "TOTAL 59 <noun>: snippets OK ..."
    table        `positions`: the table needs a Theorems column, and the header `Verdict:` of a
                 snippet equals the verdict cell; `standard`: it names the same verdict keywords
    laws         page of legal systems (tools/laws_check.py), or `-`
    pairs        `yes`: a paired thesis and published answer meets depth criterion 3
    calibration  `agree`: depth criterion 4 reads the `agree` column; `section`: the page section
    quotes       `yes`: tools/quotes.py covers the topic
    sources      `yes`: tools/sources.py covers the topic
    map          optional, the last one: `<topic>/map.tsv` when the topic has a map (tools/map.py), or `-`;
                 a file without this column has no map

`repo.tsv` has one `key<TAB>value` per line:

    name         name of the repository
    url          its public address
    id_floor     ids.py allocates new ids from this number up
    elsewhere    register of the ids that live in another repository, or `-`
    example_source   optional: the source of the first question on docs/SOURCES.md

The root is the current directory when it holds `topics.tsv`, else the parent of this file: a
repository that uses the engine as a Lake dependency runs the tools from its own root. TOLLENS_ROOT
names another one. Standard library only.
"""
import os
import sys

FIELDS = ["topic", "lean", "page_en", "page_it", "heading", "noun", "table", "laws", "pairs",
          "calibration", "quotes", "sources"]
OPTIONAL = "map"  # a repository written for an engine without it keeps working
ALLOWED = {"table": {"positions", "standard"}, "pairs": {"yes", "no"},
           "calibration": {"agree", "section"}, "quotes": {"yes", "no"}, "sources": {"yes", "no"}}
REPO_KEYS = ["name", "url", "id_floor", "elsewhere"]
REPO_OPTIONAL = ["example_source"]
CORE = "Core"


class ConfigError(Exception):
    """A configuration file that cannot be read."""


def find_root():
    """The repository whose topics are checked; not necessarily the one that holds this file."""
    named = os.environ.get("TOLLENS_ROOT")
    if named:
        return os.path.abspath(named)
    if os.path.isfile("topics.tsv"):
        return os.path.abspath(".")
    return os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def _lines(root, name):
    path = os.path.join(root, name)
    try:
        with open(path, encoding="utf-8") as f:
            return [(n, line.rstrip("\r\n")) for n, line in enumerate(f, 1) if line.strip()]
    except OSError as e:
        raise ConfigError(f"{name}: {e.strerror}") from e


def load(root=None):
    """The rows of topics.tsv, one dict per topic, in order."""
    lines = _lines(root or find_root(), "topics.tsv")
    fields = lines[0][1].split("\t") if lines else []
    if fields not in (FIELDS, FIELDS + [OPTIONAL]):
        raise ConfigError("topics.tsv:1: the header is not " + " ".join(FIELDS) + f" (and then `{OPTIONAL}`, or nothing)")
    rows, seen = [], set()
    for n, line in lines[1:]:
        cells = line.split("\t")
        if len(cells) != len(fields) or not all(c.strip() for c in cells):
            raise ConfigError(f"topics.tsv:{n}: {len(fields)} non-empty fields expected")
        row = {OPTIONAL: "-", **dict(zip(fields, cells))}
        for field, allowed in ALLOWED.items():
            if row[field] not in allowed:
                raise ConfigError(f"topics.tsv:{n}: {field} is `{row[field]}`, not one of "
                                  + ", ".join(sorted(allowed)))
        if row["topic"] in seen:
            raise ConfigError(f"topics.tsv:{n}: topic {row['topic']} is declared twice")
        seen.add(row["topic"])
        rows.append(row)
    if not rows:
        raise ConfigError("topics.tsv: no topic")
    return rows


def repo(root=None):
    """The keys of repo.tsv; `id_floor` is an int, `elsewhere` is None when it is `-`."""
    out = {}
    for n, line in _lines(root or find_root(), "repo.tsv"):
        key, sep, value = line.partition("\t")
        if not sep or key not in REPO_KEYS + REPO_OPTIONAL or key in out or not value.strip():
            raise ConfigError(f"repo.tsv:{n}: one of {', '.join(REPO_KEYS)}, once, with a value")
        out[key] = value
    missing = [k for k in REPO_KEYS if k not in out]
    if missing:
        raise ConfigError("repo.tsv: missing " + ", ".join(missing))
    if not out["id_floor"].isdigit():
        raise ConfigError("repo.tsv: id_floor is not a number")
    out["id_floor"] = int(out["id_floor"])
    out.setdefault("example_source", None)
    if out["elsewhere"] == "-":
        out["elsewhere"] = None
    return out


def names(root=None):
    return [r["topic"] for r in load(root)]


def covered(field, root=None):
    """The topics whose `quotes` or `sources` is `yes`."""
    return [r["topic"] for r in load(root) if r[field] == "yes"]


def library(root=None):
    """The library of the repository: `Proofs` for `Proofs/Classics`."""
    return load(root)[0]["lean"].split("/")[0]


def check(root):
    """Problems, one string each."""
    problems = []
    rows = load(root)
    conf = repo(root)
    declared = {r["topic"] for r in rows}
    for name in sorted(os.listdir(root)):
        for sub in ("snippets", "controls"):
            if name not in declared and os.path.isdir(os.path.join(root, name, sub)):
                problems.append(f"{name}/ has {sub}/ and no row in topics.tsv")
    for r in rows:
        t = r["topic"]
        for sub in (t, t + "/snippets", t + "/controls", r["lean"]):
            if not os.path.isdir(os.path.join(root, sub)):
                problems.append(f"{t}: no folder {sub}/")
        if r["map"] not in ("-", t + "/map.tsv"):
            problems.append(f"{t}: map is `{r['map']}`, not `-` or `{t}/map.tsv`")
        elif r["map"] != "-" and not os.path.isfile(os.path.join(root, r["map"])):
            problems.append(f"{t}: no file {r['map']}")
        pages = [r["page_en"], r["page_it"]] + ([r["laws"]] if r["laws"] != "-" else [])
        for page in pages:
            if not os.path.isfile(os.path.join(root, page)):
                problems.append(f"{t}: no page {page}")
    libraries = sorted({r["lean"].split("/")[0] for r in rows})
    if len(libraries) != 1:
        problems.append("topics.tsv names more than one library: " + ", ".join(libraries))
    known = {r["lean"] for r in rows}
    for lib in libraries:
        top = os.path.join(root, lib)
        for name in sorted(os.listdir(top)) if os.path.isdir(top) else []:
            if os.path.isdir(os.path.join(top, name)) and name != CORE and f"{lib}/{name}" not in known:
                problems.append(f"{lib}/{name}/ is the library folder of no topic")
    if conf["elsewhere"] and not os.path.isfile(os.path.join(root, conf["elsewhere"])):
        problems.append(f"repo.tsv: no file {conf['elsewhere']}")
    used = set()
    for n, line in _lines(root, "ids.tsv")[1:]:
        cells = line.split("\t")
        if len(cells) > 3 and cells[1] == "argument":
            topic = cells[3].split("/")[0]
            used.add(topic)
            if topic not in declared:
                problems.append(f"ids.tsv:{n}: {cells[0]} lies in {topic}/, which is no declared topic")
    problems += [f"{t}: no argument in ids.tsv" for t in sorted(declared - used)]
    return problems


def main(argv):
    root = find_root()
    try:
        if argv == ["check"]:
            problems = check(root)
            for p in problems:
                print("TOPIC-CHECK FAIL: " + p)
            print(f"topics: {len(load(root))} topic(s), {len(problems)} problem(s)")
            return 1 if problems else 0
        if argv == ["list"]:
            print("\n".join(names(root)))
            return 0
        if len(argv) == 3 and argv[0] == "get" and argv[2] in FIELDS + [OPTIONAL]:
            for r in load(root):
                if r["topic"] == argv[1]:
                    print(r[argv[2]])
                    return 0
            print(f"topics.py: no topic {argv[1]}", file=sys.stderr)
            return 1
        if len(argv) == 2 and argv[0] == "repo" and argv[1] in REPO_KEYS + REPO_OPTIONAL:
            value = repo(root)[argv[1]]
            print("-" if value is None else value)
            return 0
    except ConfigError as e:
        print(f"TOPIC-CHECK FAIL: {e}")
        return 1
    print("usage: topics.py check | list | get TOPIC FIELD | repo KEY", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
