#!/usr/bin/env python3
"""The three Lean tools, for the library of the repository that is checked.

    lake env lean $(python3 tools/lean_entry.py AxiomAudit)
    lake env lean $(python3 tools/lean_entry.py Ablation)
    lake env lean $(python3 tools/lean_entry.py SameForm)

from the root of the repository, after `lake build`; a repository that uses this one as its engine
writes `.lake/packages/tollens/tools/lean_entry.py`. Lean reads the name of an imported module from
the text of the file, so a tool cannot take it as an argument: this script copies
`tools/<tool>.lean` to `.lake/lean-entry/<tool>.lean`, with the library of `topics.tsv` in the lines
that name one, and prints the path of the copy. For the library `Proofs` the copy is equal to the
original. Standard library only.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import topics  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = ("AxiomAudit", "Ablation", "SameForm")
ENGINE = "Proofs"
WORK = ".lake/lean-entry"
ADR = 'def adrFolder : String := "%s"'


def lines_to_change(tool, library, url):
    """[(line of the original, line of the copy)] for a library that is not the engine's own."""
    out = [(f"import {ENGINE}", f"import {library}")]
    if tool == "AxiomAudit":
        out.append((f"  let library : Name := `{ENGINE}", f"  let library : Name := `{library}"))
    if tool == "Ablation":
        out.append((f"def libraries : List Name := [`{ENGINE}]",
                    f"def libraries : List Name := [`{library}, `{ENGINE}]"))
        out.append((ADR % "adr/", ADR % (url + "/blob/HEAD/docs/adr/")))
    return out


def entry(tool, text, library, url):
    """The text of the tool for the library; ValueError when a line to change is not there once."""
    if library == ENGINE:
        return text
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", library):
        raise ValueError(f"`{library}` is not the name of a library")
    lines = text.split("\n")
    for old, new in lines_to_change(tool, library, url):
        if lines.count(old) != 1:
            raise ValueError(f"tools/{tool}.lean: {lines.count(old)} lines `{old}`, one expected")
        lines[lines.index(old)] = new
    return "\n".join(lines)


def write(tool, root):
    """Write the copy under root; its path, relative to root."""
    with open(os.path.join(HERE, tool + ".lean"), encoding="utf-8") as f:
        text = f.read()
    text = entry(tool, text, topics.library(root), topics.repo(os.path.dirname(HERE))["url"])
    path = f"{WORK}/{tool}.lean"
    full = os.path.join(root, path)
    os.makedirs(os.path.dirname(full), exist_ok=True)
    part = f"{full}.{os.getpid()}"
    with open(part, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    os.replace(part, full)
    return path


def main(argv):
    if len(argv) != 1 or argv[0] not in TOOLS:
        print("usage: lean_entry.py " + " | ".join(TOOLS), file=sys.stderr)
        return 2
    root = topics.find_root()
    try:
        path = write(argv[0], root)
    except (topics.ConfigError, ValueError, OSError) as e:
        print(f"lean_entry.py: {e}", file=sys.stderr)
        return 1
    print(path if os.path.realpath(root) == os.path.realpath(".") else os.path.join(root, path))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
