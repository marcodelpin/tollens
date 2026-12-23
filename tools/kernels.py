#!/usr/bin/env python3
"""Read the report of `lake check --paranoid --json` and say whether every checker accepted the library.

    lake check --paranoid --json > check.json
    python3 tools/kernels.py check.json

Exit 0 only when Lake accepted the project, inside its sandbox, and each checker of EXPECTED is in the report
with a success. The names are listed here because a toolchain can stop bundling a checker: Lake would then
run fewer of them and still accept, while our pages say that four external ones did (Lean 4.38 no longer
bundles lean4lean and nanoda). A checker missing here means: change EXPECTED and the pages together.

`--no-sandbox` accepts a report made with `--inadvisably-no-sandbox`, on a machine without bubblewrap.
What this does not check: whether a statement says what its source says. Standard library only."""
import json
import sys

EXTERNAL = ("lean4lean", "nanoda", "con-leche", "con-ron")
EXPECTED = ("Lean default", "Lean paranoid") + EXTERNAL
STEPS = ("resolve_dependencies", "build_report", "check_axioms")


def problems(report, need_sandbox=True):
    """The reasons why the report is not an acceptance by every expected checker; empty when it is."""
    if not isinstance(report, dict):
        return ["the report is not a JSON object"]
    out = []
    if report.get("judgement") != "accepted":
        out.append(f"lake check: {report.get('judgement')!r}, expected 'accepted'")
    if need_sandbox and report.get("sandboxed") is not True:
        out.append("lake check ran outside its sandbox")
    steps = report.get("report")
    steps = steps if isinstance(steps, dict) else {}
    kernels = steps.get("kernel_reports")
    kernels = kernels if isinstance(kernels, dict) else {}

    def judge(where, name):
        entry = where.get(name)
        if not isinstance(entry, dict):
            out.append(f"{name}: not in the report")
        elif entry.get("judgement") != "success":
            out.append(f"{name}: {entry.get('judgement')!r}, expected 'success'")

    for name in STEPS:
        judge(steps, name)
    for name in EXPECTED + tuple(sorted(set(kernels) - set(EXPECTED))):
        judge(kernels, name)
    return out


def main(argv):
    args = [a for a in argv if a != "--no-sandbox"]
    if len(args) != 1 or args[0].startswith("-"):
        print("usage: kernels.py [--no-sandbox] <report.json>", file=sys.stderr)
        return 2
    try:
        with open(args[0], encoding="utf-8") as f:
            report = json.load(f)
    except (OSError, ValueError) as e:
        print(f"kernels: no readable report in {args[0]}: {e}", file=sys.stderr)
        return 1
    bad = problems(report, need_sandbox="--no-sandbox" not in argv)
    for line in bad:
        print(f"kernels: {line}", file=sys.stderr)
    if bad:
        return 1
    print(f"kernels: accepted by Lean (default and paranoid) and by {len(EXTERNAL)} external checkers: "
          + ", ".join(EXTERNAL))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
