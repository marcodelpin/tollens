#!/usr/bin/env python3
"""ids.py - the id registry of the repository (ids.tsv at the repository root).

An id is one letter for the KIND of element followed by a project-wide progressive number,
zero-padded to 4 digits: A0001 (argument: a verified row), F0001 (source: a book, an article, a
ruling, a statute, a formalization). P (premise) and C (concept) are reserved for later use.
Topics are not part of an id: they are labels in the `themes` column, several per element.

ids.tsv is tab-separated with the header

    id  kind  themes  path  title  alias  depth  review  status_note

one row per element, sorted by id. `alias` holds the old code of a row (for example K12), so a
citation that uses it can still be resolved; it is empty for elements that never had one.
`depth` (1-4), `review` (lean, human, peer) and `status_note` are filled for arguments only and
derived by tools/depth.py (which explains the two scales); a depth below 4 needs a status_note.

Commands (standard library only):

    python3 tools/ids.py check            consistency of ids.tsv with the files; exit 1 on a problem
    python3 tools/ids.py resolve <code>   print the row of an id or of an old code (alias)
    python3 tools/ids.py next <kind>      print and reserve the next free id of a kind (A, F, P, C)

`next` takes an exclusive lock on a reservation file (fcntl.flock on Unix, msvcrt.locking on
Windows), so two workers of the SAME CLONE that ask at the same time get different numbers. The
reservation file is shared by every worktree of a clone: it lives in the git common directory
(`tollens-ids.reserved`), or at $TOLLENS_IDS_STATE if set. Two separate clones have separate
reservation files and can reserve the same id: an id is final only once its row is on main (a
duplicate there fails `check`). A reserved id becomes an element when its row is added to ids.tsv.
"""
try:
    import fcntl
except ImportError:  # Windows: no fcntl
    fcntl = None
try:
    import msvcrt
except ImportError:  # Unix: no msvcrt
    msvcrt = None
import os
import re
import subprocess
import sys
import time

KINDS = {"A": "argument", "F": "source", "P": "premise", "C": "concept"}
HEADER = ["id", "kind", "themes", "path", "title", "alias", "depth", "review", "status_note"]
DEPTHS = ("1", "2", "3", "4")
REVIEWS = ("lean", "human", "peer")
ID_RE = re.compile(r"^([A-Z])(\d{4,})$")
TOPIC_DIRS_RE = re.compile(r"^([a-z0-9-]+)/(snippets|controls)/([^/]+)\.lean$")


def repo_root():
    return os.environ.get("TOLLENS_IDS_ROOT") or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def registry_path(root):
    return os.path.join(root, "ids.tsv")


def read_registry(root):
    """Return (header, rows); each row is a dict with the header keys plus `line`."""
    with open(registry_path(root), encoding="utf-8") as f:
        lines = f.read().split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    header = lines[0].split("\t") if lines else []
    rows = []
    for n, line in enumerate(lines[1:], start=2):
        fields = line.split("\t")
        row = {"line": n, "_fields": fields}
        for k, v in zip(HEADER, fields):
            row[k] = v
        rows.append(row)
    return header, rows


def id_key(i):
    m = ID_RE.match(i)
    return (m.group(1), int(m.group(2))) if m else (i, -1)


def check(root):
    """Return a list of problems (empty when the registry is consistent)."""
    errs = []
    try:
        header, rows = read_registry(root)
    except OSError as e:
        return ["cannot read ids.tsv: %s" % e]
    if header != HEADER:
        errs.append("header must be %s, found %s" % ("\t".join(HEADER), "\t".join(header)))
    seen, aliases, arg_paths = {}, {}, set()
    for r in rows:
        f, n = r["_fields"], r["line"]
        if len(f) != len(HEADER):
            errs.append("line %d: %d fields, expected %d" % (n, len(f), len(HEADER)))
            continue
        i = r["id"]
        m = ID_RE.match(i)
        if not m:
            errs.append("line %d: malformed id %r" % (n, i))
            continue
        if m.group(1) not in KINDS:
            errs.append("line %d: unknown kind letter in %s" % (n, i))
        elif KINDS[m.group(1)] != r["kind"]:
            errs.append("line %d: %s has kind %r, expected %r" % (n, i, r["kind"], KINDS[m.group(1)]))
        if i in seen:
            errs.append("duplicate id %s (lines %d and %d)" % (i, seen[i], n))
        else:
            seen[i] = n
        a = r["alias"]
        if a:
            if ID_RE.match(a):
                errs.append("line %d: alias %s has the form of an id" % (n, a))
            if a in aliases:
                errs.append("alias %s used twice (lines %d and %d)" % (a, aliases[a], n))
            else:
                aliases[a] = n
        if not r["themes"]:
            errs.append("line %d: %s has no theme label" % (n, i))
        if r["kind"] == "argument":
            if r["depth"] not in DEPTHS:
                errs.append("line %d: %s: depth %r is not one of %s" % (n, i, r["depth"], ", ".join(DEPTHS)))
            if r["review"] not in REVIEWS:
                errs.append("line %d: %s: review %r is not one of %s" % (n, i, r["review"], ", ".join(REVIEWS)))
            if r["depth"] != "4" and not r["status_note"]:
                errs.append("line %d: %s: depth %s below 4 needs a status_note saying why" % (n, i, r["depth"]))
        elif r["depth"] or r["review"] or r["status_note"]:
            errs.append("line %d: %s: depth, review and status_note are for arguments only" % (n, i))
        p = r["path"]
        if not p:
            errs.append("line %d: %s has no path" % (n, i))
        elif not os.path.exists(os.path.join(root, p.split("#")[0])):
            errs.append("line %d: %s: path %s does not exist" % (n, i, p))
        if r["kind"] == "argument" and p:
            pm = TOPIC_DIRS_RE.match(p)
            if not pm or pm.group(2) != "snippets" or pm.group(3) != i:
                errs.append("line %d: argument %s must have path <topic>/snippets/%s.lean, found %s" % (n, i, i, p))
            else:
                arg_paths.add(p)
                ctl = "%s/controls/%s_control.lean" % (pm.group(1), i)
                arg_paths.add(ctl)
                if not os.path.exists(os.path.join(root, ctl)):
                    errs.append("line %d: %s has no control file %s" % (n, i, ctl))
    keys = [id_key(r.get("id", "")) for r in rows]
    if keys != sorted(keys):
        errs.append("ids.tsv is not sorted by id")
    # every row file (snippet or control) must belong to an argument id
    for d in sorted(os.listdir(root)):
        for sub in ("snippets", "controls"):
            full = os.path.join(root, d, sub)
            if not os.path.isdir(full):
                continue
            for name in sorted(os.listdir(full)):
                if not name.endswith(".lean"):
                    continue
                rel = "%s/%s/%s" % (d, sub, name)
                if rel not in arg_paths:
                    errs.append("file %s has no id in ids.tsv" % rel)
    return errs


def resolve(root, code):
    _, rows = read_registry(root)
    hits = [r for r in rows if r.get("id") == code or (r.get("alias") and r.get("alias") == code)]
    return hits


def state_path(root):
    st = os.environ.get("TOLLENS_IDS_STATE")
    if st:
        return st
    try:
        out = subprocess.run(["git", "-C", root, "rev-parse", "--git-common-dir"],
                             capture_output=True, text=True, check=True).stdout.strip()
        if out:
            if not os.path.isabs(out):
                out = os.path.join(root, out)
            return os.path.join(out, "tollens-ids.reserved")
    except (OSError, subprocess.CalledProcessError):
        pass
    return os.path.join(root, ".ids-reserved")


def _lock(f):
    """Exclusive lock on the open lock file f (blocking)."""
    if fcntl is not None:
        fcntl.flock(f, fcntl.LOCK_EX)
    elif msvcrt is not None:
        f.seek(0)
        while True:
            try:
                msvcrt.locking(f.fileno(), msvcrt.LK_LOCK, 1)
                return
            except OSError:  # LK_LOCK gives up after about 10 s; keep waiting
                continue
    else:
        print("ids.py: warning: no file locking on this platform; run one `next` at a time",
              file=sys.stderr)


def _unlock(f):
    if fcntl is not None:
        fcntl.flock(f, fcntl.LOCK_UN)
    elif msvcrt is not None:
        f.seek(0)
        msvcrt.locking(f.fileno(), msvcrt.LK_UNLCK, 1)


def next_id(root, letter):
    """Reserve and return the next free id of a kind, under an exclusive lock."""
    if letter not in KINDS:
        raise ValueError("unknown kind %r (one of %s)" % (letter, ", ".join(sorted(KINDS))))
    st = state_path(root)
    with open(st + ".lock", "a+") as lock:
        _lock(lock)
        try:
            used = 0
            _, rows = read_registry(root)
            for r in rows:
                m = ID_RE.match(r.get("id", ""))
                if m and m.group(1) == letter:
                    used = max(used, int(m.group(2)))
            if os.path.exists(st):
                with open(st, encoding="utf-8") as f:
                    for line in f:
                        m = ID_RE.match(line.split("\t")[0].strip())
                        if m and m.group(1) == letter:
                            used = max(used, int(m.group(2)))
            new = "%s%04d" % (letter, used + 1)
            delay = float(os.environ.get("TOLLENS_IDS_TEST_DELAY", "0") or 0)
            if delay:
                time.sleep(delay)  # tests only: widen the race window
            with open(st, "a", encoding="utf-8") as f:
                f.write("%s\t%s\t%d\n" % (new, time.strftime("%Y-%m-%dT%H:%M:%S"), os.getpid()))
                f.flush()
                os.fsync(f.fileno())
            return new
        finally:
            _unlock(lock)


def main(argv):
    if len(argv) < 2 or argv[1] in ("-h", "--help"):
        print(__doc__.strip())
        return 0 if len(argv) >= 2 else 2
    root = repo_root()
    cmd = argv[1]
    if cmd == "check" and len(argv) == 2:
        errs = check(root)
        for e in errs:
            print("ids.tsv: " + e)
        if errs:
            return 1
        _, rows = read_registry(root)
        counts = {}
        for r in rows:
            counts[r["kind"]] = counts.get(r["kind"], 0) + 1
        print("ids.tsv OK: " + ", ".join("%d %s" % (v, k) for k, v in sorted(counts.items())))
        return 0
    if cmd == "resolve" and len(argv) == 3:
        hits = resolve(root, argv[2])
        if not hits:
            print("no id or old code %s in ids.tsv" % argv[2], file=sys.stderr)
            return 1
        for r in hits:
            print("\t".join(r["_fields"]))
        return 0
    if cmd == "next" and len(argv) == 3:
        try:
            print(next_id(root, argv[2]))
        except ValueError as e:
            print("ids.py: %s" % e, file=sys.stderr)
            return 2
        return 0
    print("usage: ids.py check | resolve <code> | next <kind>", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
