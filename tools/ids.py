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

Some elements live in another repository. `elsewhere` in repo.tsv (tools/topics.py) names the
register of their ids, in one of two formats, told apart by the header: the ids.tsv of that
repository (its address is read from the repo.tsv beside it), or a list with the six columns

    id  kind  path  title  repo  state

where `repo` is the address and `state` is `published`, or `reserved` for an id that is taken and
has no public row (`-` as path and title). The two registers share no id. An id of the other
repository may be cited in prose; it is never the id of a table row (tools/claims.py rows).

Commands (standard library only):

    python3 tools/ids.py check            consistency of ids.tsv with the files and with the register
                                          of the other repository; exit 1 on a problem
    python3 tools/ids.py resolve <code>   print the row of an id or of an old code (alias), from
                                          ids.tsv, else from the other register (six columns above)
    python3 tools/ids.py next <kind>      print and reserve the next free id of a kind (A, F, P, C)

`next` allocates in the block of the repository, 5000 numbers from `id_floor` in repo.tsv, after the
highest number of the block in either register, so two repositories never hand out the same id.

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

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import topics as config  # noqa: E402  (repo.tsv: id_floor, elsewhere)

BLOCK = 5000  # numbers of a kind that one repository may allocate, from its id_floor up
STATES = ("published", "reserved")
KINDS = {"A": "argument", "F": "source", "P": "premise", "C": "concept"}
HEADER = ["id", "kind", "themes", "path", "title", "alias", "depth", "review", "status_note"]
DEPTHS = ("1", "2", "3", "4")
REVIEWS = ("lean", "human", "peer")
ID_RE = re.compile(r"^([A-Z])(\d{4,})$")
TOPIC_DIRS_RE = re.compile(r"^([a-z0-9-]+)/(snippets|controls)/([^/]+)\.lean$")


def repo_root():
    return os.environ.get("TOLLENS_IDS_ROOT") or config.find_root()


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


def read_elsewhere(root):
    """(name, rows) of the register of the ids that live in another repository, `(None, [])` when
    repo.tsv names none; each row is a dict with id, kind, path, title, repo, state, alias, line.
    ConfigError on a register that cannot be read: an id must never look free because of it."""
    name = config.repo(root)["elsewhere"]
    if name is None:
        return None, []
    path = os.path.join(root, name)
    try:
        with open(path, encoding="utf-8") as f:
            lines = [(n, l.rstrip("\r\n").split("\t")) for n, l in enumerate(f, 1) if l.strip()]
    except OSError as e:
        raise config.ConfigError("%s: %s" % (name, e.strerror)) from e
    header = lines[0][1] if lines else []
    full = header == HEADER
    if not full and (len(header) != 6 or header[:4] != ["id", "kind", "path", "title"] or header[5] != "state"):
        raise config.ConfigError("%s: the header is neither that of ids.tsv nor id, kind, path, title, "
                                 "repo, state" % name)
    url = config.repo(os.path.dirname(path))["url"] if full else ""
    rows, seen = [], set()
    for n, c in lines[1:]:
        if len(c) != len(header):
            raise config.ConfigError("%s:%d: %d fields, expected %d" % (name, n, len(c), len(header)))
        if full:
            r = dict(zip(HEADER, c), repo=url, state="published")
        else:
            r = dict(zip(("id", "kind", "path", "title", "repo", "state"), c), alias="")
        m, problem = ID_RE.match(r["id"]), None
        if not m:
            problem = "malformed id %r" % r["id"]
        elif KINDS.get(m.group(1)) != r["kind"]:
            problem = "%s has kind %r" % (r["id"], r["kind"])
        elif r["id"] in seen:
            problem = "%s is listed twice" % r["id"]
        elif r["state"] not in STATES:
            problem = "%s: state %r is not one of %s" % (r["id"], r["state"], ", ".join(STATES))
        elif r["state"] == "reserved" and (r["path"], r["title"]) != ("-", "-"):
            problem = "%s is reserved: path and title must be `-`" % r["id"]
        elif r["state"] == "published" and (r["path"] in ("", "-") or not r["repo"]):
            problem = "%s is published: it needs a path and a repository" % r["id"]
        if problem:
            raise config.ConfigError("%s:%d: %s" % (name, n, problem))
        seen.add(r["id"])
        rows.append(dict(r, line=n))
    return name, rows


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
    try:
        name, other = read_elsewhere(root)
        for r in other:
            if r["id"] in seen:
                errs.append("%s is in both registers, ids.tsv (line %d) and %s (line %d)"
                            % (r["id"], seen[r["id"]], name, r["line"]))
    except config.ConfigError as e:
        errs.append(str(e))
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
    """The lines that answer for an id or an old code: rows of ids.tsv, else of the other register."""
    def hits(rows):
        return [r for r in rows if r.get("id") == code or (r.get("alias") and r.get("alias") == code)]
    own = hits(read_registry(root)[1])
    if own:
        return ["\t".join(r["_fields"]) for r in own]
    return ["\t".join(r[k] for k in ("id", "kind", "path", "title", "repo", "state"))
            for r in hits(read_elsewhere(root)[1])]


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
    """Reserve and return the next free id of a kind, under an exclusive lock: the number after the
    highest one that either register or the reservation file holds in the block of the repository."""
    if letter not in KINDS:
        raise ValueError("unknown kind %r (one of %s)" % (letter, ", ".join(sorted(KINDS))))
    floor = config.repo(root)["id_floor"]
    taken = [r["id"] for r in read_elsewhere(root)[1]]
    st = state_path(root)
    with open(st + ".lock", "a+") as lock:
        _lock(lock)
        try:
            known = taken + [r.get("id", "") for r in read_registry(root)[1]]
            if os.path.exists(st):
                with open(st, encoding="utf-8") as f:
                    known += [line.split("\t")[0].strip() for line in f]
            used = max(floor - 1, 0)
            for m in map(ID_RE.match, known):
                if m and m.group(1) == letter and floor <= int(m.group(2)) < floor + BLOCK:
                    used = max(used, int(m.group(2)))
            if used + 1 >= floor + BLOCK:
                raise config.ConfigError("no free id of kind %s below %d" % (letter, floor + BLOCK))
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
            print("no id or old code %s in ids.tsv or in the register of the other repository" % argv[2], file=sys.stderr)
            return 1
        print("\n".join(hits))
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
    try:
        sys.exit(main(sys.argv))
    except config.ConfigError as e:
        sys.exit("ids.py: %s" % e)
