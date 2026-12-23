#!/usr/bin/env python3
"""related.py - which projects of docs/RELATED-WORK.md changed since we read them.

    python3 tools/related.py                 every GitHub repository linked on the page
    python3 tools/related.py --since-page    only those whose README changed on or after the day of reading

One line per repository: the date written on the page, the date of the last push, the number of README
commits after that day, and the number on that day itself (the page has no hour, so those may or may not
have been read). Dates are UTC. "100+" means that the first page of the answer was full. Our own two
repositories are left out. A change is a reason to read the project again; it does not say that a
sentence of ours became false.

Run by hand: it needs the network, and verify.sh never runs it. Standard library only. GitHub answers 60
requests an hour without a token and this makes two per repository, so a second run within the hour
needs one; GITHUB_TOKEN, when set, is sent to
api.github.com and nowhere else. Exit 1 when a repository gave no answer.

The dates of reading are the table under "When we read them": a row "| 23 December 2026 | name, name |" for
the projects named (the name is the text of the link to the repository, elsewhere on the page), and one row
"all the others ...".
"""
import datetime
import json
import os
import re
import sys
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAGES = {"en": "docs/RELATED-WORK.md", "it": "docs/RELATED-WORK.it.md"}
OURS = {"marcodelpin/tollens", "marcodelpin/tollens-debates"}
MONTHS = {name: i % 12 + 1 for i, name in enumerate(
    "January February March April May June July August September October November December "
    "gennaio febbraio marzo aprile maggio giugno luglio agosto settembre ottobre novembre dicembre".split())}
REPO = re.compile(r"https://github\.com/([\w.-]+/[\w.-]+)")
NAMED = re.compile(r"\[([^\]]+)\]\(https://github\.com/([\w.-]+/[\w.-]+)\)")
OTHERS = ("all the others", "tutti gli altri")
READING = re.compile(r"^\| (\d{1,2}\u00ba? \w+ \d{4}) \|(.*)\|$", re.M)


def read(lang):
    with open(os.path.join(ROOT, PAGES[lang]), encoding="utf-8") as f:
        return f.read()


def parse_date(words):
    """'9 December 2026' or '9 dicembre 2026'; ValueError when there is no such day."""
    day, month, year = words.replace("\u00ba", "").split()
    if month not in MONTHS:
        raise ValueError(f"no such month: {words}")
    return datetime.date(int(year), MONTHS[month], int(day))


def repositories(text):
    return sorted(set(REPO.findall(text)) - OURS, key=str.lower)


def readings(text):
    """(date of all the other projects, {repository: date})"""
    default, by_repo, known = [], {}, dict(NAMED.findall(text))
    for words, cell in READING.findall(text):
        if cell.strip().startswith(OTHERS):
            default.append(parse_date(words))
            continue
        for name in cell.strip().split(", "):
            if name not in known:
                raise ValueError(f"no link to a repository has this name: {name}")
            r = known[name]
            if r in by_repo:
                raise ValueError(f"two dates of reading: {r}")
            by_repo[r] = parse_date(words)
    if len(default) != 1:
        raise ValueError(f"{len(default)} rows for all the other projects, expected 1")
    return default[0], by_repo


def split(days, reading):
    """(commits after the day of reading, commits on that day)"""
    return sum(d > reading for d in days), sum(d == reading for d in days)


def get(path):
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "related-work-check"}
    if os.environ.get("GITHUB_TOKEN"):
        headers["Authorization"] = "Bearer " + os.environ["GITHUB_TOKEN"]
    request = urllib.request.Request("https://api.github.com/repos/" + path, headers=headers)
    with urllib.request.urlopen(request, timeout=30) as answer:
        return json.load(answer)


def ask(repo, reading):
    """(line, changed, answered)"""
    try:
        pushed = get(repo)["pushed_at"][:10]
        found = get(f"{repo}/commits?path=README.md&per_page=100&since={reading}T00:00:00Z")
    except (urllib.error.URLError, OSError, ValueError, KeyError) as e:
        return f"{repo}\tNO ANSWER: {e}", False, False
    days = [datetime.date.fromisoformat(c["commit"]["committer"]["date"][:10]) for c in found]
    after, same = split(days, reading)
    more = "+" if len(found) == 100 else ""
    return f"{repo}\t{reading}\t{pushed}\t{after}{more}\t{same}{more}", bool(found), True


def main(argv):
    if argv not in ([], ["--since-page"]):
        print(__doc__)
        return 2
    text = read("en")
    default, by_repo = readings(text)
    repos = repositories(text)
    with ThreadPoolExecutor(4) as pool:
        answers = list(pool.map(lambda r: ask(r, by_repo.get(r, default)), repos))
    print("repository\tread\tlast push\tREADME commits after\ton the day of reading")
    for line, changed, answered in answers:
        if changed or not answered or not argv:
            print(line)
    silent = sum(not ok for _, _, ok in answers)
    print(f"{len(repos)} repositories, {sum(c for _, c, _ in answers)} to look at, {silent} without an answer")
    return 1 if silent else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
