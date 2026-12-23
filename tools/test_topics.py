#!/usr/bin/env python3
"""Tests for tools/topics.py (standard library only): python3 -m unittest tools/test_topics.py -v"""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
TOPICS = os.path.join(HERE, "topics.py")
HEADER = "topic\tlean\tpage_en\tpage_it\theading\tnoun\ttable\tlaws\tpairs\tcalibration\tquotes\tsources\n"
ROW = "t\tLib/T\tt/README.md\tt/README.it.md\tTopic\titems\tstandard\t-\tno\tsection\tyes\tno\n"
REPO = "name\tx\nurl\thttps://example.org/x\nid_floor\t5000\nelsewhere\t-\n"
IDS = "id\tkind\tthemes\tpath\ttitle\nA5000\targument\tt\tt/snippets/A5000.lean\tone\n"


class TopicsTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = self.tmp.name
        for d in ("t/snippets", "t/controls", "Lib/T", "Lib/Core"):
            os.makedirs(os.path.join(self.root, d))
        self.write("topics.tsv", HEADER + ROW)
        self.write("repo.tsv", REPO)
        self.write("ids.tsv", IDS)
        self.write("t/README.md", "")
        self.write("t/README.it.md", "")

    def write(self, name, text):
        with open(os.path.join(self.root, name), "w", encoding="utf-8") as f:
            f.write(text)

    def run_tool(self, *args, **env):
        base = {k: v for k, v in os.environ.items() if k != "TOLLENS_ROOT"}
        r = subprocess.run([sys.executable, TOPICS, *args], cwd=self.root, text=True,
                           capture_output=True, env={**base, **env})
        return r.returncode, r.stdout

    def fails(self, words):
        rc, out = self.run_tool("check")
        self.assertEqual(rc, 1, out)
        self.assertIn(words, out)

    def test_green_and_reads_the_current_directory(self):
        self.assertEqual(self.run_tool("check"), (0, "topics: 1 topic(s), 0 problem(s)\n"))
        self.assertEqual(self.run_tool("list"), (0, "t\n"))
        self.assertEqual(self.run_tool("get", "t", "lean"), (0, "Lib/T\n"))
        self.assertEqual(self.run_tool("repo", "id_floor"), (0, "5000\n"))

    def test_the_column_map_is_optional(self):
        self.assertEqual(self.run_tool("get", "t", "map"), (0, "-\n"))
        self.write("topics.tsv", HEADER.replace("\n", "\tmap\n") + ROW.replace("\n", "\tt/map.tsv\n"))
        self.fails("t: no file t/map.tsv")
        self.write("t/map.tsv", "")
        self.assertEqual(self.run_tool("check"), (0, "topics: 1 topic(s), 0 problem(s)\n"))
        self.assertEqual(self.run_tool("get", "t", "map"), (0, "t/map.tsv\n"))
        self.write("topics.tsv", HEADER.replace("\n", "\tmap\n") + ROW.replace("\n", "\tother.tsv\n"))
        self.fails("map is `other.tsv`")

    def test_another_column_is_refused(self):
        self.write("topics.tsv", HEADER.replace("\n", "\tmaps\n") + ROW.replace("\n", "\t-\n"))
        self.fails("the header is not")

    def test_undeclared_folder(self):
        os.makedirs(os.path.join(self.root, "foo", "snippets"))
        self.fails("foo/ has snippets/ and no row in topics.tsv")

    def test_missing_page_and_folder(self):
        os.remove(os.path.join(self.root, "t/README.it.md"))
        self.fails("t: no page t/README.it.md")
        os.rmdir(os.path.join(self.root, "t/controls"))
        self.fails("t: no folder t/controls/")

    def test_library_folder_of_no_topic(self):
        os.makedirs(os.path.join(self.root, "Lib/Other"))
        self.fails("Lib/Other/ is the library folder of no topic")

    def test_two_libraries(self):
        for d in ("u/snippets", "u/controls", "Two/U"):
            os.makedirs(os.path.join(self.root, d))
        self.write("topics.tsv", HEADER + ROW + ROW.replace("t\tLib/T", "u\tTwo/U"))
        self.fails("more than one library: Lib, Two")

    def test_argument_outside_and_topic_without_argument(self):
        self.write("ids.tsv", IDS.replace("t/snippets", "z/snippets"))
        self.fails("A5000 lies in z/, which is no declared topic")
        self.fails("t: no argument in ids.tsv")

    def test_malformed_rows(self):
        for bad, words in ((ROW + ROW, "declared twice"), (ROW.replace("standard", "other"), "table is `other`"),
                           (ROW.replace("\tyes\tno\n", "\tyes\n"), "non-empty fields expected"), ("", "no topic")):
            with self.subTest(words):
                self.write("topics.tsv", HEADER + bad)
                self.fails(words)

    def test_malformed_repo(self):
        for bad, words in ((REPO.replace("5000", "many"), "id_floor is not a number"),
                           (REPO.replace("name\tx\n", ""), "missing name"),
                           (REPO.replace("elsewhere\t-", "elsewhere\tgone.tsv"), "no file gone.tsv")):
            with self.subTest(words):
                self.write("repo.tsv", bad)
                self.fails(words)

    def test_named_root(self):
        r = subprocess.run([sys.executable, TOPICS, "list"], cwd="/", text=True, capture_output=True,
                           env={**os.environ, "TOLLENS_ROOT": self.root})
        self.assertEqual((r.returncode, r.stdout), (0, "t\n"))


if __name__ == "__main__":
    unittest.main()
