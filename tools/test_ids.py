#!/usr/bin/env python3
"""Tests for tools/ids.py (standard library only): python3 -m unittest tools/test_ids.py -v"""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
IDS = os.path.join(HERE, "ids.py")
HEADER = "id\tkind\tthemes\tpath\ttitle\talias\tdepth\treview\tstatus_note\n"
REPO = "name\tone\nurl\t%s\nid_floor\t%d\nelsewhere\t%s\n"
LIST = "ids-elsewhere.tsv"
LIST_TEXT = ("id\tkind\tpath\ttitle\trepo\tstate\n"
             "A0003\targument\tz/snippets/A0003.lean\tthird\thttps://example.org/two\tpublished\n"
             "A0004\targument\t-\t-\thttps://example.org/two\treserved\n"
             "F0007\tsource\tz/README.md\tanother book\thttps://example.org/two\tpublished\n")
ENGINE = ".lake/packages/tollens"


def write(path, text=""):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


class Repo:
    """A minimal repository: two arguments in topic `t`, one source."""

    def __init__(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = self.tmp.name
        for i in ("A0001", "A0002"):
            write(os.path.join(self.root, "t/snippets/%s.lean" % i))
            write(os.path.join(self.root, "t/controls/%s_control.lean" % i))
        write(os.path.join(self.root, "t/README.md"), "doc\n")
        self.rows = [
            "A0001\targument\tt\tt/snippets/A0001.lean\tfirst\tK1\t4\tlean\t",
            "A0002\targument\tt,u/sub\tt/snippets/A0002.lean\tsecond\tK2\t1\thuman\tno source",
            "F0001\tsource\tt\tt/README.md\ta book\t\t\t\t",
        ]
        write(os.path.join(self.root, "repo.tsv"), REPO % ("https://example.org/one", 0, "-"))
        self.save()

    def second(self, floor, register, text):
        """Name `register`, with this text, as the register of the other repository."""
        write(os.path.join(self.root, "repo.tsv"), REPO % ("https://example.org/one", floor, register))
        write(os.path.join(self.root, register), text)

    def save(self):
        write(os.path.join(self.root, "ids.tsv"), HEADER + "\n".join(self.rows) + "\n")

    def run(self, *args, env_extra=None):
        env = dict(os.environ, TOLLENS_IDS_ROOT=self.root,
                   TOLLENS_IDS_STATE=os.path.join(self.root, "reserved"))
        env.update(env_extra or {})
        return subprocess.run([sys.executable, IDS] + list(args), capture_output=True, text=True, env=env)


class CheckTest(unittest.TestCase):
    def setUp(self):
        self.r = Repo()

    def tearDown(self):
        self.r.tmp.cleanup()

    def test_ok(self):
        p = self.r.run("check")
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("2 argument, 1 source", p.stdout)

    def test_duplicate_id(self):
        self.r.rows.insert(1, "A0001\targument\tt\tt/snippets/A0001.lean\tdup\tK9\t4\tlean\t")
        self.r.save()
        p = self.r.run("check")
        self.assertEqual(p.returncode, 1)
        self.assertIn("duplicate id A0001", p.stdout)

    def test_file_without_id(self):
        write(os.path.join(self.r.root, "t/snippets/A0003.lean"))
        p = self.r.run("check")
        self.assertEqual(p.returncode, 1)
        self.assertIn("t/snippets/A0003.lean has no id", p.stdout)

    def test_id_without_file(self):
        os.remove(os.path.join(self.r.root, "t/controls/A0002_control.lean"))
        p = self.r.run("check")
        self.assertEqual(p.returncode, 1)
        self.assertIn("A0002 has no control file", p.stdout)
        os.remove(os.path.join(self.r.root, "t/snippets/A0002.lean"))
        p = self.r.run("check")
        self.assertIn("path t/snippets/A0002.lean does not exist", p.stdout)

    def test_alias_used_twice(self):
        self.r.rows[1] = self.r.rows[1].replace("\tK2", "\tK1")
        self.r.save()
        p = self.r.run("check")
        self.assertEqual(p.returncode, 1)
        self.assertIn("alias K1 used twice", p.stdout)

    def test_kind_letter_mismatch_and_order(self):
        self.r.rows[2] = self.r.rows[2].replace("source", "argument")
        self.r.rows[0], self.r.rows[1] = self.r.rows[1], self.r.rows[0]
        self.r.save()
        p = self.r.run("check")
        self.assertEqual(p.returncode, 1)
        self.assertIn("F0001 has kind 'argument'", p.stdout)
        self.assertIn("not sorted", p.stdout)

    def test_depth_and_review_values(self):
        self.r.rows[0] = self.r.rows[0].replace("\t4\tlean\t", "\t5\tmachine\t")
        self.r.rows[1] = self.r.rows[1].replace("\tno source", "\t")
        self.r.rows[2] = self.r.rows[2].replace("a book\t\t\t\t", "a book\t\t2\t\t")
        self.r.save()
        p = self.r.run("check")
        self.assertEqual(p.returncode, 1)
        self.assertIn("A0001: depth '5' is not one of 1, 2, 3, 4", p.stdout)
        self.assertIn("A0001: review 'machine' is not one of lean, human, peer", p.stdout)
        self.assertIn("A0002: depth 1 below 4 needs a status_note", p.stdout)
        self.assertIn("F0001: depth, review and status_note are for arguments only", p.stdout)

    def test_bad_header(self):
        write(os.path.join(self.r.root, "ids.tsv"), "id\tkind\n")
        self.assertEqual(self.r.run("check").returncode, 1)


class ResolveTest(unittest.TestCase):
    def setUp(self):
        self.r = Repo()

    def tearDown(self):
        self.r.tmp.cleanup()

    def test_old_code_and_id(self):
        p = self.r.run("resolve", "K2")
        self.assertEqual(p.returncode, 0)
        self.assertTrue(p.stdout.startswith("A0002\targument"))
        p = self.r.run("resolve", "F0001")
        self.assertEqual(p.returncode, 0)
        self.assertIn("a book", p.stdout)

    def test_unknown(self):
        self.assertEqual(self.r.run("resolve", "K99").returncode, 1)


class NextTest(unittest.TestCase):
    def setUp(self):
        self.r = Repo()

    def tearDown(self):
        self.r.tmp.cleanup()

    def test_sequential(self):
        a = self.r.run("next", "A").stdout.strip()
        b = self.r.run("next", "A").stdout.strip()
        f = self.r.run("next", "F").stdout.strip()
        p = self.r.run("next", "P").stdout.strip()
        self.assertEqual((a, b, f, p), ("A0003", "A0004", "F0002", "P0001"))

    def test_unknown_kind(self):
        self.assertEqual(self.r.run("next", "Z").returncode, 2)

    def _concurrent(self, n):
        env = dict(os.environ, TOLLENS_IDS_ROOT=self.r.root,
                   TOLLENS_IDS_STATE=os.path.join(self.r.root, "reserved"),
                   TOLLENS_IDS_TEST_DELAY="0.3")
        procs = [subprocess.Popen([sys.executable, IDS, "next", "A"], stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, text=True, env=env) for _ in range(n)]
        outs = []
        for pr in procs:
            out, err = pr.communicate(timeout=60)
            self.assertEqual(pr.returncode, 0, err)
            outs.append(out.strip())
        return outs

    def test_two_concurrent_calls_get_different_ids(self):
        outs = self._concurrent(2)
        self.assertEqual(sorted(outs), ["A0003", "A0004"])

    def test_many_concurrent_calls(self):
        outs = self._concurrent(6)
        self.assertEqual(sorted(outs), ["A%04d" % i for i in range(3, 9)])

    def test_two_clones_can_reserve_the_same_id(self):
        # Documents the limit: the lock is per clone (one reservation file per git common
        # directory), so two clones of the same commit reserve the same number. An id is final
        # only once its row is on main, where `check` rejects a duplicate.
        other = Repo()
        try:
            a = self.r.run("next", "A").stdout.strip()
            b = other.run("next", "A").stdout.strip()
        finally:
            other.tmp.cleanup()
        self.assertEqual((a, b), ("A0003", "A0003"))


class ElsewhereTest(unittest.TestCase):
    """Two registers: the repository's own, and the one of the ids that live in another repository."""

    def setUp(self):
        self.r = Repo()
        self.addCleanup(self.r.tmp.cleanup)

    def engine(self, rows):
        """A consumer: the other register is the ids.tsv of the engine, a Lake dependency."""
        self.r.second(5000, ENGINE + "/ids.tsv", HEADER + rows)
        write(os.path.join(self.r.root, ENGINE, "repo.tsv"), REPO % ("https://example.org/engine", 0, "-"))

    def test_check_accepts_disjoint_registers(self):
        self.r.second(0, LIST, LIST_TEXT)
        p = self.r.run("check")
        self.assertEqual((p.returncode, p.stdout), (0, "ids.tsv OK: 2 argument, 1 source\n"))

    def test_check_fails_on_an_id_in_both_registers(self):
        self.r.second(0, LIST, LIST_TEXT.replace("A0004", "A0002"))
        p = self.r.run("check")
        self.assertEqual(p.returncode, 1)
        self.assertIn("A0002 is in both registers, ids.tsv (line 3) and ids-elsewhere.tsv", p.stdout)

    def test_check_fails_on_an_id_in_both_registers_of_a_consumer(self):
        self.engine("F0001\tsource\tz\tz/README.md\ta book\t\t\t\t\n")
        p = self.r.run("check")
        self.assertEqual(p.returncode, 1)
        self.assertIn("F0001 is in both registers", p.stdout)

    def test_check_fails_on_a_malformed_other_register(self):
        for old, new, words in (("\treserved", "\tplanned", "state 'planned'"),
                                ("A0004\targument\t-\t-", "A0004\targument\t-\ta title", "reserved"),
                                ("A0003\targument\tz/snippets/A0003.lean", "A0003\targument\t-", "published"),
                                ("F0007\tsource", "F0007\targument", "kind"),
                                ("A0004", "A4", "malformed id"),
                                ("A0004", "A0003", "twice"),
                                ("\treserved", "", "5 fields"),
                                ("id\tkind", "code\tkind", "header")):
            self.assertIn(old, LIST_TEXT)
            self.r.second(0, LIST, LIST_TEXT.replace(old, new))
            p = self.r.run("check")
            self.assertEqual(p.returncode, 1, new)
            self.assertIn(words, p.stdout)

    def test_a_missing_other_register_fails_every_command(self):
        self.r.second(0, LIST, LIST_TEXT)
        os.remove(os.path.join(self.r.root, LIST))
        for args in (("check",), ("next", "A"), ("resolve", "A0003")):
            p = self.r.run(*args)
            self.assertEqual(p.returncode, 1, args)
            self.assertIn(LIST, p.stdout + p.stderr)
            self.assertNotIn("Traceback", p.stderr)

    def test_resolve_own_register_first_then_the_other(self):
        self.r.second(0, LIST, LIST_TEXT)
        self.assertTrue(self.r.run("resolve", "A0001").stdout.startswith("A0001\targument\tt\t"))
        p = self.r.run("resolve", "A0003")
        self.assertEqual((p.returncode, p.stdout), (0, "A0003\targument\tz/snippets/A0003.lean\tthird\t"
                                                       "https://example.org/two\tpublished\n"))
        self.assertIn("reserved", self.r.run("resolve", "A0004").stdout)
        self.assertEqual(self.r.run("resolve", "A0005").returncode, 1)

    def test_resolve_from_a_consumer_by_id_and_old_code(self):
        self.engine("A0009\targument\tz\tz/snippets/A0009.lean\tninth\tK9\t4\tlean\t\n")
        want = "A0009\targument\tz/snippets/A0009.lean\tninth\thttps://example.org/engine\tpublished\n"
        for code in ("A0009", "K9"):
            self.assertEqual(self.r.run("resolve", code).stdout, want)

    def test_next_skips_the_ids_of_the_other_register(self):
        self.r.second(0, LIST, LIST_TEXT)
        got = [self.r.run("next", k).stdout.strip() for k in "AAF"]
        self.assertEqual(got, ["A0005", "A0006", "F0008"])

    def test_next_starts_at_the_floor(self):
        self.engine("A0009\targument\tz\tz/snippets/A0009.lean\tninth\tK9\t4\tlean\t\n")
        got = [self.r.run("next", k).stdout.strip() for k in "AAF"]
        self.assertEqual(got, ["A5000", "A5001", "F5000"])

    def test_next_never_reaches_the_block_of_the_other_repository(self):
        self.r.second(0, LIST, LIST_TEXT.replace("A0004", "A5003"))
        self.assertEqual(self.r.run("next", "A").stdout.strip(), "A0004")
        self.r.second(0, LIST, LIST_TEXT.replace("A0004", "A4998"))
        self.assertEqual(self.r.run("next", "A").stdout.strip(), "A4999")
        p = self.r.run("next", "A")
        self.assertEqual((p.returncode, p.stdout), (1, ""))
        self.assertIn("no free id", p.stderr)

    def test_the_root_is_the_current_directory(self):
        write(os.path.join(self.r.root, "topics.tsv"), "")
        env = {k: v for k, v in os.environ.items() if k not in ("TOLLENS_IDS_ROOT", "TOLLENS_ROOT")}
        p = subprocess.run([sys.executable, IDS, "check"], cwd=self.r.root, capture_output=True,
                           text=True, env=env)
        self.assertEqual(p.stdout, "ids.tsv OK: 2 argument, 1 source\n")


MASK_FCNTL = ("import runpy, sys; sys.modules['fcntl'] = None; sys.argv = sys.argv[1:]; "
              "runpy.run_path(sys.argv[0], run_name='__main__')")


class NoFcntlTest(unittest.TestCase):
    """ids.py must import and run where fcntl does not exist (Windows, Git Bash)."""

    def setUp(self):
        self.r = Repo()

    def tearDown(self):
        self.r.tmp.cleanup()

    def run_masked(self, *args):
        env = dict(os.environ, TOLLENS_IDS_ROOT=self.r.root,
                   TOLLENS_IDS_STATE=os.path.join(self.r.root, "reserved"))
        return subprocess.run([sys.executable, "-c", MASK_FCNTL, IDS] + list(args),
                              capture_output=True, text=True, env=env)

    def test_check_and_next_without_fcntl(self):
        c = self.run_masked("check")
        self.assertEqual(c.returncode, 0, c.stdout + c.stderr)
        n1 = self.run_masked("next", "A")
        n2 = self.run_masked("next", "A")
        self.assertEqual(n1.returncode, 0, n1.stderr)
        self.assertEqual((n1.stdout.strip(), n2.stdout.strip()), ("A0003", "A0004"))


class CitationTest(unittest.TestCase):
    """CFF 1.2 defines `license` as the licence of the whole cited work and reads a list as
    alternatives (OR). The work is split (code MIT, original text CC BY 4.0, quotations excluded),
    so no `license` key can state it: CITATION.cff carries none, and its message states the split."""

    def test_no_license_key(self):
        path = os.path.join(os.path.dirname(HERE), "CITATION.cff")
        with open(path, encoding="utf-8") as f:
            text = f.read()
        lines = text.split("\n")
        self.assertFalse([l for l in lines if l.startswith("license:")],
                         "no top-level license key: it would assign one licence to the whole work")
        self.assertIn("CC BY 4.0", text, "the message must state the text licence")
        self.assertIn("MIT", text, "the message must state the code licence")


if __name__ == "__main__":
    unittest.main()
