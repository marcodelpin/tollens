#!/usr/bin/env python3
"""Tests for the shell side of verify.sh that need no Lean (standard library only):
python3 -m unittest tools/test_verify_sh.py -v

A native Windows Python, run from Git Bash, writes `OK\\r\\n` to the pipe; command substitution keeps
the `\\r`. Every comparison of a Python result in verify.sh must strip it, or a valid control reads
as WRONG-REASON and an allowed axiom as BAD."""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY = os.path.join(os.path.dirname(HERE), "verify.sh")


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def verify_lines(pattern):
    """The lines of verify.sh matching pattern (stripped)."""
    with open(VERIFY, encoding="utf-8") as f:
        return [l.strip() for l in f if re.search(pattern, l)]


@unittest.skipUnless(shutil.which("bash"), "bash not found")
class CrlfFromPython(unittest.TestCase):
    def run_bash(self, body, python_output):
        with tempfile.TemporaryDirectory() as d:
            fake = os.path.join(d, "fakepy")
            with open(fake, "w", encoding="utf-8", newline="\n") as f:
                f.write("#!/bin/sh\nprintf '%s'\n" % python_output.replace("\r", "\\r").replace("\n", "\\n"))
            os.chmod(fake, 0o755)
            script = 'PYTHON="%s"; TOOLS=tools; WORK=/nonexistent; id=A0001; ctl=x; snip=x; nl=1\n%s\n' % (fake, body)
            r = subprocess.run(["bash", "-c", script], capture_output=True, text=True)
            return r.stdout

    def test_control_ok_with_crlf_is_rejected_not_wrong_reason(self):
        lines = verify_lines(r'why=\$\("\$PYTHON" "\$TOOLS/claims.py" control')
        lines += verify_lines(r'\[ "\$why" = OK \]')
        self.assertEqual(len(lines), 2, lines)
        body = "c=REJECTED\n" + "\n".join(lines) + '\necho "$c"'
        self.assertEqual(self.run_bash(body, "OK\r\n").strip(), "REJECTED")

    def test_lean_text_output_has_no_cr(self):
        lines = verify_lines(r'out=\$\("\$PYTHON" "\$TOOLS/claims.py" lean-text')
        self.assertEqual(len(lines), 1, lines)
        body = lines[0] + "\ncase \"$out\" in *$'\\r'*) echo CR ;; *) echo CLEAN ;; esac"
        self.assertEqual(self.run_bash(body, "x: depends on axioms: [propext]\r\n").strip(), "CLEAN")


@unittest.skipUnless(shutil.which("bash"), "bash not found")
class UnitTestsStep(unittest.TestCase):
    """verify.sh runs every tools/test_*.py, not only the voice test: a red test in any of them
    makes ALL VERIFIED impossible."""

    def step(self):
        with open(VERIFY, encoding="utf-8") as f:
            text = f.read()
        start = text.index("# --- unit tests of the checkers")
        end = text.index("\n# ---", start + 1)
        return text[start:end]

    def run_step(self, tests):
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "tools"))
            for name, body in tests.items():
                with open(os.path.join(d, "tools", name), "w", encoding="utf-8") as f:
                    f.write("import unittest\nclass T(unittest.TestCase):\n    def test_x(self):\n"
                            "        %s\n" % body)
            script = 'PYTHON="%s"; ENGINE=$PWD; TOOLS=$PWD/tools; all_ok=1\n%s\necho "all_ok=$all_ok"\n' % (sys.executable, self.step())
            r = subprocess.run(["bash", "-c", script], capture_output=True, text=True, cwd=d)
            return r.stdout

    def test_a_red_test_other_than_voice_fails_the_run(self):
        out = self.run_step({"test_voice.py": "pass", "test_claims.py": "self.fail('red')"})
        self.assertIn("all_ok=0", out)
        self.assertIn("UNIT-TEST FAIL: tools/test_claims.py", out)

    def test_all_green_keeps_the_run(self):
        out = self.run_step({"test_voice.py": "pass", "test_claims.py": "pass"})
        self.assertIn("all_ok=1", out)
        self.assertIn("unit tests: 2 file(s) run", out)

    def run_raw(self, files):
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "tools"))
            for name, body in files.items():
                with open(os.path.join(d, "tools", name), "w", encoding="utf-8") as f:
                    f.write(body)
            script = 'PYTHON="%s"; ENGINE=$PWD; TOOLS=$PWD/tools; all_ok=1\n%s\necho "all_ok=$all_ok"\n' % (sys.executable, self.step())
            r = subprocess.run(["bash", "-c", script], capture_output=True, text=True, cwd=d)
            return r.stdout

    def test_a_file_with_no_test_fails_the_run(self):
        out = self.run_raw({"test_voice.py": "import unittest\n"})
        self.assertIn("all_ok=0", out)
        # CPython >= 3.12 exits 5 on NO TESTS RAN; older ones exit 0 and the Ran-count check catches it
        self.assertIn("UNIT-TEST FAIL: tools/test_voice.py", out)

    def test_a_file_skipped_from_setupclass_fails_the_run(self):
        body = ("import unittest\nclass T(unittest.TestCase):\n    @classmethod\n"
                "    def setUpClass(cls):\n        raise unittest.SkipTest('off')\n"
                "    def test_x(self):\n        pass\n")
        out = self.run_raw({"test_voice.py": body})
        self.assertIn("all_ok=0", out)

    def test_a_file_whose_every_test_is_skipped_fails_the_run(self):
        # WHY: fixture for the driver; the decorator is the input under test
        body = ("import unittest\nclass T(unittest.TestCase):\n    @unittest." + "skip('off')\n"
                "    def test_x(self):\n        self.fail('never runs')\n")
        out = self.run_raw({"test_voice.py": body})
        self.assertIn("all_ok=0", out)
        self.assertIn("UNIT-TEST FAIL: tools/test_voice.py ran no test", out)

    def test_a_file_with_one_skip_among_running_tests_keeps_the_run(self):
        body = ("import unittest\nclass T(unittest.TestCase):\n    def test_a(self):\n        self." + "skipTest('n/a')\n"
                "    def test_b(self):\n        pass\n")
        out = self.run_raw({"test_voice.py": body})
        self.assertIn("all_ok=1", out)


HEADER = "topic\tlean\tpage_en\tpage_it\theading\tnoun\ttable\tlaws\tpairs\tcalibration\tquotes\tsources\n"
CONTROL = "theorem twin : True := trivial\n-- CONTROL a\nexample : False := trivial\n"
# stands for lean: reports on the snippets and rejects the controls, except those named in ACCEPT;
# it reads its standard input to the end, as a program started inside a loop may do
FAKE_LEAN = """#!/bin/sh
cat > /dev/null
for f; do :; done
case "$f" in
  *_control.lean) case " $ACCEPT " in *" $(basename "$f" _control.lean) "*) exit 0 ;; esac
    echo "$f:3:0: error: unsolved goals"; exit 1 ;;
  *) echo "'x' does not depend on any axioms" ;;
esac
"""
# stands for every tool but topics.py: writes down where it runs, and answers what verify.sh expects
FAKE_TOOL = """import os, sys
with open(os.environ["CALLS"], "a") as f:
    f.write(os.path.basename(sys.argv[0]) + " " + os.getcwd() + "\\n")
if sys.argv[1:2] == ["lean-text"]:
    print(open(sys.argv[2]).read())
if sys.argv[1:2] == ["control"]:
    print("OK")
sys.exit(os.path.basename(sys.argv[0]) in os.environ.get("RED", "").split())
"""
FAKE_TEST = """import os, unittest
class T(unittest.TestCase):
    def test_x(self):
        with open(os.environ["CALLS"], "a") as f:
            f.write("%s " + os.getcwd() + "\\n")
        self.assertNotIn("%s", os.environ.get("RED", "").split())
"""


@unittest.skipUnless(shutil.which("bash"), "bash not found")
class WholeRun(unittest.TestCase):
    """verify.sh from its first line to its last, on a small repository, with Lean and the Python
    tools replaced (topics.py is the real one)."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.top = os.path.realpath(tmp.name)
        self.root = os.path.join(self.top, "repo")
        self.calls = os.path.join(self.top, "calls")
        self.lean = self.write(self.top, "lean", FAKE_LEAN)
        os.chmod(self.lean, 0o755)
        self.content(self.root, "Lib", [("one", "-", "first items", "A0001"),
                                        ("two", "Second topic", "second items", "A0002"),
                                        ("three", "Third topic", "third items", "A0003")])

    def write(self, root, name, text):
        path = os.path.join(root, name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        return path

    def content(self, root, library, topics):
        rows, ids = HEADER, "id\tkind\tthemes\tpath\ttitle\n"
        for name, heading, noun, aid in topics:
            rows += f"{name}\t{library}/{name}\t{name}/R.md\t{name}/R.it.md\t{heading}\t{noun}\tstandard\t-\tno\tsection\tno\tno\n"
            ids += f"{aid}\targument\t{name}\t{name}/snippets/{aid}.lean\tx\n"
            self.write(root, f"{name}/snippets/{aid}.lean", "#print axioms x\n")
            self.write(root, f"{name}/controls/{aid}_control.lean", CONTROL)
            self.write(root, f"{library}/{name}/M.lean", "")
            for page in ("R.md", "R.it.md"):
                self.write(root, f"{name}/{page}", "")
        self.write(root, "topics.tsv", rows)
        self.write(root, "ids.tsv", ids)
        self.write(root, "repo.tsv", "name\tx\nurl\thttps://example.org/x\nid_floor\t0\nelsewhere\t-\n")
        self.write(root, library + ".lean", "")

    def engine(self, folder):
        self.write(folder, "verify.sh", read(VERIFY))
        for name in ("ids", "claims", "laws_check", "quotes", "sources", "steps", "map", "depth"):
            self.write(folder, f"tools/{name}.py", FAKE_TOOL)
        self.write(folder, "tools/topics.py", read(os.path.join(HERE, "topics.py")))
        self.write(folder, "tools/test_ablation.py", FAKE_TEST % ("test_ablation", "test_ablation"))

    def run_it(self, script="verify.sh", cwd=None, **env):
        base = {k: v for k, v in os.environ.items() if k not in ("TOLLENS_ROOT", "KEEP", "PYTHONPATH", "ACCEPT", "RED")}
        base.update(LEAN=self.lean, PYTHON=sys.executable, SKIP_COPY_CHECK="1", CALLS=self.calls, **env)
        r = subprocess.run(["bash", script], cwd=cwd or self.root, env=base, text=True,
                           capture_output=True, stdin=subprocess.DEVNULL)
        return r.returncode, r.stdout + r.stderr

    def called(self):
        with open(self.calls, encoding="utf-8") as f:
            return [tuple(line.rstrip("\n").split(" ", 1)) for line in f]

    def test_every_topic_is_printed_in_order(self):
        self.engine(self.root)
        rc, out = self.run_it()
        self.assertEqual(rc, 3, out)  # 3: everything passed, the copy check was skipped
        one = "%s snippet=OK control=REJECTED axioms=none\n"
        total = "TOTAL 1 %s items: snippets OK 1/1, controls REJECTED 1/1\n"
        self.assertIn("unit tests: 1 file(s) run\n" + one % "A0001" + total % "first"
                      + "\n== Second topic ==\n" + one % "A0002" + total % "second"
                      + "\n== Third topic ==\n" + one % "A0003" + total % "third"
                      + "\n== Copies of the library ==\n", out)
        self.assertNotIn("this repository", out)

    def test_an_accepted_control_in_any_topic_fails_the_run(self):
        self.engine(self.root)
        ids = ("A0001", "A0002", "A0003")
        with ThreadPoolExecutor() as pool:
            runs = list(pool.map(lambda aid: self.run_it(ACCEPT=aid), ids))
        for aid, (rc, out) in zip(ids, runs):
            with self.subTest(aid):
                self.assertEqual(rc, 1, out)
                self.assertIn(aid + " snippet=OK control=ACCEPTED", out)

    def test_the_last_row_counts_without_a_newline_and_with_crlf(self):
        self.engine(self.root)
        path = os.path.join(self.root, "topics.tsv")
        with open(path, encoding="utf-8") as f:
            text = f.read()
        self.write(self.root, "topics.tsv", text.rstrip("\n").replace("\n", "\r\n"))
        rc, out = self.run_it()
        self.assertEqual(rc, 3, out)
        self.assertIn("TOTAL 1 third items", out)

    def test_an_undeclared_topic_fails_the_run(self):
        self.engine(self.root)
        self.write(self.root, "four/snippets/A0004.lean", "")
        rc, out = self.run_it()
        self.assertEqual(rc, 1, out)
        self.assertIn("TOPIC-CHECK FAIL: four/ has snippets/ and no row in topics.tsv", out)

    def test_an_axiom_in_the_library_fails_the_run(self):
        self.engine(self.root)
        self.write(self.root, "Lib/two/M.lean", "axiom a : False\n")
        rc, out = self.run_it()
        self.assertEqual(rc, 1, out)
        self.assertIn("Lib/two/M.lean:1:axiom a", out)

    def test_from_another_folder_the_content_is_beside_the_script(self):
        self.engine(self.root)
        rc, out = self.run_it("repo/verify.sh", cwd=self.top)
        self.assertEqual(rc, 3, out)
        self.assertIn("TOTAL 1 third items", out)

    def test_as_the_engine_of_another_repository(self):
        folder = os.path.join(self.root, ".lake/packages/tollens")
        self.content(folder, "Proofs", [("own", "Of the engine", "engine items", "A0009")])
        self.engine(folder)
        script = ".lake/packages/tollens/verify.sh"
        self.write(self.root, "tools/test_mine.py", FAKE_TEST % ("test_mine", "test_mine"))
        rc, out = self.run_it(script)
        self.assertEqual(rc, 3, out)
        self.assertIn("TOTAL 1 third items", out)
        self.assertNotIn("engine items", out)
        self.assertIn("unit tests: 1 file(s) run\nunit tests of this repository: 2 file(s) run\n", out)
        calls = self.called()
        # the tests of the engine run on the engine; everything else runs on the other repository
        self.assertEqual([c for c in calls if c[1] != self.root], [("test_ablation", folder)])
        for name in ("ids.py", "claims.py", "depth.py", "test_ablation", "test_mine"):
            self.assertIn((name, self.root), calls)
        rc, out = self.run_it(script, RED="test_mine")
        self.assertEqual(rc, 1, out)
        self.assertIn("UNIT-TEST FAIL: tools/test_mine.py (this repository)", out)

    def test_the_map_step_runs_on_the_content_and_can_fail_the_run(self):
        self.engine(self.root)
        self.assertEqual(self.run_it()[0], 3)
        self.assertIn(("map.py", self.root), self.called())
        rc, out = self.run_it(RED="map.py")
        self.assertEqual(rc, 1, out)

    def test_the_step_on_whose_step_it_is_can_fail_the_run(self):
        self.engine(self.root)
        self.assertEqual(self.run_it()[0], 3)
        self.assertIn(("steps.py", self.root), self.called())
        rc, out = self.run_it(RED="steps.py")
        self.assertEqual(rc, 1, out)

    def test_tollens_root_names_the_content(self):
        folder = os.path.join(self.top, "engine")
        self.engine(folder)
        rc, out = self.run_it("engine/verify.sh", cwd=self.top, TOLLENS_ROOT="repo")
        self.assertEqual(rc, 3, out)
        self.assertIn("TOTAL 1 third items", out)


class NoTopicInTheScript(unittest.TestCase):
    def test_verify_sh_names_no_topic(self):
        sys.path.insert(0, HERE)
        import topics
        with open(VERIFY, encoding="utf-8") as f:
            text = f.read()
        found = [t for t in topics.names(os.path.dirname(HERE)) if re.search(r"(?<!\w)%s(?!\w)" % re.escape(t), text)]
        self.assertEqual(found, [])


if __name__ == "__main__":
    unittest.main()
