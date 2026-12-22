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
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY = os.path.join(os.path.dirname(HERE), "verify.sh")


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
            script = 'PYTHON="%s"; WORK=/nonexistent; id=A0001; ctl=x; snip=x; nl=1\n%s\n' % (fake, body)
            r = subprocess.run(["bash", "-c", script], capture_output=True, text=True)
            return r.stdout

    def test_control_ok_with_crlf_is_rejected_not_wrong_reason(self):
        lines = verify_lines(r'why=\$\("\$PYTHON" tools/claims.py control')
        lines += verify_lines(r'\[ "\$why" = OK \]')
        self.assertEqual(len(lines), 2, lines)
        body = "c=REJECTED\n" + "\n".join(lines) + '\necho "$c"'
        self.assertEqual(self.run_bash(body, "OK\r\n").strip(), "REJECTED")

    def test_lean_text_output_has_no_cr(self):
        lines = verify_lines(r'out=\$\("\$PYTHON" tools/claims.py lean-text')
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
        import sys
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "tools"))
            for name, body in tests.items():
                with open(os.path.join(d, "tools", name), "w", encoding="utf-8") as f:
                    f.write("import unittest\nclass T(unittest.TestCase):\n    def test_x(self):\n"
                            "        %s\n" % body)
            script = 'PYTHON="%s"; all_ok=1\n%s\necho "all_ok=$all_ok"\n' % (sys.executable, self.step())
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
        import sys
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "tools"))
            for name, body in files.items():
                with open(os.path.join(d, "tools", name), "w", encoding="utf-8") as f:
                    f.write(body)
            script = 'PYTHON="%s"; all_ok=1\n%s\necho "all_ok=$all_ok"\n' % (sys.executable, self.step())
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


class TopicTotalsGate(unittest.TestCase):
    """Every topic block's TOTAL line is followed by the gate that clears all_ok: a negative
    control that compiles in any topic makes ALL VERIFIED impossible."""

    def test_every_total_line_is_gated(self):
        gate = '{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0'
        with open(VERIFY, encoding="utf-8") as f:
            lines = [l.strip() for l in f]
        totals = [i for i, l in enumerate(lines) if re.match(r'echo "TOTAL \$total ', l)]
        self.assertGreaterEqual(len(totals), 10, totals)
        ungated = [lines[i] for i in totals if i + 1 >= len(lines) or lines[i + 1] != gate]
        self.assertEqual(ungated, [])

    @unittest.skipUnless(shutil.which("bash"), "bash not found")
    def test_an_accepted_control_in_a_new_topic_clears_all_ok(self):
        with open(VERIFY, encoding="utf-8") as f:
            text = f.read()
        start = text.index('echo "== End of life =="')
        end = text.index("# --- every snippet declaration must be the library declaration")
        block = text[start:end]
        # a fake check_id: every item compiles its snippet; the control of rulings is ACCEPTED
        script = ('all_ok=1; EOL_IDS=a; FREEWILL_IDS=b; RULING_IDS=c; ANIMAL_IDS=d; EDIT_IDS=e; ISOUGHT_IDS=f; IDENTITY_IDS=g; KNOWLEDGE_IDS=h; CALC_IDS=i\n'
                  'check_id() { total=$((total+1)); snip_ok=$((snip_ok+1)); '
                  '[ "$2" = rulings ] || ctl_ok=$((ctl_ok+1)); }\n%s\necho "all_ok=$all_ok"\n' % block)
        r = subprocess.run(["bash", "-c", script], capture_output=True, text=True)
        self.assertIn("all_ok=0", r.stdout)


if __name__ == "__main__":
    unittest.main()
