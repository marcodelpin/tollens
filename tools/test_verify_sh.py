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


if __name__ == "__main__":
    unittest.main()
