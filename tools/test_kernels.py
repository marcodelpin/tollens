#!/usr/bin/env python3
"""tools/kernels.py accepts a complete report and refuses every way in which one can be incomplete.
Standard library only, no Lean: python3 -m unittest tools/test_kernels.py -v"""
import contextlib
import copy
import io
import json
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kernels  # noqa: E402

GOOD = {
    "version": "0.1.0", "sandboxed": True, "judgement": "accepted",
    "report": {
        "resolve_dependencies": {"judgement": "success"},
        "build_report": {"judgement": "success"},
        "check_axioms": {"judgement": "success"},
        "kernel_reports": {name: {"judgement": "success"} for name in kernels.EXPECTED},
    },
}


def run(args):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        rc = kernels.main(args)
    return rc, out.getvalue(), err.getvalue()


class Kernels(unittest.TestCase):
    def test_complete_report(self):
        self.assertEqual(kernels.problems(GOOD), [])

    def test_each_checker_must_be_there_and_succeed(self):
        for name in kernels.EXPECTED:
            with self.subTest(name):
                missing = copy.deepcopy(GOOD)
                del missing["report"]["kernel_reports"][name]
                self.assertEqual(kernels.problems(missing), [f"{name}: not in the report"])
                failed = copy.deepcopy(GOOD)
                failed["report"]["kernel_reports"][name]["judgement"] = "failure"
                self.assertEqual(len(kernels.problems(failed)), 1)

    def test_each_step_must_be_there_and_succeed(self):
        for name in kernels.STEPS:
            with self.subTest(name):
                missing = copy.deepcopy(GOOD)
                del missing["report"][name]
                self.assertEqual(kernels.problems(missing), [f"{name}: not in the report"])
                failed = copy.deepcopy(GOOD)
                failed["report"][name]["judgement"] = "failure"
                self.assertEqual(len(kernels.problems(failed)), 1)

    def test_a_new_checker_that_fails_counts(self):
        more = copy.deepcopy(GOOD)
        more["report"]["kernel_reports"]["another"] = {"judgement": "failure"}
        self.assertEqual(len(kernels.problems(more)), 1)

    def test_not_accepted(self):
        bad = copy.deepcopy(GOOD)
        bad["judgement"] = "rejected"
        self.assertEqual(len(kernels.problems(bad)), 1)

    def test_sandbox(self):
        outside = copy.deepcopy(GOOD)
        outside["sandboxed"] = False
        self.assertEqual(kernels.problems(outside), ["lake check ran outside its sandbox"])
        self.assertEqual(kernels.problems(outside, need_sandbox=False), [])

    def test_empty_reports(self):
        for report in ({}, [], None, {"report": None}, {"report": {"kernel_reports": []}}):
            with self.subTest(report):
                self.assertTrue(kernels.problems(report))

    def test_command_line(self):
        with tempfile.TemporaryDirectory() as d:
            good, broken, empty = (os.path.join(d, n) for n in ("good.json", "broken.json", "empty.json"))
            with open(good, "w", encoding="utf-8") as f:
                json.dump(GOOD, f)
            with open(broken, "w", encoding="utf-8") as f:
                f.write("bwrap: no permission")
            with open(empty, "w", encoding="utf-8"):
                pass
            rc, out, _ = run([good])
            self.assertEqual(rc, 0)
            for name in kernels.EXTERNAL:
                self.assertIn(name, out)
            self.assertEqual(run([broken])[0], 1)
            self.assertEqual(run([empty])[0], 1)
            self.assertEqual(run([os.path.join(d, "absent.json")])[0], 1)
            self.assertEqual(run([])[0], 2)

    def test_the_pages_name_the_same_checkers(self):
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        for page in ("0001-verifier-contract.md", "0001-verifier-contract.it.md"):
            with open(os.path.join(root, "docs", "adr", page), encoding="utf-8") as f:
                text = f.read()
            for name in kernels.EXTERNAL:
                self.assertIn(f"`{name}`", text, page)


if __name__ == "__main__":
    unittest.main()
