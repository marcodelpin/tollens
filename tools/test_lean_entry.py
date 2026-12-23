#!/usr/bin/env python3
"""Tests for tools/lean_entry.py (standard library only): python3 -m unittest tools/test_lean_entry.py -v

They read the three Lean tools as they are, so a tool that names the library in a new place fails here."""
import os
import re
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lean_entry  # noqa: E402
import topics  # noqa: E402

TOOLS = ("AxiomAudit", "Ablation", "SameForm")
ENGINE_URL = topics.repo(os.path.dirname(HERE))["url"]


def original(tool):
    with open(os.path.join(HERE, tool + ".lean"), encoding="utf-8") as f:
        return f.read()


def code(text):
    """The text without its comments."""
    return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))


class LeanEntry(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = os.path.realpath(tmp.name)

    def repository(self, library):
        row = ["t", library + "/T", "t/R.md", "t/R.it.md", "T", "items", "standard", "-", "no", "section", "no", "no"]
        with open(os.path.join(self.root, "topics.tsv"), "w", encoding="utf-8") as f:
            f.write("\t".join(topics.FIELDS) + "\n" + "\t".join(row) + "\n")

    def run_tool(self, *args, cwd=None, **env):
        base = {k: v for k, v in os.environ.items() if k != "TOLLENS_ROOT"}
        r = subprocess.run([sys.executable, os.path.join(HERE, "lean_entry.py"), *args], text=True,
                           cwd=cwd or self.root, env={**base, **env}, capture_output=True)
        return r.returncode, r.stdout, r.stderr

    def made(self, tool):
        rc, out, err = self.run_tool(tool)
        self.assertEqual((rc, out), (0, f".lake/lean-entry/{tool}.lean\n"), err)
        with open(os.path.join(self.root, out.strip()), encoding="utf-8") as f:
            return f.read()

    def test_the_library_of_the_engine_changes_nothing(self):
        self.repository("Proofs")
        for tool in TOOLS:
            with self.subTest(tool):
                self.assertEqual(self.made(tool), original(tool))

    def test_the_import_is_the_library_of_topics_tsv(self):
        self.repository("Debates")
        for tool in TOOLS:
            with self.subTest(tool):
                imports = re.findall(r"(?m)^import (.*)$", self.made(tool))
                self.assertIn("Debates", imports)
                self.assertNotIn("Proofs", imports)

    def test_the_audit_names_no_other_library(self):
        self.repository("Debates")
        text = code(self.made("AxiomAudit"))
        self.assertIn("let library : Name := `Debates\n", text)
        self.assertNotIn("Proofs", text)

    def test_the_ablation_keeps_the_core_of_the_engine(self):
        self.repository("Debates")
        text = code(self.made("Ablation"))
        self.assertIn("def libraries : List Name := [`Debates, `Proofs]\n", text)
        self.assertEqual(text.count("Proofs"), 1)
        self.assertIn(f'"{ENGINE_URL}/blob/HEAD/docs/adr/"', text)

    def test_a_tool_without_the_line_is_refused(self):
        for tool in TOOLS:
            for old, _ in lean_entry.lines_to_change(tool, "Debates", ""):
                with self.subTest(tool=tool, line=old):
                    with self.assertRaises(ValueError):
                        lean_entry.entry(tool, original(tool).replace(old + "\n", "\n"), "Debates", "")

    def test_mistakes_print_no_path(self):
        self.repository("Debates")
        for args in ((), ("Other",), ("AxiomAudit", "Ablation")):
            rc, out, _ = self.run_tool(*args)
            self.assertEqual((rc, out), (2, ""))
        self.repository("no-name")
        rc, out, err = self.run_tool("Ablation")
        self.assertEqual((rc, out), (1, ""))
        self.assertIn("no-name", err)

    def test_from_another_folder_the_path_is_absolute(self):
        self.repository("Debates")
        rc, out, _ = self.run_tool("AxiomAudit", cwd=HERE, TOLLENS_ROOT=self.root)
        self.assertEqual((rc, out), (0, os.path.join(self.root, ".lake/lean-entry/AxiomAudit.lean") + "\n"))


if __name__ == "__main__":
    unittest.main()
