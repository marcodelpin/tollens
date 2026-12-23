#!/usr/bin/env python3
"""Tests for tools/claims.py (standard library only): python3 -m unittest tools/test_claims.py -v

The checks that need Lean (copies, controls) are exercised end to end by verify.sh; these tests
cover the parts that decide a verdict from text: declaration scanning, error reasons, the
JSON-to-text conversion, statement normalisation and the control comparison."""
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import claims  # noqa: E402


TOPICS_HEADER = ("topic\tlean\tpage_en\tpage_it\theading\tnoun\ttable\tlaws\tpairs\tcalibration\t"
                 "quotes\tsources\n")
POSITIONS = "stances\tProofs/Stances\tstances/POSITIONS.md\tstances/POSITIONS.it.md\t-\titems\tpositions\t-\tno\tsection\tno\tno\n"
STANDARD = "plain\tProofs/Plain\tplain/README.md\tplain/README.it.md\t-\titems\tstandard\t-\tno\tsection\tno\tno\n"


def msg(line, sev, data, col=0):
    return json.dumps({"pos": {"line": line, "column": col}, "severity": sev, "data": data})


class Declarations(unittest.TestCase):
    def test_namespaces_comments_and_indentation(self):
        text = "\n".join([
            "/- theorem hidden : True := trivial -/",
            "namespace A",
            "-- def alsoHidden := 1",
            "theorem t1 : True := trivial",
            "  theorem indented : True := trivial",
            "section",
            "def d1 : Nat := 1",
            "end",
            "end A",
            "theorem _root_.Top : True := trivial",
            "instance : Inhabited Nat := inferInstance",
        ])
        self.assertEqual(claims.declarations(text),
                         [("theorem", "A.t1"), ("def", "A.d1"), ("theorem", "Top")])


class PremiseNames(unittest.TestCase):
    def test_binders_not_comments_or_defaults(self):
        text = "\n".join([
            "-- (hidden : True)",
            "theorem t (kills : K a) (h1 h2 : P) {impl : Type} (x : Nat := 3) : True := trivial",
            "def f (n : Nat) : Nat := n",
            "example : (fun (y : Nat) => y) 1 = 1 := rfl",
        ])
        names = claims.premise_names(text)
        self.assertTrue({"kills", "h1", "h2", "x", "n", "y"} <= names)
        self.assertNotIn("hidden", names)
        self.assertNotIn("impl", names)


class Reasons(unittest.TestCase):
    def test_reason_classes(self):
        self.assertEqual(claims.reason("omega could not prove the goal:"), "omega")
        self.assertEqual(claims.reason("Type mismatch"), "type-mismatch")
        self.assertEqual(claims.reason("Application type mismatch"), "app-type-mismatch")
        self.assertEqual(claims.reason("Tactic `assumption` failed"), "tactic-assumption")
        self.assertTrue(claims.reason("Unknown identifier `x`").startswith("other:"))


class LeanText(unittest.TestCase):
    def test_info_bare_errors_prefixed_and_lines_cut(self):
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "out.json")
            with open(p, "w", encoding="utf-8") as f:
                f.write("\n".join([
                    msg(3, "information", "'x' does not depend on any axioms"),
                    msg(4, "error", "unsolved goals", 2),
                    msg(9, "information", "copy-check output"),
                    "a crash line that is not JSON",
                ]) + "\n")
            import io
            from contextlib import redirect_stdout
            buf = io.StringIO()
            with redirect_stdout(buf):
                claims.cmd_lean_text(p, "t/snippets/A0001.lean", "5")
            self.assertEqual(buf.getvalue().splitlines(), [
                "'x' does not depend on any axioms",
                "t/snippets/A0001.lean:4:2: error: unsolved goals",
                "a crash line that is not JSON",
            ])

    def test_messages_by_line(self):
        out = msg(7, "information", "a : Nat") + "\n" + msg(7, "warning", "w")
        self.assertEqual(claims.messages(out), {7: [("info", "a : Nat"), ("warning", "w")]})


class Normal(unittest.TestCase):
    def test_aux_names_and_whitespace(self):
        a = "fun x =>  N.prof.match_1.{1} (fun x => R) x"
        b = "fun x => N.prof2.match_1.{1}\n (fun x => R) x"
        self.assertEqual(claims.normal(a), claims.normal(b))

    def test_real_difference_kept(self):
        self.assertNotEqual(claims.normal("forall (a : Act), P a"), claims.normal("forall (b : Act), P b"))


class Controls(unittest.TestCase):
    CTL = "\n".join([
        "theorem twin : True := trivial",
        "-- CONTROL X.1 first",
        "theorem c1 : False := by omega",
        "-- CONTROL X.2 second",
        "theorem c2 : False := by assumption",
    ]) + "\n"

    def run_control(self, out_lines, expected):
        with tempfile.TemporaryDirectory() as d:
            ctl = os.path.join(d, "c.lean")
            out = os.path.join(d, "c.out")
            with open(ctl, "w", encoding="utf-8") as f:
                f.write(self.CTL)
            with open(out, "w", encoding="utf-8") as f:
                f.write("\n".join(out_lines) + "\n")
            old = claims.expected_controls
            claims.expected_controls = lambda: {"X": expected}
            try:
                import io
                from contextlib import redirect_stdout
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = claims.cmd_control("X", ctl, out)
            finally:
                claims.expected_controls = old
            return rc, buf.getvalue().strip()

    GOOD = ["c.lean:3:26: error: omega could not prove the goal:", "c.lean:5:26: error: Tactic `assumption` failed"]
    EXP = [("X.1", "c1", "omega"), ("X.2", "c2", "tactic-assumption")]

    def test_expected_reasons_ok(self):
        self.assertEqual(self.run_control(self.GOOD, self.EXP), (0, "OK"))

    def test_wrong_reason(self):
        rc, text = self.run_control(["c.lean:3:26: error: Type mismatch", self.GOOD[1]], self.EXP)
        self.assertEqual(rc, 1)
        self.assertIn("X.1 fails with [type-mismatch], expected [omega]", text)

    def test_unlisted_block(self):
        rc, text = self.run_control(self.GOOD, self.EXP[:1])
        self.assertEqual(rc, 1)
        self.assertIn("BLOCKS", text)

    def test_block_not_failing(self):
        rc, text = self.run_control(self.GOOD[:1], self.EXP)
        self.assertEqual(rc, 1)
        self.assertIn("X.2 fails with [no error]", text)


class StrictRows(unittest.TestCase):
    """`rows` on a miniature tree: one positions table, one snippet, one library file. Each case
    breaks one row in a way that must make `rows` fail (and so ALL VERIFIED impossible)."""
    HEADER = "/-\n  A0001 (was L1) - A position\n  Verdict: VALID\n\n  Check: `lean stances/snippets/A0001.lean`\n-/\n"
    SNIPPET = HEADER + "theorem X1_holds (kills : True) : True := kills\n"
    LIBRARY = "theorem X1_holds : True := trivial\ntheorem ME1_feticide : True := trivial\n"
    HEAD = ["| # | Position | Verdict | Theorems | Price or condition |", "|---|---|---|---|---|"]
    GOOD = "| A0001 (was L1) | A position | VALID | X1 | none |"

    def run_rows(self, rows, snippet=None, rows_it=None, head=None):
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "stances", "snippets"))
            os.makedirs(os.path.join(d, "Proofs"))
            files = {
                "topics.tsv": TOPICS_HEADER + POSITIONS,
                "ids.tsv": "id\tkind\tthemes\tpath\ttitle\talias\n"
                           "A0001\targument\tstances\tstances/snippets/A0001.lean\tA position\tL1\n",
                "stances/snippets/A0001.lean": snippet or self.SNIPPET,
                "Proofs/Lib.lean": self.LIBRARY,
            }
            for page, body in (("stances/POSITIONS.md", rows),
                               ("stances/POSITIONS.it.md", rows if rows_it is None else rows_it)):
                files[page] = "\n".join(["# Positions", ""] + (head or self.HEAD) + body) + "\n"
            for rel, text in files.items():
                with open(os.path.join(d, rel), "w", encoding="utf-8") as f:
                    f.write(text)
            saved = claims.ROOT
            claims.configure(d)
            try:
                import io
                from contextlib import redirect_stdout
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = claims.cmd_rows()
            finally:
                claims.configure(saved)
            return rc, buf.getvalue()

    def test_good_row_passes(self):
        rc, out = self.run_rows([self.GOOD])
        self.assertEqual(rc, 0, out)

    def test_empty_id_cell_fails(self):
        rc, out = self.run_rows([self.GOOD, "|  | Another position | INCONSISTENT | X1 | none |"])
        self.assertEqual(rc, 1, out)
        self.assertIn("POSITIONS.md:6:", out)

    def test_unknown_theorem_name_fails(self):
        rc, out = self.run_rows(["| A0001 (was L1) | A position | VALID | X1_hlods | none |"])
        self.assertEqual(rc, 1, out)
        self.assertIn("X1_hlods", out)

    def test_code_in_parentheses_with_trailing_text_fails(self):
        row = "| A0001 (was L1) | A position | VALID | X1 | not feticide (ME1, with a clinical premise) |"
        rc, out = self.run_rows([row])
        self.assertEqual(rc, 1, out)
        self.assertIn("ME1", out)

    def test_header_verdict_differs_from_row_fails(self):
        # the row qualifies the verdict, the header gives it bare (A0026, A0004)
        row = "| A0001 (was L1) | A position | VALID with an added premise (X1) | X1 | none |"
        rc, out = self.run_rows([row])
        self.assertEqual(rc, 1, out)
        self.assertIn("differs from the header `Verdict:`", out)

    def test_wrapped_header_verdict_equal_to_row_passes(self):
        snippet = self.SNIPPET.replace("Verdict: VALID\n", "Verdict: VALID with an added\n  premise (X1)\n")
        row = "| A0001 (was L1) | A position | VALID with an added premise (X1) | X1 | none |"
        rc, out = self.run_rows([row], snippet)
        self.assertEqual(rc, 0, out)

    def test_verdict_cell_without_keyword_fails(self):
        snippet = self.SNIPPET.replace("Verdict: VALID", "Verdict: variants of X1")
        rc, out = self.run_rows(["| A0001 (was L1) | A position | variants of X1 | X1 | none |"], snippet)
        self.assertEqual(rc, 1, out)
        self.assertIn("no verdict keyword", out)

    def test_header_check_path_not_own_path_fails(self):
        # the removed alias file name (stances/snippets/L1.lean)
        snippet = self.SNIPPET.replace("snippets/A0001.lean", "snippets/L1.lean")
        rc, out = self.run_rows([self.GOOD], snippet)
        self.assertEqual(rc, 1, out)
        self.assertIn("not the snippet's own path", out)

    def test_header_without_check_line_fails(self):
        snippet = self.SNIPPET.replace("  Check: `lean stances/snippets/A0001.lean`\n", "")
        rc, out = self.run_rows([self.GOOD], snippet)
        self.assertEqual(rc, 1, out)
        self.assertIn("no `Check:", out)

    # tables are read the way a GFM renderer reads them (a row may be indented by up to three
    # spaces or lack its leading pipe; a header whose cell count differs from its delimiter row
    # is not a table)
    def test_indented_row_with_empty_id_fails(self):
        rc, out = self.run_rows([self.GOOD, "  |  | Another position | INCONSISTENT | no_such_theorem | |"])
        self.assertEqual(rc, 1, out)
        self.assertIn("POSITIONS.md:6:", out)

    def test_row_without_leading_pipe_fails(self):
        rc, out = self.run_rows([self.GOOD, "Another position | INCONSISTENT | X1 | none"])
        self.assertEqual(rc, 1, out)
        self.assertIn("POSITIONS.md:6:", out)

    def test_header_with_short_delimiter_is_not_a_table(self):
        head = [self.HEAD[0], "|---|---|"]
        rc, out = self.run_rows([self.GOOD], head=head)
        self.assertEqual(rc, 1, out)
        self.assertIn("outside a table", out)

    def test_indented_row_inside_table_is_checked(self):
        rc, out = self.run_rows(["   " + self.GOOD.replace("| X1 |", "| X1_hlods |")])
        self.assertEqual(rc, 1, out)
        self.assertIn("X1_hlods", out)

    # every member of a range and every qualifier of a name must resolve
    def test_theorem_range_with_unknown_member_fails(self):
        rc, out = self.run_rows(["| A0001 (was L1) | A position | VALID | X1-X999 | none |"])
        self.assertEqual(rc, 1, out)
        self.assertIn("X999", out)

    def test_theorem_range_of_declared_members_passes(self):
        snippet = self.SNIPPET + "theorem X2_holds : True := trivial\n"
        rc, out = self.run_rows(["| A0001 (was L1) | A position | VALID | X1-X2 | none |"], snippet)
        self.assertEqual(rc, 0, out)

    def test_unknown_namespace_fails(self):
        snippet = self.SNIPPET.replace("theorem X1_holds", "namespace Ns\ntheorem X1_holds") + "end Ns\n"
        rc, out = self.run_rows(["| A0001 (was L1) | A position | VALID | TypoNamespace.X1 | none |"], snippet)
        self.assertEqual(rc, 1, out)
        self.assertIn("TypoNamespace.X1", out)
        rc, out = self.run_rows(["| A0001 (was L1) | A position | VALID | Ns.X1 | none |"], snippet)
        self.assertEqual(rc, 0, out)

    # a qualified name is a contiguous suffix of the declared one: `Classics.spinoza_p7` does not
    # name `Classics.Spinoza.spinoza_p7`, which needs `Spinoza.` or `Classics.Spinoza.`
    def test_qualifier_skipping_a_namespace_fails(self):
        snippet = self.SNIPPET.replace("theorem X1_holds", "namespace Outer\nnamespace Inner\ntheorem X1_holds") \
            + "end Inner\nend Outer\n"
        rc, out = self.run_rows(["| A0001 (was L1) | A position | VALID | Outer.X1 | none |"], snippet)
        self.assertEqual(rc, 1, out)
        self.assertIn("Outer.X1", out)
        for good in ("Inner.X1", "Outer.Inner.X1", "X1"):
            rc, out = self.run_rows(["| A0001 (was L1) | A position | VALID | %s | none |" % good], snippet)
            self.assertEqual(rc, 0, good + ": " + out)

    # the Italian verdict says what the English one says, qualifiers included
    def test_italian_verdict_without_qualifier_fails(self):
        snippet = self.SNIPPET.replace("Verdict: VALID", "Verdict: VALID with an added premise (X1)")
        en = "| A0001 (was L1) | A position | VALID with an added premise (X1) | X1 | none |"
        it = "| A0001 (era L1) | Una posizione | VALID | X1 | nessuno |"
        rc, out = self.run_rows([en], snippet, rows_it=[it])
        self.assertEqual(rc, 1, out)
        self.assertIn("POSITIONS.it.md", out)
        ok = "| A0001 (era L1) | Una posizione | VALIDO con una premessa aggiunta (X1) | X1 | nessuno |"
        rc, out = self.run_rows([en], snippet, rows_it=[ok])
        self.assertEqual(rc, 0, out)

    # the letters of a code are not a qualifier: an Italian cell cut to `VALID (CN1)` is bare
    def test_italian_verdict_cut_to_its_code_fails(self):
        snippet = self.SNIPPET.replace("Verdict: VALID", "Verdict: VALID with an added premise (CN1)") \
            .replace("X1_holds", "CN1_holds")
        en = "| A0001 (was L1) | A position | VALID with an added premise (CN1) | CN1 | none |"
        ok = "| A0001 (era L1) | Una posizione | VALIDO con una premessa aggiunta (CN1) | CN1 | nessuno |"
        rc, out = self.run_rows([en], snippet, rows_it=[ok])
        self.assertEqual(rc, 0, out)
        for cut in ("VALID (CN1)", "VALID (CN1 e CN1)"):
            it = "| A0001 (era L1) | Una posizione | %s | CN1 | nessuno |" % cut
            rc, out = self.run_rows([en], snippet, rows_it=[it])
            self.assertEqual(rc, 1, cut + ": " + out)
            self.assertIn("qualified", out)

    # each verdict of a cell carries its own qualifier: a qualifier left on the first verdict does
    # not cover a second verdict cut to its code
    def test_one_qualifier_does_not_cover_another_verdict(self):
        verdict = "VALID with an added premise (X1); INVALID from incidence alone (X2)"
        snippet = self.SNIPPET.replace("Verdict: VALID", "Verdict: " + verdict) \
            + "theorem X2_fails (kills : True) : True := kills\n"
        en = "| A0001 (was L1) | A position | %s | X1, X2 | none |" % verdict
        it = "| A0001 (era L1) | Una posizione | %s | X1, X2 | nessuno |"
        ok = it % "VALIDO con una premessa aggiunta (X1); INVALIDO dalla sola incidenza (X2)"
        rc, out = self.run_rows([en], snippet, rows_it=[ok])
        self.assertEqual(rc, 0, out)
        rc, out = self.run_rows([en], snippet, rows_it=[it % "VALIDO con una premessa aggiunta (X1); INVALID (X2)"])
        self.assertEqual(rc, 1, out)
        self.assertIn("qualified", out)

    # `or` between two codes is the Italian `o` / `oppure`: neither is a qualifier, both join codes
    def test_or_between_codes_matches_in_both_languages(self):
        snippet = self.SNIPPET.replace("Verdict: VALID", "Verdict: VALID (X1 or X2)") \
            + "theorem X2_holds (kills : True) : True := kills\n"
        en = "| A0001 (was L1) | A position | VALID (X1 or X2) | X1, X2 | none |"
        for cell in ("VALIDO (X1 o X2)", "VALIDO (X1 oppure X2)"):
            it = "| A0001 (era L1) | Una posizione | %s | X1, X2 | nessuno |" % cell
            rc, out = self.run_rows([en], snippet, rows_it=[it])
            self.assertEqual(rc, 0, cell + ": " + out)
        self.assertEqual(claims.verdict_signature("VALID (X1 or X2)")["names"], ("X1", "X2"))
        self.assertEqual(claims.verdict_signature("VALID or INVALID"),
                         claims.verdict_signature("VALIDO o INVALIDO"))

    # the Theorems cells of the two languages cite the same theorems (order aside)
    def test_italian_theorems_cell_differs_fails(self):
        snippet = self.SNIPPET + "theorem ME1_feticide (kills : True) : True := kills\n"
        en = "| A0001 (was L1) | A position | VALID | X1, ME1 | none |"
        it = "| A0001 (era L1) | Una posizione | VALIDO | %s | nessuno |"
        rc, out = self.run_rows([en], snippet, rows_it=[it % "ME1, X1"])
        self.assertEqual(rc, 0, out)
        rc, out = self.run_rows([en], snippet, rows_it=[it % "ME1"])
        self.assertEqual(rc, 1, out)
        self.assertIn("Theorems cell differs from the English row", out)

    def test_renamed_verdict_and_theorems_headers_fail(self):
        head = ["| # | Position | Outcome | Proofs | Price or condition |", "|---|---|---|---|---|"]
        rc, out = self.run_rows(["| A0001 (was L1) | A position |  | X1 | none |"], head=head)
        self.assertEqual(rc, 1, out)
        self.assertIn("no verdict column", out)


class SummaryVerdicts(unittest.TestCase):
    """Where the verdict cell also carries theorem names (every `standard` table)
    the header `Verdict:` is a summary: it must name the same verdict keywords as the cell."""

    def test_keyword_sets(self):
        cell = "INCONSISTENT: ... (`t1`); CONSISTENT: Va alone (`t2`)"
        self.assertEqual(claims.verdict_keywords(cell), {"INCONSISTENT", "CONSISTENT"})
        self.assertEqual(claims.verdict_keywords("INCONSISTENTE: ...; VALIDO"), {"INCONSISTENT", "VALID"})
        self.assertEqual(claims.verdict_keywords("model (`m`)"), set())
        probs = claims.header_problems("p.md", 1, "A0062", "c/snippets/A0062.lean",
                                       "/-\n  Verdict: INCONSISTENT; Va alone has a model\n"
                                       "  Reading: x: y\n  Check: `lean c/snippets/A0062.lean`\n-/\n",
                                       cell, exact=False)
        self.assertEqual(len(probs), 1, probs)
        self.assertIn("names ['CONSISTENT', 'INCONSISTENT']", probs[0])


class ControlClaims(unittest.TestCase):
    """The claim column of tools/controls.tsv (ADR 0001 rule 2) on a miniature tree: one argument,
    one snippet, one control. Each case breaks the claim of one block."""
    SNIPPET = "theorem p_valid (h : True) : True := h\ntheorem p_needs_h : Not False := id\n"
    TWIN = "theorem rule_twin : IIA rule := trivial\n"

    def run_claims(self, rows, control):
        with tempfile.TemporaryDirectory() as d:
            for sub in ("classics/snippets", "classics/controls", "tools"):
                os.makedirs(os.path.join(d, sub))
            files = {
                "ids.tsv": "id\tkind\tthemes\tpath\ttitle\talias\n"
                           "A0001\targument\tclassics\tclassics/snippets/A0001.lean\tAn argument\tK1\n",
                "classics/snippets/A0001.lean": self.SNIPPET,
                "classics/controls/A0001_control.lean": control,
                "tools/controls.tsv": "id\tblock\tdeclaration\treason\tclaim\n"
                                      + "".join("\t".join(r) + "\n" for r in rows),
            }
            for rel, text in files.items():
                with open(os.path.join(d, rel), "w", encoding="utf-8") as f:
                    f.write(text)
            saved = claims.ROOT
            claims.ROOT = d
            try:
                import io
                from contextlib import redirect_stdout
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = claims.cmd_control_claims()
            finally:
                claims.ROOT = saved
            return rc, buf.getvalue()

    DROP = "-- CONTROL A0001.1 p_valid: drop premise \"h\" (p_needs_h is a countermodel)\n" \
           "theorem p_valid_control : True := by omega\n"

    def test_model_declared_passes_and_counts(self):
        rc, out = self.run_claims([("A0001", "A0001.1", "p_valid_control", "omega", "model:p_needs_h")],
                                  self.DROP)
        self.assertEqual(rc, 0, out)
        self.assertIn("0 blocks proof-only", out)
        self.assertIn("1 blocks model:<declaration>", out)

    def test_model_not_declared_fails(self):
        control = self.DROP.replace("p_needs_h", "p_needs_hh")
        rc, out = self.run_claims([("A0001", "A0001.1", "p_valid_control", "omega", "model:p_needs_hh")],
                                  control)
        self.assertEqual(rc, 1)
        self.assertIn("model `p_needs_hh` is declared in neither", out)

    def test_necessity_claimed_without_model_fails(self):
        rc, out = self.run_claims([("A0001", "A0001.1", "p_valid_control", "omega", "proof-only")],
                                  self.DROP)
        self.assertEqual(rc, 1)
        self.assertIn("claim column says proof-only", out)

    def test_model_word_without_declaration_fails(self):
        control = "-- CONTROL A0001.1 p_valid: drop premise \"h\" (a model: see another row)\n" \
                  "theorem p_valid_control : True := by omega\n"
        rc, out = self.run_claims([("A0001", "A0001.1", "p_valid_control", "omega", "proof-only")], control)
        self.assertEqual(rc, 1)
        self.assertIn("claim column says proof-only", out)

    def test_proof_only_plain_drop_passes(self):
        control = "-- CONTROL A0001.1 p_valid: drop premise \"h\"\ntheorem p_valid_control : True := by omega\n"
        rc, out = self.run_claims([("A0001", "A0001.1", "p_valid_control", "omega", "proof-only")], control)
        self.assertEqual(rc, 0, out)

    def test_unknown_claim_value_fails(self):
        rc, out = self.run_claims([("A0001", "A0001.1", "p_valid_control", "omega", "necessary")], self.DROP)
        self.assertEqual(rc, 1)
        self.assertIn("neither proof-only nor model:", out)

    def test_twin_with_other_property_fails(self):
        control = self.TWIN + "-- CONTROL A0001.1 rule: claim that the rule is also transitive\n" \
                              "theorem rule_control : Transitive rule := by decide\n"
        rc, out = self.run_claims([("A0001", "A0001.1", "rule_control", "decide", "proof-only")], control)
        self.assertEqual(rc, 1)
        self.assertIn("twin `rule_twin` proves ['IIA'], the block asserts ['Transitive']", out)

    def test_twin_with_same_property_passes(self):
        control = self.TWIN + "-- CONTROL A0001.1 rule: claim IIA of the other rule\n" \
                              "theorem rule_control : Not (IIA other) := by decide\n"
        rc, out = self.run_claims([("A0001", "A0001.1", "rule_control", "decide", "proof-only")], control)
        self.assertEqual(rc, 0, out)

    def test_block_with_a_later_declaration_fails(self):
        # codex: s5_control proves its claim, a later `example : False := by decide` supplies the
        # expected error; the block must end with its control declaration
        control = self.TWIN + "-- CONTROL A0001.1 rule: claim IIA of the other rule\n" \
                              "theorem rule_control : IIA other := trivial\n" \
                              "example : False := by decide\n"
        rc, out = self.run_claims([("A0001", "A0001.1", "rule_control", "decide", "proof-only")], control)
        self.assertEqual(rc, 1, out)
        self.assertIn("does not end with its control declaration", out)

    def test_helper_before_the_control_declaration_passes(self):
        control = self.TWIN + "-- CONTROL A0001.1 rule: claim IIA of the other rule\n" \
                              "def other : Nat := 1\n" \
                              "theorem rule_control : Not (IIA other) := by decide\n"
        rc, out = self.run_claims([("A0001", "A0001.1", "other", "decide", "proof-only")], control)
        self.assertEqual(rc, 0, out)

    def test_twin_of_replaced_object_passes_only_on_replace(self):
        twin = "theorem r_twin : Not (reachA 1 1) := trivial\n"
        body = "theorem r_control : Not (reachB 1 1) := by omega\n"
        ok = twin + "-- CONTROL A0001.1 r: replace instruments A by B\n" + body
        bad = twin + "-- CONTROL A0001.1 r: claim it for B\n" + body
        row = [("A0001", "A0001.1", "r_control", "omega", "proof-only")]
        self.assertEqual(self.run_claims(row, ok)[0], 0)
        self.assertEqual(self.run_claims(row, bad)[0], 1)


class Hypotheses(unittest.TestCase):
    def test_hypotheses_not_vocabulary(self):
        text = ("theorem T1_x (P Q : Act -> Prop) (a : Act) {b : Act} (n : Nat)\n"
                "    (rule : forall b, P b -> Q b) (fact : P a) (lt : n < 3) : Q a := rule a fact\n")
        self.assertEqual(claims.theorem_hypotheses(text, "T1_x"), ["rule", "fact", "lt"])
        self.assertIsNone(claims.theorem_hypotheses(text, "T2"))

    def test_proof_of_a_proposition_is_a_hypothesis(self):
        # A0023: `(aborted : Aborted)` is a proof the theorem applies, Aborted being a Prop
        text = ("theorem AF1_x\n    (HasStatus WillBecomePerson Aborted : Prop)\n"
                "    (prevents : Aborted -> Not WillBecomePerson)\n    (aborted : Aborted) : Not HasStatus := by\n"
                "  exact absurd (prevents aborted) id\n")
        self.assertEqual(claims.theorem_hypotheses(text, "AF1_x"), ["prevents", "aborted"])
        # a Prop declared at file level counts as well; an object of a type does not
        text = "def Raining : Prop := True\ntheorem T3 (r : Raining) (a : Act) : True := trivial\n"
        self.assertEqual(claims.theorem_hypotheses(text, "T3"), ["r"])
        # a function symbol is vocabulary; an implication between propositions in scope is not
        text = "theorem T4 (P Q : Prop) (f : Act -> Nat) (pq : P -> Q) (np : P -> False) : True := trivial\n"
        self.assertEqual(claims.theorem_hypotheses(text, "T4"), ["pq", "np"])

    def test_theorem_behind_a_modifier_or_attribute(self):
        for prefix in ("protected theorem", "@[simp] theorem", "noncomputable theorem"):
            text = f"{prefix} T5 (P : Prop) (p : P) : P := p\n"
            self.assertEqual(claims.theorem_hypotheses(text, "T5"), ["p"], prefix)


def live_output(command):
    """stdout of a claims.py command run on the repository itself."""
    import io
    from contextlib import redirect_stdout
    buf = io.StringIO()
    with redirect_stdout(buf):
        command()
    return buf.getvalue()


def live_text(rel):
    with open(os.path.join(claims.ROOT, rel), encoding="utf-8") as f:
        return " ".join(f.read().split())


def between(text, start, end):
    i = text.index(start)
    return text[i:text.index(end, i + len(start))]


class ReadmeAgreesWithTools(unittest.TestCase):
    """The README and ADR 0002 state what the tools print on the repository itself."""

    def test_coverage_count_is_the_tool_output(self):
        out = live_output(claims.cmd_coverage)
        n = re.search(r"premise coverage total: .*?(\d+) never named", out).group(1)
        self.assertIn(f"finds {n} hypotheses of cited theorems", live_text("README.md"))
        self.assertIn(f"trova {n} ipotesi dei teoremi citati", live_text("README.it.md"))

    def test_both_kinds_of_control_are_described(self):
        out = live_output(claims.cmd_control_claims)
        models = int(re.search(r"(\d+) blocks model:", out).group(1))
        if not models:
            self.skipTest("no model: control block")
        # with model: blocks present, a rejected control is not said to show premise use in general
        parts = {
            "README.md": between(live_text("README.md"), "**Lean** checks", "**`verify.sh`**"),
            "README.it.md": between(live_text("README.it.md"), "**Lean** verifica", "**`verify.sh`**"),
            "docs/adr/0002-verifier-scope.md":
                between(live_text("docs/adr/0002-verifier-scope.md"), "2. **Lean", "3. **"),
            "docs/adr/0002-verifier-scope.it.md":
                between(live_text("docs/adr/0002-verifier-scope.it.md"), "2. **Lean", "3. **"),
        }
        for rel, text in parts.items():
            self.assertIn("`proof-only`", text, rel)
            self.assertIn("`model:`", text, rel)
            self.assertNotIn("every negative control is rejected, so the proof uses", text, rel)
            self.assertNotIn("a rejected control shows that the proof uses", text, rel)

    def test_a_proof_only_control_may_reverse_a_form(self):
        # a proof-only block whose control states no hypothesis and whose marker names a published
        # theorem with no hypothesis (a computed fact) removes no premise: the prose must say so
        args, closed = claims.arguments(), []
        for aid, blocks in sorted(claims.expected_controls().items()):
            topic = args[aid][0]
            ctl = claims.read(f"{topic}/controls/{aid}_control.lean")
            snip = claims.read(claims.snippet_path(topic, aid))
            names = {n.split(".")[-1] for _, n in claims.declarations(snip)}
            for label, decl, _, claim in blocks:
                if claim != "proof-only" or claims.theorem_hypotheses(ctl, decl.split(".")[-1]) != []:
                    continue
                cited = [w for w in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", claims.marker_text(ctl, label) or "")
                         if w in names]
                if cited and claims.theorem_hypotheses(snip, cited[0]) == []:
                    closed.append(label)
        if not closed:
            self.skipTest("every proof-only control removes a premise")
        wording = {
            "README.md": ("uses the premise the control removes", "the opposite form it asserts"),
            "README.it.md": ("usa la premessa che il controllo toglie", "la forma opposta che afferma"),
            "docs/adr/0002-verifier-scope.md": ("uses the premise it removes", "the opposite form it asserts"),
            "docs/adr/0002-verifier-scope.it.md": ("usa la premessa che toglie", "la forma opposta che afferma"),
        }
        for rel, (gone, named) in wording.items():
            self.assertNotIn(gone, live_text(rel), f"{rel}: {len(closed)} proof-only blocks remove no premise")
            self.assertIn(named, live_text(rel), rel)

    def test_the_known_limits_are_listed(self):
        # one phrase per limit of the pattern checks (ADR 0002, decision 7), in both languages
        limits = {
            "README.md": ["spell each name the same way", "serial comma", "any word follows its keyword",
                          "comment line of its own", "`[fcat]`", "`L2212-1`", "`243A-243C`",
                          "`dalla 13a alla 20a settimana`", "at least one of its tests runs"],
            "README.it.md": ["scrivere ogni nome allo stesso modo", "virgola seguita da congiunzione",
                             "una parola qualsiasi segue la sua parola chiave", "riga di commento a s\u00e9",
                             "`[fcat]`", "`L2212-1`", "`243A-243C`", "`dalla 13a alla 20a settimana`",
                             "almeno uno dei suoi test viene eseguito"],
        }
        for rel, phrases in limits.items():
            for phrase in phrases:
                self.assertIn(phrase, live_text(rel), rel)
        for rel in ("docs/adr/0002-verifier-scope.md", "docs/adr/0002-verifier-scope.it.md"):
            self.assertIn("7. **", live_text(rel), rel)


class SplitRepository(unittest.TestCase):
    """A repository that holds its own topics and library (`Debates`) and has the engine only as a
    Lake dependency; the tool of the engine runs from its root."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = self.tmp.name
        self.put("topics.tsv", TOPICS_HEADER + STANDARD.replace("Proofs/", "Debates/"))
        self.put("repo.tsv", "name\tx\nurl\thttps://example.org/x\nid_floor\t5000\n"
                             "elsewhere\t.lake/packages/tollens/ids.tsv\n")
        self.put("ids.tsv", "id\tkind\tthemes\tpath\ttitle\talias\n"
                            "A5000\targument\tplain\tplain/snippets/A5000.lean\tAn argument\t\n")
        self.put(".lake/packages/tollens/ids.tsv", "id\tkind\tthemes\tpath\ttitle\talias\tdepth\treview\t"
                 "status_note\nA0074\targument\tz\tz/snippets/A0074.lean\tt\t\t4\tlean\t\n")
        self.put(".lake/packages/tollens/repo.tsv", "name\ty\nurl\thttps://example.org/y\nid_floor\t0\n"
                                                    "elsewhere\t-\n")
        self.put(".lake/packages/tollens/Proofs/Core/Basic.lean", "theorem core_fact : True := trivial\n")
        self.put(".lake/packages/tollens/Proofs/Other/B.lean", "theorem other_topic : True := trivial\n")
        self.put("Debates/Plain/A.lean", "theorem own_fact : True := trivial\n")
        self.put("plain/snippets/A5000.lean", "/-\n  Verdict: VALID\n\n  Check: `lean plain/snippets/A5000.lean`\n"
                                              "-/\ntheorem t : True := trivial\n")
        self.table("a claim")

    def put(self, rel, text):
        path = os.path.join(self.root, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)

    def table(self, claim, more=""):
        for page in ("plain/README.md", "plain/README.it.md"):
            self.put(page, "# T\n\n| id | claim | verdict |\n|---|---|---|\n"
                           f"| A5000 | {claim} | VALID (`t`) |\n{more}")

    def run_tool(self, *args):
        env = {k: v for k, v in os.environ.items() if k != "TOLLENS_ROOT"}
        r = subprocess.run([sys.executable, os.path.join(HERE, "claims.py"), *args], cwd=self.root,
                           text=True, capture_output=True, env=env)
        self.assertNotIn("Traceback", r.stderr)
        return r.returncode, r.stdout + r.stderr

    def test_reads_the_repository_it_is_run_from(self):
        self.assertEqual(self.run_tool("rows"), (0, "rows: 1 arguments, 0 problem(s)\n"))

    def test_names_of_the_library_and_of_the_core_are_known(self):
        for name in ("own_fact", "core_fact"):
            self.table(f"see `{name}`")
            rc, out = self.run_tool("rows")
            self.assertEqual(rc, 1, out)
            self.assertIn(f"A5000 cites {name}, which its snippet", out)
        # another topic of the engine is no part of this repository's library
        self.table("see `other_topic`")
        self.assertEqual(self.run_tool("rows")[0], 0)

    def test_copy_check_imports_the_library_of_the_repository(self):
        work = os.path.join(self.root, "work")
        self.assertEqual(self.run_tool("copies-prepare", work)[0], 0)
        with open(os.path.join(work, "Library.lean"), encoding="utf-8") as f:
            self.assertEqual(f.read().splitlines()[0], "import Debates")

    def test_an_id_of_the_other_repository_in_prose_only(self):
        self.table("the reply to A0074")
        self.assertEqual(self.run_tool("rows")[0], 0)
        self.table("a claim", "| A0074 | a claim | VALID |\n")
        rc, out = self.run_tool("rows")
        self.assertEqual(rc, 1)
        self.assertIn("A0074 is published but is not an argument of ids.tsv", out)

    def test_an_unreadable_configuration_fails(self):
        self.put("topics.tsv", "topic\n")
        rc, out = self.run_tool("rows")
        self.assertEqual(rc, 1)
        self.assertIn("topics.tsv:1", out)


if __name__ == "__main__":
    unittest.main()
