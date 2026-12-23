#!/usr/bin/env python3
"""Tests for tools/map.py (standard library only): python3 -m unittest tools/test_map.py -v

tools/testdata/map is a small repository: two editorials of tollens-debates, ten theorems, three clashes. Every
test works on a copy; most plant one mistake and ask the tool to name it."""
import contextlib
import io
import json
import os
import re
import shutil
import sys
import tempfile
import unittest
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import map as tool  # noqa: E402
import topics as config  # noqa: E402

MAP, REPORT, LIST = "editorials/map.tsv", "tools/ablation-report.tsv", "tools/ablation.tsv"
MADE = ["editorials/MAP.md", "editorials/MAP.it.md", "editorials/map.argdown", "docs/map.json"]
VERDICT_WORDS = re.compile(r"\b(?:true|false|wrong|refuted|ver[oaie]|fals[oaie]|sbagliat[oaie]|confutat[oaie])\b", re.I)


class Base(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = os.path.join(self.tmp.name, "repo")
        shutil.copytree(os.path.join(HERE, "testdata", "map"), self.root)

    def read(self, rel):
        with open(os.path.join(self.root, rel), encoding="utf-8") as fh:
            return fh.read()

    def write(self, rel, text):
        with open(os.path.join(self.root, rel), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text)

    def change(self, rel, old, new, count=1):
        text = self.read(rel)
        self.assertIn(old, text)
        self.write(rel, text.replace(old, new, count))

    def run_tool(self, *args):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = tool.main([*args, self.root])
        self.out = out.getvalue()
        return code

    def fails(self, *words):
        """the mistake stops the check and the writing, and nothing is written"""
        before = {rel: self.read(rel) for rel in MADE if os.path.exists(os.path.join(self.root, rel))}
        for args in ([], ["--write"]):
            self.assertEqual(self.run_tool(*args), 1, self.out)
            for w in words:
                self.assertIn(w, self.out)
        self.assertEqual(before, {rel: self.read(rel) for rel in MADE if os.path.exists(os.path.join(self.root, rel))})

    def debate(self):
        return tool.Debate(self.root, config.load(self.root)[0], config.repo(self.root))

    def theorem(self, debate, short):
        return next(t for t in debate.order if t.short == short)


class Pages(Base):
    def test_write_makes_every_file_and_the_check_then_passes(self):
        self.assertEqual(self.run_tool(), 1)
        for rel in MADE:
            self.assertIn(f"{rel}: STALE", self.out)
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        for rel in MADE:
            self.assertGreater(len(self.read(rel)), 1000, rel)
        self.assertEqual(self.run_tool(), 0, self.out)
        self.assertIn("42 rows of map.tsv used of 42 expected", self.out)

    def test_five_runs_give_the_same_bytes(self):
        seen = set()
        for _ in range(5):
            self.assertEqual(self.run_tool("--write"), 0, self.out)
            seen.add("".join(self.read(rel) for rel in MADE))
        self.assertEqual(len(seen), 1)

    def diagrams(self, rel="editorials/MAP.md"):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        return "".join(d.split("```")[0] for d in self.read(rel).split("- <a id=")[0].split("```mermaid")[1:])

    def test_the_diagrams_have_the_boxes_and_the_lines_of_the_debate(self):
        for rel in MADE[:2]:
            d = self.diagrams(rel)
            self.assertEqual(len(re.findall(r":::(?:plain|disputed|added)$", d, re.M)), 18)
            self.assertEqual(len(re.findall(r"\]:::(?:plain|disputed|added)$", d, re.M)), 12)
            self.assertEqual(len(re.findall(r":::clash$", d, re.M)), 3)
            self.assertEqual(len(re.findall(r"^    \w+ --- \w+$", d, re.M)), 12)
            arrows = re.findall(r"^    (\w+(?: & \w+)*) -->", d, re.M)
            self.assertEqual(sum(len(a.split(" & ")) for a in arrows), 9)
            self.assertEqual(re.findall(r"^    (\w+)\[.*:::disputed$", d, re.M),
                             ["stands", "fear", "noStand", "volume", "mixShort", "horizonA", "horizonS"])
        d = self.diagrams()
        self.assertIn('rejected & noVote & stands -->|"A0143, 2 premises not drawn"| lawAgainst', d)
        self.assertIn('mixShort -->|"A0146, 3 premises not drawn"| nuclearNeeded', d)

    def test_sides_have_no_colour(self):
        d = self.diagrams()
        self.assertIn('stands["Ambrosi 2026, RECONSTRUCTED<br/>', d)
        self.assertIn('fear["Sola 2026, RECONSTRUCTED<br/>', d)
        self.assertEqual({re.search(n + r"\[.*:::(\w+)", d).group(1) for n in ("stands", "fear", "volume", "mixShort")}, {"disputed"})
        self.assertRegex(d, r"sameHorizon\[\"ADDED BY US TO COMPARE<br/>.*:::added")
        fills = dict(re.findall(r"classDef (\w+) fill:(#\w+)", d))
        self.assertEqual(fills["plain"], fills["disputed"])

    def test_no_word_of_verdict_outside_the_fixed_sentence(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        for rel, lang in ((MADE[0], "en"), (MADE[1], "it")):
            text = self.read(rel)
            self.assertIn(tool.TEXT[lang]["aside"], text)
            text = text.replace(tool.TEXT[lang]["aside"], "")
            for r in self.debate().records.values():  # quoted from the Lean files, side by side
                text = text.replace(r["comment"], "") if r["comment"] else text
            self.assertEqual(VERDICT_WORDS.findall(text), [], rel)

    def test_the_fixed_sentence_stands_above_every_switch_table(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        for rel, lang in ((MADE[0], "en"), (MADE[1], "it")):
            t, text = tool.TEXT[lang], self.read(rel)
            for head in ("table_head", "card_head"):
                parts = text.split(t[head])
                self.assertGreater(len(parts), 1)
                for before in parts[:-1]:
                    self.assertIn(t["aside"], before[-700:])

    def test_both_languages_have_the_same_sentences(self):
        self.assertEqual(set(tool.TEXT["en"]), set(tool.TEXT["it"]))

    def test_the_declared_part_is_shown_with_both_comments(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        text = self.read(MADE[0]).split("## Counted as one premise (declared by us)")[1].split("\n## ")[0]
        self.assertEqual(len(re.findall(r"^\| (?!premise|---)", text, re.M)), 9)
        self.assertIn("Lean did not check", text)
        self.assertIn("the acceptable horizon for the goal is under eight years", text)
        self.assertIn("the acceptable horizon for emission cuts is under eight years", text)

    def test_links_open_the_plain_file_in_the_official_editor(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertIn("(https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens-debates/main/"
                      "editorials/snippets/A0147.lean)", self.read(MADE[0]))
        self.change("repo.tsv", "https://github.com/marcodelpin/tollens-debates", "https://example.org/x")
        self.assertEqual(self.run_tool(), 1)
        self.assertIn("a map needs a url of the form", self.out)

    def test_argdown_writes_no_pair_for_a_clash_of_more_than_two(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertNotIn("><", self.read(MADE[2]))
        self.assertIn("[sameHorizon]: The two acceptable waits are one and the same. #added {declared: true}", self.read(MADE[2]))

    def test_argdown_writes_the_pair_for_a_clash_of_two(self):
        debate = self.debate()
        t = self.theorem(debate, "N5_horizon_inconsistent")
        t.words = dict(list(t.words.items())[:2])
        self.assertIn("\n[horizonA]\n  >< [horizonS]\n", tool.argdown(debate))

    def test_the_export_answers_every_state_as_the_tool_does(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        rows = json.loads(self.read(MADE[3]))["topics"][0]["theorems"]
        debate = self.debate()
        for row, t in zip(rows, debate.order):
            names = [p["name"] for p in row["premises"]]
            for k in range(len(names) + 1):
                for aside in combinations(names, k):
                    kept = set(names) - set(aside)
                    proof = any(set(s) <= kept for s in row["sufficient"])
                    model = any(kept <= set(m) for m in row["modelled"])
                    want = {tool.FOLLOWS, tool.CLASH} if proof else {tool.OPEN, tool.TOGETHER} if model else {tool.NOT_STUDIED}
                    self.assertIn(t.answer(aside), want)


class Switches(Base):
    def test_answers(self):
        d = self.debate()
        for short, aside, want in (
                ("N1_law_against_popular_will", [], "FOLLOWS"), ("N1_law_against_popular_will", ["stands"], "LEFT OPEN"),
                ("N1_readings_inconsistent", [], "CANNOT ALL HOLD"), ("N1_readings_inconsistent", ["fear", "noVote"], "CAN HOLD TOGETHER"),
                ("N3_no_nuclear_needed", ["available"], "FOLLOWS"), ("N3_no_nuclear_needed", ["volume"], "LEFT OPEN"),
                ("N3_no_nuclear_needed", ["volume", "available"], "LEFT OPEN"),
                ("N4_nuclear_needed", ["demand"], "FOLLOWS"), ("N4_nuclear_needed", ["demand", "mixShort"], "LEFT OPEN"),
                ("N4_nuclear_needed", ["demand", "solarShort"], "NOT STUDIED"),
                ("N5_disputed_premises_decide", ["dates"], "NOT STUDIED"), ("N5_disputed_premises_decide", ["demand", "dates"], "NOT STUDIED")):
            with self.subTest(short, aside=aside):
                self.assertEqual(self.theorem(d, short).answer(aside), want)

    def test_not_studied_is_printed_and_counted(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertIn("128 switch states, 122 answered, 6 NOT STUDIED", self.out)
        self.assertIn("| two or more among `demand`, `solarShort`, `solarInMix` | NOT STUDIED |", self.read(MADE[0]))
        self.assertIn("| due o pi\u00f9 fra `demand`, `solarShort`, `solarInMix` | NON STUDIATO |", self.read(MADE[1]))

    def test_a_condition_inside_the_conclusion_is_no_switch(self):
        self.assertEqual(self.theorem(self.debate(), "N4_nuclear_needed").inside, 1)
        self.assertNotIn("(unnamed", "".join(self.theorem(self.debate(), "N4_nuclear_needed").words))

    def test_a_model_by_hand_counts_for_the_one_premise_its_control_drops(self):
        control = "editorials/controls/A0145_control.lean"
        volume = lambda: self.theorem(self.debate(), "N3_no_nuclear_needed").answer(["volume"])  # noqa: E731
        self.assertEqual(volume(), "LEFT OPEN")
        text = self.read(control)
        head, sep, tail = text.rpartition("-- CONTROL ")
        for name, new in (("another premise weakened too", tail.replace("(available : Available)", "(available : True)")),
                          ("two premises dropped", tail.replace("    (available : Available) :", "    :"))):
            with self.subTest(name):
                self.assertNotEqual(new, tail)
                self.write(control, head + sep + new)
                self.assertEqual(volume(), "NOT STUDIED")
        self.write(control, text.replace("theorem N3_availability_alone_countermodel", "theorem N3_other"))
        self.assertEqual(volume(), "NOT STUDIED")


class Planted(Base):
    def test_wrong_premise_name(self):
        self.change(MAP, "\thA\t", "\thorizon\t")
        self.fails("editorials/map.tsv:", "NO SUCH PREMISE horizon in Editorials.Disagreement.N5_horizon_inconsistent", "NO ROW for hA")

    def test_wrong_theorem_name(self):
        self.change(MAP, "N2_delay_too_long\tdates", "N2_delay_too_short\tdates")
        self.fails("NO SUCH THEOREM Editorials.Delay.N2_delay_too_short")

    def test_node_with_two_sides(self):
        self.change(MAP, "horizonS\tEditorials.Disagreement.N5_horizon_inconsistent\thS",
                    "stands\tEditorials.Disagreement.N5_horizon_inconsistent\thS")
        self.fails("TWO SIDES in one node, stands: F0176 and F0177")

    def join(self, theorem, part, node):
        """write the row of another node as one more row of `node`"""
        lines = self.read(MAP).splitlines()
        i = next(i for i, l in enumerate(lines) if l.split("\t")[1:3] == [theorem, part])
        lines[i] = "\t".join([node, theorem, part, "=", "="])
        self.write(MAP, "\n".join(lines) + "\n")

    def test_facts_of_two_texts_in_one_node(self):
        first = next(l.split("\t")[0] for l in self.read(MAP).splitlines()
                     if l.split("\t")[1:3] == ["Editorials.Delay.N2_delay_too_long", "dates"])
        self.join("Editorials.Delay.N2_delay_acceptable", "dates", first)
        self.fails(f"TWO SOURCES in one node, {first}: F0176 and F0177")

    def test_conclusions_of_two_sides_in_one_node(self):
        first = next(l.split("\t")[0] for l in self.read(MAP).splitlines()
                     if l.split("\t")[1:3] == ["Editorials.Delay.N2_delay_too_long", "conclusion"])
        self.join("Editorials.Delay.N2_delay_acceptable", "conclusion", first)
        self.fails(f"TWO SIDES in one node, {first}: F0176 and F0177")

    def test_added_premise_is_a_side_of_its_own(self):
        self.change(MAP, "sameHorizon\tEditorials.Disagreement.N5_horizon_inconsistent\tsameHorizon\tThe two acceptable waits are one "
                         "and the same.\tLe due attese accettabili sono una sola.",
                    "volume\tEditorials.Disagreement.N5_horizon_inconsistent\tsameHorizon\t=\t=")
        self.fails("TWO SIDES in one node, volume: F0176 and added by us")

    def test_two_parts_of_one_theorem_in_one_node(self):
        self.change(MAP, "noVote\tEditorials.Referendum.N1_readings_inconsistent", "rejected\tEditorials.Referendum.N1_readings_inconsistent")
        self.fails("MIXED NODE rejected holds two parts of")

    def test_premise_and_conclusion_in_one_node(self):
        self.change(MAP, "fear\tEditorials.Referendum.N1_readings_inconsistent", "lawAgainst\tEditorials.Referendum.N1_readings_inconsistent")
        self.fails("MIXED NODE lawAgainst is a conclusion")

    def test_clash_that_lean_did_not_prove(self):
        line = "N5_horizon_inconsistent\t(all together)\tCONTRADICTORY"
        for word in ("UNKNOWN", "OUT OF REACH", "TOGETHER"):
            with self.subTest(word):
                self.change(REPORT, line, line.replace("CONTRADICTORY", word))
                self.fails("NOT A CLASH: Editorials.Disagreement.N5_horizon_inconsistent is INCONSISTENT, " + word)
                self.change(REPORT, line.replace("CONTRADICTORY", word), line)

    def test_clash_drawn_from_a_valid_theorem(self):
        debate = self.debate()
        self.assertEqual(tool.audit(debate), [])
        debate.clashes.append(self.theorem(debate, "N3_no_nuclear_needed"))
        self.assertIn("NOT A CLASH: Editorials.Sufficiency.N3_no_nuclear_needed is VALID", tool.audit(debate)[0])

    def test_verdict_of_the_list_and_of_the_report_differ(self):
        self.change(LIST, "VALID\tEditorials.Sufficiency.N3", "INCONSISTENT\tEditorials.Sufficiency.N3")
        self.fails("differ on A0145 Editorials.Sufficiency.N3_no_nuclear_needed INCONSISTENT")

    def test_edge_without_a_word(self):
        for word in ("MAYBE", ""):
            self.change(REPORT, "N2_delay_too_long\tdates\tNEEDED", f"N2_delay_too_long\tdates\t{word}")
            self.fails(f"EDGE WITHOUT A WORD: dates of Editorials.Delay.N2_delay_too_long has {word!r}")
            self.change(REPORT, f"N2_delay_too_long\tdates\t{word}", "N2_delay_too_long\tdates\tNEEDED")

    def test_answer_without_a_proof_or_a_model(self):
        debate = self.debate()
        t = self.theorem(debate, "N4_nuclear_needed")
        real, every = t.sufficient, frozenset(t.words)
        t.sufficient = lambda: real() + [every - {"demand", "solarShort"}]
        self.assertIn("ANSWER WITHOUT A PROOF OR A MODEL: Editorials.Demand.N4_nuclear_needed without demand, solarShort says FOLLOWS",
                      " ".join(tool.audit(debate)))
        t.sufficient = real
        u = self.theorem(debate, "N5_disputed_premises_decide")
        u.modelled = lambda: [frozenset(u.words) - {"dates"}]
        self.assertIn("without dates says LEFT OPEN", " ".join(tool.audit(debate)))

    def test_one_state_with_a_proof_and_a_model(self):
        debate = self.debate()
        self.theorem(debate, "N3_no_nuclear_needed").hand["available"] = "planted"
        self.assertIn("CONTRADICTION: Editorials.Sufficiency.N3_no_nuclear_needed without available", " ".join(tool.audit(debate)))

    def test_missing_and_repeated_rows(self):
        text = self.read(MAP)
        line = next(l for l in text.splitlines(True) if l.startswith("onlyIf\t"))
        self.write(MAP, text.replace(line, ""))
        self.fails("NO ROW for onlyIf of Editorials.Referendum.N1_reply_not_against", "41 rows of map.tsv used of 42 expected")
        self.write(MAP, text + line.replace("onlyIf\tEd", "again\tEd"))
        self.fails("DUPLICATE row for onlyIf")

    def test_labels(self):
        old = "The law goes against the popular will."
        for new, words in (("The law is wrong.", "the word `wrong` reads as a verdict"), ("The law goes \"against\" it.", "breaks a diagram"),
                           ("The law goes against it", "a sentence ends with a full stop"), ("x" * 130 + ".", "at most 120"),
                           ("La volont\u00e0.", "not ASCII"), ("=", "the first row of a node carries the label")):
            with self.subTest(new):
                self.change(MAP, "\t" + old + "\t", "\t" + new + "\t")
                self.fails("BAD LABEL, label_en of lawAgainst", words)
                self.change(MAP, "\t" + new + "\t", "\t" + old + "\t")
        self.change(MAP, "\til referendum del 2011", "\tQueste affermazioni non possono valere tutte.")
        self.fails("BAD LABEL, label_it of clashReferendum", "title of the point")

    def test_second_label_and_reserved_word(self):
        text = self.read(MAP)
        self.change(MAP, "N5_horizon_inconsistent\thA\t=\t=", "N5_horizon_inconsistent\thA\tOther.\tAltro.")
        self.fails("BAD LABEL, horizonA has its labels on line")
        self.write(MAP, re.sub(r"^law\t", "end\t", text, flags=re.M))
        self.fails("BAD NODE end")

    def test_stale_page(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        for rel in MADE:
            text = self.read(rel)
            self.write(rel, text.replace("popular", "general").replace("volont", "Volont"))
            self.assertEqual(self.run_tool(), 1)
            self.assertIn(f"{rel}: STALE", self.out)
            self.write(rel, text)
        self.change(REPORT, "N3_no_nuclear_needed\tavailable\tIDLE", "N3_no_nuclear_needed\tavailable\tUNKNOWN")
        self.assertEqual(self.run_tool(), 1)
        self.assertIn("editorials/MAP.md: STALE", self.out)

    def test_diagram_too_large(self):
        kept = tool.MAX_NODES, tool.MAX_POINT
        self.addCleanup(lambda: (setattr(tool, "MAX_NODES", kept[0]), setattr(tool, "MAX_POINT", kept[1])))
        self.assertEqual(self.run_tool("--write"), 0, self.out)  # one diagram per point, from left to right
        self.assertEqual(self.read(MADE[0]).split("- <a id=")[0].count("```mermaid\nflowchart LR\n"), 3)
        tool.MAX_POINT = 7
        self.fails("TOO LARGE: point 1 has 8 boxes, at most 7")

    def test_page_of_a_topic_without_a_map(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.change("topics.tsv", "editorials/map.tsv", "-")
        self.fails("editorials/MAP.md: STALE", "docs/map.json: STALE")

    def test_no_record_of_a_premise_and_no_sources(self):
        text = self.read("tools/premises.tsv")
        self.write("tools/premises.tsv", "".join(l for l in text.splitlines(True) if "\tonlyIf\t" not in l))
        self.fails("NO RECORD of onlyIf")
        self.write("tools/premises.tsv", text)
        self.change("topics.tsv", "\tno\tyes\t", "\tno\tno\t")
        self.fails("its column `sources` is not `yes`")


class NoMap(Base):
    def test_a_repository_without_the_column_has_no_map(self):
        rows = [l.rsplit("\t", 1)[0] for l in self.read("topics.tsv").splitlines()]
        self.write("topics.tsv", "\n".join(rows) + "\n")
        self.assertEqual(self.run_tool(), 0, self.out)
        self.assertIn("no topic of topics.tsv has a map", self.out)

    def test_states_of_every_topic(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(tool.main(["states", self.root]), 0)
        self.assertIn("editorials: 10 theorems with a named premise, 128 states, 122 answered, 6 NOT STUDIED", out.getvalue())


if __name__ == "__main__":
    unittest.main()
