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
from types import SimpleNamespace
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import map as tool  # noqa: E402
import topics as config  # noqa: E402

MAP, REPORT, LIST = "editorials/map.tsv", "tools/ablation-report.tsv", "tools/ablation.tsv"
PARTS = "editorials/map-parts.tsv"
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

    def tag(self, old, new, *theorems):
        """write another tag for the premises of some theorems"""
        lines = self.read("tools/premises.tsv").splitlines(True)
        found = [i for i, l in enumerate(lines) if any(t in l for t in theorems) and old in l]
        self.assertTrue(found, theorems)
        for i in found:
            lines[i] = lines[i].replace(old, new)
        self.write("tools/premises.tsv", "".join(lines))

    def page(self, rel=MADE[0]):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        return self.read(rel)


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
        self.assertIn('fear["Sola 2026, RECONSTRUCTED (F0177)<br/>', d)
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

    def test_holder_has_a_name_in_both_languages(self):
        text = self.read(MAP)
        self.write(MAP, text + "Ambrosi\t-\tholder\tMr. Ambrosi\tAmbrosi, autore\n")
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertIn("stands[\"Mr. Ambrosi, RECONSTRUCTED", self.read(MADE[0]))
        self.assertIn("Da premesse sostenute da: Ambrosi, autore.", self.read(MADE[1]))
        self.write(MAP, text + "Nobody\t-\tholder\tNobody\tNessuno\n")
        self.fails("BAD HOLDER Nobody: no premise of the map is held by it")

    def test_a_map_that_names_holders_names_them_all(self):
        text = self.read("tools/premises.tsv")
        self.write("tools/premises.tsv", text.replace("Sola's premise", "Someone's premise"))
        self.write(MAP, self.read(MAP) + "Ambrosi\t-\tholder\tMr. Ambrosi\tAmbrosi, autore\n")
        self.fails("NO NAME for the holder Someone: write its row, part `holder`")

    def test_a_theorem_in_no_point_is_said_to_be_apart(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        for rel, lang in ((MADE[0], "en"), (MADE[1], "it")):
            self.assertIn(tool.TEXT[lang]["apart"], self.read(rel))

    def rejected_without_a_text(self, tag):
        """the premise `rejected` names no text any more and has another tag"""
        lines = [l.split("\t") for l in self.read("tools/premises.tsv").splitlines(True)]
        for c in lines:
            if c[3] == "rejected":
                c[4:] = [tag, *(re.sub(r"F\d{4}(,F\d{4})*", "", x) for x in c[5:])]
        self.write("tools/premises.tsv", "".join("\t".join(c) for c in lines))

    def test_a_fact_of_no_text_is_taken_as_a_fact_and_not_assumed_for_the_case(self):
        self.rejected_without_a_text("fact")
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        for rel, box, case, line in (
                (MADE[0], "TAKEN AS A FACT, no source given; not a claim of ours", "ASSUMED FOR THE CASE", "- **TAKEN AS A FACT**: "),
                (MADE[1], "PRESA COME FATTO, senza fonte; non una nostra tesi", "AMMESSA PER IL CASO", "- **PRESA COME FATTO**: ")):
            page = self.read(rel)
            self.assertIn(f'rejected["{box}<br/>', page)
            self.assertNotIn(case, page)
            self.assertEqual(page.count(line), 1)
        self.assertIn("a fact taken with no source", self.read(MADE[0]))
        self.assertIn("un fatto preso senza fonte", self.read(MADE[1]))
        self.assertNotIn("for the case", self.read(MADE[0]))

    def test_a_stipulated_fact_of_no_text_is_assumed_for_the_case(self):
        self.rejected_without_a_text("fact, stipulated")
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        for rel, box, fact, line in (
                (MADE[0], "ASSUMED FOR THE CASE, not a claim of ours", "TAKEN AS A FACT", "- **ASSUMED FOR THE CASE**: "),
                (MADE[1], "AMMESSA PER IL CASO, non una nostra tesi", "PRESA COME FATTO", "- **AMMESSA PER IL CASO**: ")):
            page = self.read(rel)
            self.assertIn(f'rejected["{box}<br/>', page)
            self.assertNotIn(fact, page)
            self.assertEqual(page.count(line), 1)
        self.assertIn("a condition assumed for the case", self.read(MADE[0]))

    def test_a_map_without_such_a_box_has_no_line_on_it(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        for words in ("TAKEN AS A FACT", "ASSUMED FOR THE CASE"):
            self.assertNotIn(words, self.read(MADE[0]))

    def test_a_reconstruction_without_a_holder_is_ours(self):
        text = self.read("tools/premises.tsv")
        self.write("tools/premises.tsv", "".join(
            l.replace("Ambrosi's premise", "moral premise") if "N1_law_against_popular_will\tstands\t" in l
            or "N1_readings_inconsistent\tstands\t" in l else l for l in text.splitlines(True)))
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertIn('stands["A READING OF OURS, RECONSTRUCTED<br/>', self.read(MADE[0]))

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


class Forms(Base):
    """tools/same-form.tsv, which tools/SameForm.lean writes; testdata/same-form.tsv is what it said of these theorems"""

    def setUp(self):
        super().setUp()
        shutil.copy(os.path.join(HERE, "testdata", "same-form.tsv"), os.path.join(self.root, tool.FORMS))

    def line(self, node, word, kind, detail):
        """write another answer for the first pair of a node"""
        lines = self.read(tool.FORMS).splitlines()
        i = next(i for i, l in enumerate(lines) if l.split("\t")[1] == node)
        lines[i] = "\t".join(lines[i].split("\t")[:6] + [word, kind, detail])
        self.write(tool.FORMS, "\n".join(lines) + "\n")

    def section(self, rel, title):
        return self.read(rel).split(title)[1].split("\n## ")[0]

    def test_the_page_gives_the_renaming_and_says_what_is_declared(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertIn("9 pairs counted as one, 9 of the same form, 0 of a different form", self.out)
        text = self.section(MADE[0], "## Counted as one premise (declared by us)")
        self.assertEqual(len(re.findall(r"^\| (?!premise|---)", text, re.M)), 9)
        self.assertEqual(text.count("| SAME FORM, but a bare name"), 3)
        self.assertIn("| SAME FORM, with `D=DA`, `N=NA` |", text)
        self.assertIn("| SAME FORM, with the same names |", text)
        self.assertIn("That the two mean the same is declared by us, and Lean did not check it.", text)
        self.assertNotIn("neither that the statements have the same form", text)
        text = self.section(MADE[1], "## Contate come una sola premessa (dichiarato da noi)")
        self.assertIn("| STESSA FORMA, con `H=HA` |", text)
        self.assertIn("lo dichiariamo noi, e Lean non lo ha verificato", text)
        self.assertEqual(len(json.loads(self.read(MADE[3]))["topics"][0]["forms"]), 9)
        self.assertEqual(self.run_tool(), 0, self.out)

    def test_without_the_file_the_page_says_that_the_form_is_not_checked(self):
        os.remove(os.path.join(self.root, tool.FORMS))
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertIn("9 pairs counted as one, form not checked", self.out)
        self.assertIn("neither that the statements have the same form, nor that they mean the same", self.read(MADE[0]))
        self.assertNotIn("SAME FORM", "".join(self.read(rel) for rel in MADE))
        self.assertNotIn("forms", json.loads(self.read(MADE[3]))["topics"][0])

    def test_a_pair_of_different_form_is_refused(self):
        for why in ("`H < 8` against `8 <= H`", "`D` is a variable and `391` is not", "`D` and `N` would both be `N`"):
            with self.subTest(why):
                self.line("horizonA", tool.DIFFERENT, tool.STATEMENT, why)
                self.fails("DIFFERENT FORM in one node, horizonA: horizon of Editorials.Delay.N2_delay_too_long and hA of "
                           "Editorials.Disagreement.N5_horizon_inconsistent: " + why)

    def test_a_pair_of_different_form_passes_when_the_map_says_so_and_the_page_shows_it(self):
        self.line("horizonA", tool.DIFFERENT, tool.STATEMENT, "`H < 8` against `HA <= 7`")
        self.change(MAP, "N5_horizon_inconsistent\thA\t=\t=", "N5_horizon_inconsistent\thA\t= different form\t= different form")
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertIn("8 of the same form, 1 of a different form", self.out)
        self.assertEqual(self.read(MADE[0]).count("| **DIFFERENT FORM**: we count them as one all the same"), 1)
        self.assertEqual(self.read(MADE[1]).count("| **FORMA DIVERSA**: le contiamo comunque come una sola"), 1)

    def test_a_different_form_declared_where_lean_finds_the_same(self):
        self.change(MAP, "N5_horizon_inconsistent\thA\t=\t=", "N5_horizon_inconsistent\thA\t= different form\t= different form")
        self.fails("hA of Editorials.Disagreement.N5_horizon_inconsistent says `= different form`", "gives no pair of horizonA where it does")

    def test_the_mark_stands_in_both_columns_and_never_on_the_first_row(self):
        text = self.read(MAP)
        self.change(MAP, "N5_horizon_inconsistent\thA\t=\t=", "N5_horizon_inconsistent\thA\t= different form\t=")
        self.fails("BAD LABEL, horizonA has its labels on line")
        first = next(l for l in text.splitlines() if l.startswith("horizonA\t"))
        self.write(MAP, text.replace(first, "\t".join(first.split("\t")[:3] + ["= different form"] * 2)))
        self.fails("BAD LABEL, label_en of horizonA: the first row of a node carries the label")

    def test_a_declared_pair_with_no_line(self):
        lines = self.read(tool.FORMS).splitlines(True)
        self.write(tool.FORMS, "".join(l for l in lines if "\tvolume\t" not in l))
        self.fails("tools/same-form.tsv: NO LINE for volume, volume of Editorials.Sufficiency.N3_no_nuclear_needed and volume of "
                   "Editorials.Disagreement.N5_sufficiency_inconsistent")

    def test_every_two_members_of_a_node_are_a_pair(self):
        debate = self.debate()
        node = debate.nodes["horizonA"]
        node.at.insert(0, (debate.order[-1], "dates"))
        pairs = [(a[0].short, b[0].short) for a, b in debate.pairs(node)]
        self.assertEqual(pairs, [("N2_delay_too_long", "N5_horizon_inconsistent"), ("N2_delay_too_long", "N5_disputed_premises_decide"),
                                 ("N5_horizon_inconsistent", "N5_disputed_premises_decide")])

    def test_a_stale_table(self):
        text = self.read(tool.FORMS)
        self.change(MAP, "volume\tEditorials.Disagreement.N5_sufficiency_inconsistent\tvolume\t=\t=",
                    "volumeTwo\tEditorials.Disagreement.N5_sufficiency_inconsistent\tvolume\tOther.\tAltro.")
        self.fails("STALE LINE for volume Editorials.Sufficiency.N3_no_nuclear_needed volume")
        self.setUp()
        self.write(tool.FORMS, text + text.splitlines()[-1].replace("editorials", "gone") + "\n")
        self.fails("same-form.tsv:11: STALE LINE, gone has no map")

    def test_bad_lines(self):
        text = self.read(tool.FORMS)
        for old, new, words in (("topic\tnode", "node\ttopic", "same-form.tsv:1: BAD LINE, the header"), ("\tH=HA", "", "9 fields expected"),
                                ("SAME FORM", "TRUE", "are not words of tools/SameForm.lean"), ("bare name", "atom", "are not words")):
            with self.subTest(new):
                self.write(tool.FORMS, text.replace(old, new, 1))
                self.fails(words)
        self.write(tool.FORMS, text + text.splitlines()[-1] + "\n")
        self.fails("DUPLICATE line for mixShort")

    def test_the_page_is_stale_when_the_answer_changes(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.change(tool.FORMS, "H=HA", "H=HB")
        self.assertEqual(self.run_tool(), 1)
        self.assertIn("editorials/MAP.md: STALE", self.out)


class Sets(Base):
    """tools/switch-report.tsv, which tools/Ablation.lean writes: premises that are IDLE one at a time, set aside together"""
    THREE = ["demand", "solarShort", "solarInMix"]

    def sets(self, *rows):
        head = "A0146\teditorials\tVALID\tEditorials.Demand.N4_nuclear_needed\t"
        self.write(tool.SWITCHES, "id\ttopic\tverdict\ttheorem\tpremises\tword\tdetail\n"
                   + "".join(f"{head}{', '.join(names)}\t{word}\tx\n" for names, word in rows))

    def test_a_proof_without_three_answers_every_smaller_set(self):
        self.sets((self.THREE, "IDLE"))
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertIn("128 switch states, 126 answered, 2 NOT STUDIED", self.out)
        text = self.read(MADE[0])
        self.assertIn("| `demand`, `solarShort`, `solarInMix`, all together | FOLLOWS | IDLE: proof without any of them | - |", text)
        self.assertNotIn("two or more among `demand`, `solarShort`", text)
        self.assertIn("| `demand`, `solarShort`, `solarInMix`, tutte insieme | SEGUE |", self.read(MADE[1]))

    def test_a_model_without_two_leaves_the_larger_set_open_and_the_others_not_studied(self):
        self.sets((self.THREE[:2], "NEEDED"))
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        t = self.theorem(self.debate(), "N4_nuclear_needed")
        self.assertEqual([t.answer(self.THREE), t.answer(self.THREE[:2]), t.answer(self.THREE[1:])], ["LEFT OPEN", "LEFT OPEN", "NOT STUDIED"])
        self.assertIn("| `demand`, `solarShort`, all together | LEFT OPEN |", self.read(MADE[0]))
        self.assertIn("| any other two or more among `demand`, `solarShort`, `solarInMix` | NOT STUDIED |", self.read(MADE[0]))

    def test_no_answer_stays_not_studied(self):
        self.sets((self.THREE[:2], "UNKNOWN"))
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertIn("122 answered, 6 NOT STUDIED", self.out)

    def test_a_proof_and_a_model_for_one_set(self):
        self.sets((self.THREE, "IDLE"), (self.THREE[:2], "NEEDED"))
        self.fails("CONTRADICTION: Editorials.Demand.N4_nuclear_needed without demand, solarShort")

    def test_a_set_with_a_premise_that_is_not_idle(self):
        for names in (["demand", "mixShort"], ["demand"], ["demand", "gone"]):
            with self.subTest(names):
                self.sets((names, "IDLE"))
                self.assertEqual(self.run_tool(), 1)
                self.assertIn("switch-report.tsv:2: Editorials.Demand.N4_nuclear_needed without " + ", ".join(names), self.out)


class Holders(Base):
    """who holds a premise, in whose text it is read, and which clashes set two sides apart"""

    def test_a_premise_that_both_sides_hold_names_both_and_is_not_disputed(self):
        self.tag("Ambrosi's premise", "Ambrosi's premise; Sola's premise", "N1_law_against_popular_will\tstands", "N1_readings_inconsistent\tstands")
        text = self.page()
        self.assertRegex(text, r'stands\["Ambrosi 2026, Sola 2026, [^\n]*:::plain')
        self.assertNotRegex(text, r'stands\[[^\n]*:::disputed')
        self.assertIn(tool.TEXT["en"]["thin"], text)
        self.assertIn(tool.TEXT["it"]["thin"], self.read(MADE[1]))
        self.assertIn("#F0176 #F0177", self.read(MADE[2]))
        node = next(n for n in json.loads(self.read(MADE[3]))["topics"][0]["nodes"] if n["id"] == "stands")
        self.assertEqual((node["sides"], node["disputed"]), (["F0176", "F0177"], False))

    def test_one_holder_here_and_two_there_are_two_boxes(self):
        self.tag("Ambrosi's premise", "Ambrosi's premise; Sola's premise", "N1_readings_inconsistent\tstands")
        self.fails("TWO SIDES in one node, stands: F0176 and F0176, F0177")

    def test_a_map_without_the_new_cases_keeps_its_words(self):
        text = self.page()
        for key in ("thin", "one_side", "no_sides", "legend_no_sides"):
            self.assertNotIn(tool.TEXT["en"][key], text)
        self.assertIn(tool.TEXT["en"]["card_head"], text)

    def test_a_reported_premise_names_its_holder_and_the_text(self):
        lines = self.read("tools/premises.tsv").splitlines(True)
        for i, l in enumerate(lines):
            if "\tstands\t" in l and ("N1_law_against" in l or "N1_readings" in l):
                c = l.split("\t")
                c[4], c[5], c[6], c[7] = "Minister's premise", "attributed by one source to another", "", "F0176"
                lines[i] = "\t".join(c)
        self.write("tools/premises.tsv", "".join(lines))
        self.write(MAP, self.read(MAP) + "Minister\t-\tholder\tThe minister\tIl ministro\nSola\t-\tholder\tSola 2026\tSola 2026\n"
                   "Ambrosi\t-\tholder\tAmbrosi 2026\tAmbrosi 2026\nF0176\t-\ttext\tAmbrosi's editorial\tL'editoriale di Ambrosi\n")
        text = self.page()
        self.assertIn('stands["The minister, as reported in Ambrosi\'s editorial (F0176)<br/>', text)
        self.assertIn('stands["Il ministro, come riportato in L\'editoriale di Ambrosi (F0176)<br/>', self.read(MADE[1]))
        self.assertNotRegex(text, r'stands\[[^\n]*ATTRIBUTED')

    def test_the_name_of_a_text_that_no_premise_names(self):
        self.write(MAP, self.read(MAP) + "F0999\t-\ttext\tA book\tUn libro\n")
        self.fails("BAD TEXT F0999: no premise of the map names it")

    def test_a_clash_inside_one_author_is_not_where_the_sides_part(self):
        self.tag("Sola's premise", "Ambrosi's premise", "N1_readings_inconsistent\t", "N1_reply_not_against")
        for rel, lang in ((MADE[0], "en"), (MADE[1], "it")):
            t, text = tool.TEXT[lang], self.page(rel)
            part, other = text.split(t["one_side"].split("\n")[0])
            self.assertIn(t["part"], part)
            self.assertIn("subgraph point_2", part)
            self.assertNotIn("subgraph point_1", part)
            self.assertNotIn('id="point-1"', part)
            self.assertIn("subgraph point_1", other)
            self.assertIn('id="point-1"', other)
            self.assertRegex(other, r'fear\[[^\n]*:::plain')
            self.assertNotIn(t["card_head"], text)
            self.assertIn(t["card_head_points"], text)

    def test_a_clash_with_a_reading_of_ours_is_not_where_the_sides_part(self):
        self.tag("Sola's premise", "moral premise", "N1_readings_inconsistent\t", "N1_reply_not_against")
        part, other = self.page().split(tool.TEXT["en"]["one_side"].split("\n")[0])
        self.assertNotIn("subgraph point_1", part)
        self.assertIn("subgraph point_1", other)

    def test_a_map_without_sides_says_so(self):
        text = self.read("tools/premises.tsv")
        text = re.sub(r"(?:Ambrosi|Sola)'s premise", "moral premise", text).replace("comparison premise", "premise")
        self.write("tools/premises.tsv", text)
        for rel, lang in ((MADE[0], "en"), (MADE[1], "it")):
            t, page = tool.TEXT[lang], self.page(rel)
            for key in ("cannot_part", "no_sides", "legend_no_sides", "card_head_points"):
                self.assertIn(t[key], page)
            for key in ("part", "legend", "card_head", "limits_text"):
                self.assertNotIn(t[key], page)
            self.assertIn(t["lead_no_sides"].format("README.md" if lang == "en" else "README.it.md"), page)
            self.assertNotRegex(page, r"From the premises of|Dalle premesse di|sides part|parti si separano|side is right|parte abbia ragione")
            self.assertEqual(len(re.findall(r'id="point-\d"', page)), 3)

    def test_a_source_named_and_not_read(self):
        lines = self.read("tools/premises.tsv").splitlines(True)
        for i, l in enumerate(lines):
            if "\tstands\t" in l and ("N1_law_against" in l or "N1_readings" in l):
                c = l.split("\t")
                c[5], c[6], c[7] = "not stated", "", "F0176"
                lines[i] = "\t".join(c)
        self.write("tools/premises.tsv", "".join(lines))
        self.assertIn('stands["Ambrosi 2026, SOURCE NAMED, NOT READ FOR THIS PAGE (F0176)<br/>', self.page())
        self.assertIn("FONTE INDICATA, NON LETTA PER QUESTA PAGINA", self.read(MADE[1]))
        self.assertIn("#source-not-read", self.read(MADE[2]))

    def test_a_source_of_the_other_repository_is_named_with_its_link(self):
        self.change("repo.tsv", "elsewhere\t-", "elsewhere\tother/ids.tsv")
        os.makedirs(os.path.join(self.root, "other"))
        head = self.read("ids.tsv").splitlines()[0]
        self.write("other/repo.tsv", "name\ttollens\nurl\thttps://github.com/marcodelpin/tollens\nid_floor\t0\nelsewhere\t-\nexample_source\t-\n")
        self.write("other/ids.tsv", head + "\nF0101\tsource\tclassics\tclassics/README.md\thttps://example.org/entry\t\t\t\t\n")
        lines = self.read("tools/premises.tsv").splitlines(True)
        i = next(i for i, l in enumerate(lines) if "\tdates\t" in l and "N2_delay_too_long" in l)
        c = lines[i].split("\t")
        c[7] = "F0101"
        lines[i] = "\t".join(c)
        self.write("tools/premises.tsv", "".join(lines))
        self.write(MAP, self.read(MAP) + "F0101\t-\ttext\tThe entry\tLa voce\n")
        self.assertIn("**F0101** The entry, https://example.org/entry ([tollens](https://github.com/marcodelpin/tollens/blob/main/classics/README.md))",
                      self.page())


class Contributors(Base):
    """whose premises a point and a conclusion rest on: nothing is said that the records do not give"""

    def record(self, premise, theorems, **cells):
        """write some cells of the record of a premise, in the theorems whose full name holds one of `theorems`"""
        lines = self.read("tools/premises.tsv").splitlines()
        head = lines[0].split("\t")
        found = [i for i, l in enumerate(lines) if l.split("\t")[3] == premise and any(t in l for t in theorems)]
        self.assertTrue(found, premise)
        for i in found:
            c = lines[i].split("\t")
            for k, v in cells.items():
                c[head.index(k)] = v
            lines[i] = "\t".join(c)
        self.write("tools/premises.tsv", "\n".join(lines) + "\n")

    BOTH = ("N1_law_against_popular_will", "N1_readings_inconsistent")

    def example(self, **cells):
        """`rejected` becomes a condition of an example of Doe, read in Ambrosi's text"""
        cells = {"tag": "fact, stipulated", "status": "attributed by one source to another", "sources": "F0176",
                 "comment": "the vote was a refusal (Doe's example, as reported in F0176)", **cells}
        self.record("rejected", self.BOTH, **cells)

    def names(self, *rows):
        self.write(MAP, self.read(MAP) + "Ambrosi\t-\tholder\tAmbrosi 2026\tAmbrosi 2026\nSola\t-\tholder\tSola 2026\tSola 2026\n"
                   + "".join(r + "\n" for r in rows))

    def test_a_clash_with_a_premise_of_nobody_is_not_called_no_disagreement(self):
        self.tag("Sola's premise", "Ambrosi's premise", "N1_readings_inconsistent\t", "N1_reply_not_against")
        self.record("fear", ("N1_",), tag="moral premise", status="not stated", reconstructed="", sources="", comment="fear moved the vote")
        for rel, lang in ((MADE[0], "en"), (MADE[1], "it")):
            t, text = tool.TEXT[lang], self.page(rel)
            self.assertNotIn(t["one_side"], text)
            self.assertNotIn(t["thin"], text)
            part, other = text.split(t["no_holder"])
            self.assertNotIn("subgraph point_1", part)
            self.assertIn("subgraph point_1", other)
            self.assertIn(t["thin_no_holder"], other)
        self.assertNotRegex(tool.TEXT["en"]["no_holder"], r"not a disagreement|no two sides part")
        self.assertNotRegex(tool.TEXT["it"]["no_holder"], r"non \S+ quindi un|non si separano")

    def test_a_clash_of_one_holder_and_a_reading_of_ours_keeps_its_words(self):
        self.tag("Sola's premise", "moral premise", "N1_readings_inconsistent\t", "N1_reply_not_against")
        text = self.page()
        self.assertIn(tool.TEXT["en"]["one_side"], text)
        self.assertIn(tool.TEXT["en"]["thin"], text)
        self.assertNotIn(tool.TEXT["en"]["no_holder"], text)

    def test_the_two_kinds_of_point_on_one_page(self):
        self.tag("Sola's premise", "moral premise", "N1_readings_inconsistent\t", "N1_reply_not_against")
        self.record("hS", ("N5_",), tag="moral premise", status="not stated", reconstructed="", sources="", comment="the wait may be long")
        self.record("horizon", ("N2_delay_acceptable",), tag="moral premise", status="not stated", reconstructed="", sources="",
                    comment="the wait may be long")
        text = self.page()
        self.assertIn("subgraph point_1", text.split(tool.TEXT["en"]["one_side"])[1].split(tool.TEXT["en"]["no_holder"])[0])
        self.assertIn(tool.TEXT["en"]["thin_no_holder"], text)

    def test_a_conclusion_names_a_premise_of_ours(self):
        self.record("stands", self.BOTH, tag="moral premise")
        self.record("against", ("N1_law_against",), tag="Ambrosi's premise", status="stated by the source", sources="F0176")
        self.assertIn('lawAgainst(["From premises held by: Ambrosi 2026. With: a premise of ours.<br/>', self.page())
        self.assertIn('lawAgainst(["Da premesse sostenute da: Ambrosi 2026. Con: una premessa nostra.<br/>', self.read(MADE[1]))

    def test_a_conclusion_names_the_other_texts_and_what_has_no_source(self):
        self.record("noVote", self.BOTH, sources="F0177")
        self.record("law", ("N1_",), status="not stated", tag="moral premise", sources="")
        self.assertIn("From premises held by: Ambrosi 2026. With: a premise read in Sola 2026; a premise with no source stated.<br/>", self.page())

    def test_a_premise_read_in_the_text_of_the_holder_adds_nobody(self):
        text = self.page()  # `law` names both texts, `rejected` that of Ambrosi alone
        self.assertIn('lawAgainst(["From the premises of Ambrosi 2026:<br/>', text)
        self.assertNotIn("With:", text)

    def test_a_condition_of_an_example_names_whose_example_it_is(self):
        self.example()
        self.names("Doe\t-\tholder\tDoe 1999\tDoe 1999")
        text = self.page()
        self.assertIn('rejected["CONDITION OF AN EXAMPLE OF Doe 1999, as reported in Ambrosi 2026 (F0176)<br/>', text)
        self.assertIn('rejected["CONDIZIONE DI UN ESEMPIO DI Doe 1999, come riportato in Ambrosi 2026 (F0176)<br/>', self.read(MADE[1]))
        self.assertRegex(text, r'lawAgainst\(\["From premises held by: Ambrosi 2026\. With: an example of Doe 1999[.;]')
        self.assertIn("#example-of-Doe", self.read(MADE[2]))
        node = next(n for n in json.loads(self.read(MADE[3]))["topics"][0]["nodes"] if n["id"] == "rejected")
        self.assertEqual((node["example_of"], node["side"], node["disputed"]), ("Doe", "", False))

    def test_a_condition_of_an_example_with_no_text_is_not_assumed_by_us(self):
        self.example(status="fact without a source", sources="", comment="the vote was a refusal (Doe's example)")
        text = self.page()
        self.assertIn('rejected["CONDITION OF AN EXAMPLE OF Doe<br/>', text)
        self.assertNotIn(tool.TEXT["en"]["for_case"], text)

    def test_the_words_of_an_example_in_a_quotation_or_under_another_tag_name_nobody(self):
        for cells in ({"comment": 'the vote was a refusal ("Doe\'s example", F0176)'}, {"tag": "moral premise"}):
            with self.subTest(cells):
                self.example(**cells)
                self.assertNotIn("EXAMPLE OF", self.page())

    def test_the_author_of_an_example_needs_a_name_when_the_map_gives_names(self):
        self.example()
        self.names()
        self.fails("NO NAME for the holder Doe")

    def test_two_examples_in_one_node(self):
        self.example()
        self.record("rejected", self.BOTH[1:], comment="the vote was a refusal (Roe's example, as reported in F0176)")
        self.fails("TWO EXAMPLES in one node, rejected: Doe and Roe")


class Wording(Base):
    """a card without premises, a map without a clash, a condition of the case, the title in the language of the page"""

    def without(self, *words):
        """the repository without the theorems whose name holds one of `words`"""
        for rel in (REPORT, LIST, MAP, "tools/premises.tsv"):
            self.write(rel, "".join(l for l in self.read(rel).splitlines(True) if not any(w in l for w in words)))
        self.label_again()

    def label_again(self):
        text, first = self.read(MAP), {}
        lines = [l.split("\t") for l in text.splitlines()]
        for c in lines:  # a node keeps its label when the row that had it is gone
            if c[3] == "=" and c[0] not in first:
                c[3], c[4] = f"The premise {c[0]}.", f"La premessa {c[0]}."
            first.setdefault(c[0], c)
        self.write(MAP, "".join("\t".join(c) + "\n" for c in lines))

    def test_a_map_without_a_clash_has_no_section_on_the_sides(self):
        self.without("inconsistent")
        for rel, lang in ((MADE[0], "en"), (MADE[1], "it")):
            t, page = tool.TEXT[lang], self.page(rel)
            self.assertIn(t["lead_no_clash"].format("README.md" if lang == "en" else "README.it.md"), page)
            for key in ("legend_no_clash", "table_head_no_clash", "card_head_no_clash", "limits_no_clash"):
                self.assertIn(t[key], page)
            for key in ("part", "cannot_part", "legend", "table_head", "card_head", "card_head_points", "limits_text"):
                self.assertNotIn(t[key], page)
            self.assertNotRegex(page, r"sides? part|parti si separano|side is right|parte abbia ragione|\| clash \||\| scontro \|")
            self.assertIn("**F0176**", page)
            rows = [l for l in page.splitlines() if l.startswith("|")]
            self.assertTrue(rows)
            self.assertEqual({len(re.findall(r"(?<!\\)\|", l)) for l in rows if not l.startswith("|---")} - {4, 5}, set())
        self.assertIn("nothing in it is a clash", tool.TEXT["en"]["lead_no_clash"].replace("\n", " "))

    def test_a_map_with_a_clash_keeps_its_words(self):
        page = self.page()
        self.assertIn(tool.TEXT["en"]["part"], page)
        for key in ("lead_no_clash", "legend_no_clash", "bare", "links_bare"):
            self.assertNotIn(tool.TEXT["en"][key].split("}")[-1], page)

    def test_a_theorem_without_premises_has_words_of_its_own(self):
        name = "Editorials.Referendum.N1_reply_not_against"
        self.write(REPORT, "".join(l for l in self.read(REPORT).splitlines(True) if name not in l)
                   + f"A0143\teditorials\tVALID\t{name}\t-\tNO PREMISES\t-\n")
        self.write("tools/premises.tsv", "".join(l for l in self.read("tools/premises.tsv").splitlines(True) if name not in l))
        self.write(MAP, "".join(l for l in self.read(MAP).splitlines(True) if name not in l or "\tconclusion\t" in l))
        self.label_again()
        for rel, lang in ((MADE[0], "en"), (MADE[1], "it")):
            t = tool.TEXT[lang]
            page = self.page(rel)
            card = page.split("`N1_reply_not_against`\n")[1].split("</details>")[0]
            self.assertIn(t["bare"].split("{1}")[1], card)
            self.assertIn(t["links_bare"].split("{1}")[1], card)
            for key in ("aside", "card_head", "card_head_points"):
                self.assertNotIn(t[key], card)
            self.assertNotRegex(card, r"premises of the card|premesse della scheda|Of the 1 ways|Dei 1 modi|premise removed|premessa tolta")

    def test_a_condition_of_the_case_is_not_a_claim_of_ours(self):
        self.tag("\tfact\tfact without a source\t\tF0176\t", "\tcondition of the case\tcondition of the case\t\t\t", "N1_law_against", "N1_readings")
        for rel, lang in ((MADE[0], "en"), (MADE[1], "it")):
            t, page = tool.TEXT[lang], self.page(rel)
            self.assertIn(f'rejected["{t["for_case"]}<br/>', page)
            self.assertIn(t["with_case"][0], page)
        self.assertIn("#condition-of-the-case", self.read(MADE[2]))

    def test_the_title_of_a_source_in_the_language_of_the_page(self):
        self.write("tools/sources.tsv", "id\ttitle_it\nF0176\tAmbrosi 2026, C'\u00e8 un doppio furto\nF0177\t\n")
        self.assertIn("**F0176** Ambrosi 2026, C'\u00e8 un doppio furto; **F0177** Sola 2026, Il nuovo", self.page(MADE[1]))
        self.assertIn("**F0176** Ambrosi 2026, C'e' un doppio furto", self.page())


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


class Texts(Base):
    """the id of a source in the box, the texts of the opening, the links to the cards"""

    def test_the_box_gives_the_ids_that_the_comments_name(self):
        text = self.page()
        self.assertIn('fear["Sola 2026, RECONSTRUCTED (F0177)<br/>', text)
        self.assertRegex(text, r'law\["Ambrosi 2026, Sola 2026, STATED AS A FACT, not checked \(F0176, F0177\)<br/>')
        self.assertIn('fear["Sola 2026, RICOSTRUITA (F0177)<br/>', self.read(MADE[1]))
        self.assertIn(tool.TEXT["en"]["ids"], text)
        self.assertIn(tool.TEXT["it"]["ids"], self.read(MADE[1]))

    def test_a_box_whose_comments_name_no_source_has_no_id(self):
        self.assertIn('stands["Ambrosi 2026, RECONSTRUCTED<br/>', self.page())

    def test_an_id_that_stands_for_the_name_is_not_repeated(self):
        self.change("ids.tsv", "Ambrosi 2026, C'e'", "The editorial of Ambrosi on nuclear power of that day 2026, C'e'")
        text = self.page()  # no short name: the box already says F0176
        self.assertRegex(text, r'noVote\["F0176, STATED AS A FACT, not checked<br/>')

    def test_the_opening_lists_only_the_texts_that_the_records_name(self):
        row = next(l for l in self.read("ids.tsv").splitlines(True) if l.startswith("F0177\t"))
        self.write("ids.tsv", self.read("ids.tsv") + row.replace("F0177", "F0999").replace("Sola 2026, ", "Rossi 2026, "))
        for rel, lang in ((MADE[0], "en"), (MADE[1], "it")):
            line = next(l for l in self.page(rel).splitlines() if l.startswith(tool.TEXT[lang]["texts"]))
            self.assertIn("**F0176**", line)
            self.assertIn("**F0177**", line)
            self.assertNotIn("F0999", line)

    def test_a_holder_shown_by_a_text_keeps_the_text_in_the_opening(self):
        lines = self.read("tools/premises.tsv").splitlines(True)
        for i, l in enumerate(lines[1:], 1):  # the comments name no source: Ambrosi is known from the tag alone
            c = l.split("\t")
            c[7] = ""
            lines[i] = "\t".join(c)
        self.write("tools/premises.tsv", "".join(lines))
        debate = self.debate()
        self.assertEqual(debate.problems, [])
        self.assertIn("**F0176**", "".join(tool.Page(debate, "en").texts()))

    def test_a_map_with_many_cards_lists_them_with_links(self):
        for rel, lang in ((MADE[0], "en"), (MADE[1], "it")):
            text, order = self.page(rel), self.debate().order
            self.assertGreater(len(order), tool.MAX_POINT)
            listed = text.split(tool.TEXT[lang]["cards"])[1].split("\n### ")[0]
            links = re.findall(r"^- \[A\d+ `(\w+)`\]\(#([\w.-]+)\): .", listed, re.M)
            self.assertEqual([short for short, _ in links], [t.short for t in order])
            for _, anchor in links:
                self.assertEqual(text.count(f'<a id="{anchor}"></a>'), 1)

    def test_a_map_with_few_cards_has_no_list(self):
        debate = self.debate()
        debate.order = debate.order[:tool.MAX_POINT]
        self.assertEqual(tool.Page(debate, "en").card_list(), [])
        self.assertNotIn("card-", "".join(tool.Page(debate, "en").card(debate.order[0])))


class Parts(Base):
    """a map divided by question: an index and one page per part"""
    REFERENDUM = ["Referendum.N1_law_against_popular_will", "Referendum.N1_reply_not_against", "Referendum.N1_readings_inconsistent"]
    WAIT = ["Delay.N2_delay_too_long", "Delay.N2_delay_acceptable", "Disagreement.N5_horizon_inconsistent"]
    SUPPLY = ["Sufficiency.N3_no_nuclear_needed", "Demand.N4_nuclear_needed", "Disagreement.N5_sufficiency_inconsistent",
              "Disagreement.N5_disputed_premises_decide"]
    TITLES = {"vote": ("Does the law go against the vote?", "La legge va contro il voto?"),
              "wait": ("How long a wait is acceptable?", "Quanta attesa si pu\u00f2 accettare?"),
              "supply": ("Is nuclear power needed?", "Serve l'energia nucleare?")}
    PAGES = [f"editorials/MAP-{part}{twin}.md" for part in ("vote", "wait", "supply") for twin in ("", ".it")]

    def divide(self, extra="", **held):
        held = held or {"vote": self.REFERENDUM, "wait": self.WAIT, "supply": self.SUPPLY}
        out = ["part\ttheorem\ttitle_en\ttitle_it"]
        for part, names in held.items():
            out.append("\t".join([part, "-", *self.TITLES[part]]))
            out += [f"{part}\tEditorials.{n}\t=\t=" for n in names]
        self.write(PARTS, "\n".join(out) + "\n" + extra)

    def test_a_map_without_the_file_is_as_before(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertEqual([f for f in os.listdir(os.path.join(self.root, "editorials")) if f.startswith("MAP") and "-" in f], [])
        self.assertNotIn("parts", json.loads(self.read(MADE[3]))["topics"][0])

    def test_an_index_and_a_page_for_each_part_and_whole_exports(self):
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        whole = {rel: self.read(rel) for rel in MADE}
        self.divide()
        self.assertEqual(self.run_tool(), 1)
        for rel in self.PAGES:
            self.assertIn(f"{rel}: STALE", self.out)
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertEqual(self.run_tool(), 0, self.out)
        self.assertIn("3 parts", self.out)
        self.assertEqual(self.read(MADE[2]), whole[MADE[2]])
        now, before = json.loads(self.read(MADE[3])), json.loads(whole[MADE[3]])
        self.assertEqual([p["id"] for p in now["topics"][0].pop("parts")], ["vote", "wait", "supply"])
        self.assertEqual(now, before)

    def test_the_cards_of_the_parts_are_those_of_the_whole_map(self):
        cards = lambda rel: re.findall(r"^### (.+)$", self.read(rel), re.M)  # noqa: E731
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        whole = cards(MADE[0])
        self.divide()
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        for twin in (0, 1):
            self.assertEqual(sorted(c for rel in self.PAGES[twin::2] for c in cards(rel)), sorted(whole))
            self.assertNotIn("```mermaid", self.read(MADE[twin]))

    def test_the_index_has_the_questions_the_counts_and_the_total(self):
        self.divide()
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        for rel, lang, suffix in ((MADE[0], "en", ""), (MADE[1], "it", ".it")):
            page, t = self.read(rel), tool.TEXT[lang]
            for part, titles in self.TITLES.items():
                self.assertIn(f"[{titles[lang == 'it']}](MAP-{part}{suffix}.md)", page)
            rows = [[int(x) for x in re.findall(r"\| (\d+)(?= )", l)[1:]] for l in page.splitlines() if re.match(r"\| \d+ \| \[", l)]
            self.assertEqual([r[0] for r in rows], [3, 3, 4])
            self.assertEqual([r[1] for r in rows], [1, 1, 1])
            total = [10, 128, 122, 6]
            self.assertEqual([sum(r[i] for r in rows) for i in (0, 2, 3, 4)], total)
            self.assertIn(t["total"].format(*total), page)
            self.assertIn(t["aside"], page)
            self.assertIn(t["legend"].split("\n")[0], page)

    def test_every_page_can_be_read_alone_and_every_link_arrives(self):
        self.divide()
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        pages = MADE[:2] + self.PAGES
        for rel in pages:
            text = self.read(rel)
            it = rel.endswith(".it.md")
            t = tool.TEXT["it" if it else "en"]
            self.assertIn(t["aside"], text)
            twin = os.path.basename(rel.replace(".it.md", ".md") if it else rel.replace(".md", ".it.md"))
            self.assertIn(f"]({twin})", text.splitlines()[0])
            if rel in self.PAGES:
                for key in ("legend", "table", "cards", "limits"):
                    self.assertIn(t[key].split("\n")[0], text, rel)
                self.assertIn("(MAP.it.md)" if it else "(MAP.md)", text)
            for file, anchor in re.findall(r"\]\((MAP[\w.-]*\.md)?(#[\w.-]+)?\)", text):
                if file:
                    self.assertEqual(file.endswith(".it.md"), it != (file == twin), rel)
                    self.assertTrue(os.path.exists(os.path.join(self.root, "editorials", file)), file)
                if anchor:
                    aim = self.read("editorials/" + file) if file else text
                    self.assertEqual(aim.count(f'<a id="{anchor[1:]}"></a>'), 1, (rel, file, anchor))

    def test_a_clash_with_premises_of_two_parts_is_shown_in_one_and_linked_from_the_other(self):
        self.divide(vote=self.REFERENDUM + self.SUPPLY[2:], wait=self.WAIT, supply=self.SUPPLY[:2])
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        vote, supply = self.read(self.PAGES[0]), self.read(self.PAGES[4])
        self.assertEqual(vote.count('<a id="point-2"></a>'), 1)
        self.assertNotIn('<a id="point-2"></a>', supply)
        self.assertIn("[point 2](MAP-vote.md#point-2)", supply)
        self.assertIn(tool.TEXT["en"]["elsewhere"].split("\n")[0], supply)
        self.assertIn("(MAP-vote.md#card-Editorials.Disagreement.N5_sufficiency_inconsistent)", supply)
        self.assertNotIn(tool.TEXT["en"]["elsewhere"].split("\n")[0], self.read(self.PAGES[2]))
        # the switch table of the other part still gives the state of the clash
        self.assertIn("CAN HOLD TOGETHER", supply.split(tool.TEXT["en"]["cards"])[0])

    def test_a_page_with_no_conclusion_does_not_say_that_each_follows(self):
        """a stub: every clash of the fixture shares a premise with a theorem that has a conclusion"""
        theorem = lambda clash: SimpleNamespace(is_clash=clash)  # noqa: E731
        for held, key in (([True, True], "none_here"), ([True, False], "none_uses")):
            shown = [SimpleNamespace(at=[(theorem(c), "h")]) for c in held]
            for lang in ("en", "it"):
                page = SimpleNamespace(t=tool.TEXT[lang], d=SimpleNamespace(shown=shown))
                self.assertEqual(tool.Page.unused(page), tool.TEXT[lang][key])

    def test_the_words_on_no_sides_do_not_deny_the_names_in_the_boxes(self):
        for lang, denied in (("en", "is given"), ("it", "attribuita")):
            for key in ("no_sides", "no_sides_part"):
                self.assertNotIn(denied, tool.TEXT[lang][key])

    def test_the_italian_article_before_the_count_of_states(self):
        self.assertEqual([tool.of_the(n) for n in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 8192)],
                         ["Del", "Dei", "Dei", "Degli", "Dei", "Dei", "Dei", "Dei", "Dei", "Dei", "Degli"])
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertNotIn("Dei 8 ", self.read(MADE[1]))
        self.assertIn("Degli 8 ", self.read(MADE[1]))

    def test_a_list_of_links_never_states_a_conclusion_bare(self):
        """out of its card, "The delay is not acceptable." reads as a claim of the page"""
        self.divide(vote=self.REFERENDUM + self.SUPPLY[2:], wait=self.WAIT, supply=self.SUPPLY[:2])
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        for rel, lang in [(rel, "it" if rel.endswith(".it.md") else "en") for rel in MADE[:2] + self.PAGES]:
            t = tool.TEXT[lang]
            links = re.findall(r"^- \[A[^]]+\]\([^)]+\): (.*)$", self.read(rel), re.M)
            self.assertTrue(links or rel in self.PAGES)
            for said in links:
                self.assertTrue(said.startswith((t[tool.CLASH], t["concludes"].format(""), t["concludes_bare"].format(""))), said)

    def test_a_page_with_points_says_that_they_keep_their_number(self):
        self.divide()
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertIn(tool.TEXT["en"]["numbers"], self.read(self.PAGES[2]))
        self.assertIn(tool.TEXT["it"]["numbers"], self.read(self.PAGES[3]))

    def test_a_part_with_no_clash_says_so_of_itself_alone(self):
        self.divide(vote=self.REFERENDUM + self.WAIT + self.SUPPLY[2:], supply=self.SUPPLY[:2])
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        self.assertIn("Nothing on this page is a clash", self.read(self.PAGES[4]))
        self.assertNotIn("Lean checked no theorem here", self.read(self.PAGES[4]))

    def test_a_theorem_in_no_part(self):
        self.divide(vote=self.REFERENDUM, wait=self.WAIT, supply=self.SUPPLY[1:])
        self.fails("editorials/map-parts.tsv: NO PART for Editorials.Sufficiency.N3_no_nuclear_needed")

    def test_a_theorem_in_two_parts_needs_a_row_that_says_so(self):
        name = "Editorials.Sufficiency.N3_no_nuclear_needed"
        self.divide(f"wait\t{name}\t=\t=\n")
        self.fails(f"TWO PARTS for {name}", "`also`")
        self.divide(f"wait\t{name}\talso\talso\n")
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        wait = self.read(self.PAGES[2])
        self.assertIn(f"(MAP-supply.md#card-{name})", wait)
        self.assertNotIn(f'<a id="card-{name}"></a>', wait)
        self.divide(f"supply\t{name}\talso\talso\n")
        self.fails("DUPLICATE")

    def test_mistakes_of_the_file(self):
        self.divide()
        good = self.read(PARTS)
        head, vote = good.splitlines()[0], "vote\t-\tDoes the law go against the vote?\tLa legge va contro il voto?"
        for old, new, *words in (
                (head, "part\ttheorem", "BAD LINE, the header is not"),
                ("Editorials.Delay.N2_delay_too_long", "Editorials.Delay.N2_none", "NO SUCH THEOREM Editorials.Delay.N2_none", "NO PART for"),
                (vote, vote.replace("vote?", "vote.", 1), "BAD TITLE", "question"),
                (vote, vote.replace("Does the law", "Is it wrong that the law"), "BAD TITLE", "verdict"),
                (vote, vote.replace("voto?", "voto"), "BAD TITLE", "question"),
                (vote, vote.replace("Does", "D\u00f2es"), "BAD TITLE", "ASCII"),
                (vote, vote.replace("vote\t", "Vote it\t", 1), "BAD PART Vote it"),
                (vote + "\n", "", "NO TITLE for the part vote"),
                (vote + "\n", vote + "\n" + vote + "\n", "DUPLICATE title of vote"),
                (vote + "\n", vote + "\nempty\t-\tIs it empty?\t\u00c8 vuota?\n", "NO THEOREM in the part empty")):
            with self.subTest(words):
                self.write(PARTS, good)
                self.change(PARTS, old, new)
                self.fails(*words)

    def test_a_page_of_a_part_that_is_gone_is_stale(self):
        self.divide()
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        os.remove(os.path.join(self.root, PARTS))
        self.assertEqual(self.run_tool("--write"), 1)
        self.assertIn("editorials/MAP-wait.it.md: STALE, no part has this page: remove it", self.out)
        for rel in self.PAGES:
            os.remove(os.path.join(self.root, rel))
        self.assertEqual(self.run_tool(), 0, self.out)

    def test_no_word_of_verdict_on_the_pages_of_the_parts(self):
        self.divide()
        self.assertEqual(self.run_tool("--write"), 0, self.out)
        for rel in MADE[:2] + self.PAGES:
            text = self.read(rel).replace(tool.TEXT["it" if rel.endswith(".it.md") else "en"]["aside"], "")
            for r in self.debate().records.values():
                text = text.replace(r["comment"], "") if r["comment"] else text
            self.assertEqual(VERDICT_WORDS.findall(text), [], rel)


class TwoRowsOneTheorem(Base):
    """a theorem that two rows of the table rest on has one card, with the ids of both"""
    NAME = "Editorials.Disagreement.N5_horizon_inconsistent"

    def second_row(self, change=lambda rel, line: line):
        for rel in ("tools/ablation.tsv", "tools/ablation-report.tsv", "tools/premises.tsv"):
            lines = self.read(rel).splitlines(True)
            twins = [change(rel, "A0999" + l[5:]) for l in lines if f"\t{self.NAME}\t" in l.replace("\n", "\t")]
            self.assertTrue(twins, rel)
            self.write(rel, "".join(lines + twins))

    def test_one_card_names_both_rows(self):
        self.second_row()
        for rel in MADE[:2]:
            page = self.page(rel)
            self.assertIn("### A0147, A0999 `N5_horizon_inconsistent`", page)
            self.assertEqual(page.count("`N5_horizon_inconsistent`\n\n"), 1)
        said = [x for x in json.loads(self.read("docs/map.json"))["topics"][0]["theorems"] if "also" in x]
        self.assertEqual([(x["argument"], x["also"], x["theorem"]) for x in said], [("A0147", ["A0999"], self.NAME)])
        self.assertIn("42 rows of map.tsv used of 42 expected", self.out)

    def test_two_answers_for_one_theorem_stop_the_map(self):
        self.second_row(lambda rel, l: l.replace("NEEDED", "UNKNOWN") if rel.endswith("report.tsv") else l)
        self.fails(f"{self.NAME} belongs to two rows", "answers them differently")

    def test_two_records_for_one_premise_stop_the_map(self):
        self.second_row(lambda rel, l: l.replace("horizon", "delay") if rel.endswith("premises.tsv") and "\thA\t" in l else l)
        self.fails("has one record in A0147 and another in A0999")


if __name__ == "__main__":
    unittest.main()
