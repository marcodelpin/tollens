#!/usr/bin/env python3
"""map.py - the map of a debate: a page made from what Lean already checked. It is a view, never a verdict.

    python3 tools/map.py [ROOT]            the check (run by verify.sh); exit 1 on a problem
    python3 tools/map.py --write [ROOT]    write the generated files again
    python3 tools/map.py states [ROOT]     for every topic, how many switch states are answered

A topic has a map when the column `map` of topics.tsv names its file, `<topic>/map.tsv` (`-` or no column:
no map). The column `sources` of that topic must be `yes`: sides and status words come from tools/premises.tsv.

`<topic>/map.tsv` is the only file a person writes. UTF-8, tab-separated, this header, one row per premise
and one per conclusion of EVERY theorem that tools/ablation.tsv lists for the topic:

    node      id of the box: a letter, then letters, digits or `_`. Two rows with one node id are the
              declaration "these are the same premise". The meaning is declared by us; Lean checks the
              form alone, see below.
    theorem   full name, as in tools/ablation-report.tsv (`Editorials.Delay.N2_delay_too_long`)
    part      the name of a premise, as in tools/ablation-report.tsv, or `conclusion`.
              `(unnamed 5)` gets no row: it is part of what the conclusion says, not a switch.
    label_en  a short plain sentence in English, ASCII, ending with a full stop. Written on the first row
              of a node; `=` on every other row of that node. For a clash: a title, see below.
    label_it  the same in Italian; `=` on the other rows.

    node      theorem                                       part        label_en                     label_it
    horizonA  Editorials.Delay.N2_delay_too_long            horizon     The acceptable wait is ...   L'attesa ...
    C2a       Editorials.Delay.N2_delay_too_long            conclusion  The delay is not acceptable.  Il ritardo ...
    horizonA  Editorials.Disagreement.N5_horizon_inconsistent  hA       =                            =
    X2        Editorials.Disagreement.N5_horizon_inconsistent  conclusion  how long a wait is acceptable  quanto ...

A row whose part is `holder` gives the name of someone who holds premises, as the pages show it. The node is the word
of the comments ("Court" for "[Court's premise]"), the theorem is `-`. A text that reports the views of others needs
it: who wrote the text is not who holds the premise.

    Court     -                                             holder      Constitutional Court         Corte costituzionale

A row whose part is `text` gives in the same way the short name of a source, by its id, where the first words of its
title do not name it ("Corte costituzionale" is the author of two rulings):

    F0156     -                                             text        Constitutional Court 242/2019  Corte ...

Who holds a premise, and in whose text it is read. A comment with two tags, `[Lange's premise] [Mises's premise]`, says
that both hold it: the box names both, and has a thin border in a clash between them. A premise that the record calls
"attributed by one source to another" is shown as "HOLDER, as reported in TEXT", the text being the sources that the
comment names and that are not by the holder. A clash is where the sides part when no single holder holds all its
premises that have one; a clash inside one author, or with a reading of ours, has a heading of its own. A map in which
no premise has a holder draws no sides at all: it lists the clashes and gives the cards. A clash with a premise that is
given to no holder (not a fact, a definition, a reading of ours or a condition of an example) stands under a third heading:
who disagrees there is not known from the map, and the page does not say that nobody does.

A condition of an example. A comment tagged `[fact, stipulated]` with `(McMahan's example` in its words says whose example
it is. The box names that author, with the text it is reported in, and does not say that the author holds it as a fact. A
row `holder` gives the name to show. Two examples in one box are refused.

A condition of the case with no text named. The tag `[condition of the case]` says it (tools/sources.py): the box reads
"ASSUMED FOR THE CASE, not a claim of ours", as it does for a `[fact, stipulated]` whose comment names no text. A plain
`[fact]` whose comment names no text is another thing, a claim about the world: its box reads "TAKEN AS A FACT, no source
given; not a claim of ours". The legend has a line for each of the two that a box of the page says.

Two rows of the table on one theorem. The theorem has one card and one box, with the ids of both rows. The two must have
the same answers in the report and the same record of each premise, else the map stops.

A map with no checked clash has no section on where the sides part, no column for a clash and no word about sides, and its
first lines say that nothing in it is a clash. A theorem with no named premise has a card with words of its own. The title
of a source follows the language of the page where tools/sources.tsv has its Italian line (`title_it`).

The texts. A box ends its first line with the ids of the sources that the comment of its premise names, "STATED IN THE
TEXT (F5013)", unless the id already stands there as a name. The opening of the page lists only the texts that the records
of the map name, in the comment of a premise or as its holder: a register can hold many more. A map with more than 9 cards
(MAX_POINT, as many as the boxes of one point) opens the section of the cards with a list of links to them.

A conclusion names every holder whose premises it uses, then what else it rests on: a premise of ours, an example, the
texts of others, what is assumed for the case, a fact taken with no source, a premise with no source stated. A definition with no source is not
counted, nor a premise read in a text of one of those holders. The tool finds this in the records, and prints it in the box alone.

For an INCONSISTENT theorem the row `conclusion` is the clash: its label is the TITLE of that point of
disagreement, with no full stop ("how long a wait is acceptable"); the tool writes "CANNOT ALL HOLD" and the
number of statements by itself, so "These three statements cannot all hold." is refused there. Points and
cards are printed in the order in which their theorems first appear in the file. A label holds at most 120
characters, none of `" | < > ` [ ] { } # ;` and none of the words true, false, wrong, refuted (vero, falso,
sbagliato, confutato, with their endings). The tool adds the source id, the status word (FACT, RECONSTRUCTED,
...) and the Lean name: do not write them in the label.

The form of the pairs. tools/SameForm.lean writes `tools/same-form.tsv`: for every two rows of one node, whether
one statement becomes the other when its variables are renamed one to one, and the renaming. A pair of
DIFFERENT FORM is refused, unless the map says so openly: `= different form` in both label columns of the row that
differs, instead of `=`. The page then shows it. Without the file the page says that the form is not checked.

A long map in parts. `map-parts.tsv` beside map.tsv divides the map by question; without it there is one page, as before.
UTF-8, tab-separated, this header, one row with the title of each part and one row per theorem:

    part      id of the part: small letters, digits or `-`; its pages are MAP-<id>.md and MAP-<id>.it.md
    theorem   `-` on the row with the title, else the full name of a theorem of the map
    title_en  on the row with the title: a question in plain words that suggests no answer, ASCII, with its question mark.
              `=` on the row of a theorem; `also` in both columns names a theorem in a second part, which links to its card
    title_it  the same in Italian

    part      theorem                                title_en                         title_it
    wait      -                                      How long a wait is acceptable?   Quanta attesa ...
    wait      Editorials.Delay.N2_delay_too_long     =                                =

Every theorem has one row with `=`: none, or two, stops the check. The parts follow the order of this file, the cards of a part
that of map.tsv, and a point keeps its number of the whole map on every page. MAP.md is then an index: what the map is, the questions with
their counts, the legend, the total. The page of a part can be read alone. A premise that stands in theorems of two parts has its box in
both, and each page links to the theorems of the other; so a clash is shown in one part and linked from the other. The exports stay whole.

Several premises at once. Two premises that are IDLE one at a time may each do the work of the other. When
tools/Ablation.lean has written `tools/switch-report.tsv`, its answers count too; else such a state is NOT STUDIED.
"""
import copy
import json
import os
import re
import sys
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ids  # noqa: E402
import sources  # noqa: E402
import topics as config  # noqa: E402

HEADER = ["node", "theorem", "part", "label_en", "label_it"]
PARTS, PARTS_HEADER = "map-parts.tsv", ["part", "theorem", "title_en", "title_it"]
PART_ID = re.compile(r"[a-z][a-z0-9]*(?:-[a-z0-9]+)*")
PART_PAGE = re.compile(r"MAP-.*\.md")
EXPORT = "docs/map.json"
FORMS = "tools/same-form.tsv"
FORMS_HEADER = ["topic", "node", "theorem", "part", "other_theorem", "other_part", "word", "kind", "detail"]
SWITCHES = "tools/switch-report.tsv"  # what tools/Ablation.lean said of two premises or more set aside together
SAME, DIFFERENT = "SAME FORM", "DIFFERENT FORM"
BARE, STATEMENT = "bare name", "statement"
OPENLY = "= different form"
MAX_NODES, MAX_POINT, MAX_LABEL = 24, 9, 120
NODE = re.compile(r"[A-Za-z]\w*", re.A)
RESERVED = re.compile(r"end|default|style|class|classdef|click|graph|flowchart|subgraph|linkstyle|point_\d+|plain|disputed|added|clash", re.I)
BAD_SIGN = re.compile(r"[\"|<>`\[\]{}#;]")
BAD_WORD = re.compile(r"\b(?:true|false|wrong|refuted|ver[oaie]|fals[oaie]|sbagliat[oaie]|confutat[oaie])\b", re.I)
UNNAMED = "(unnamed"
EXAMPLE = re.compile(r"\(([A-Z][\w-]+)'s example\b")  # in a comment tagged `fact, stipulated`: whose example the condition is of
WORDS = ("NEEDED", "IDLE", "UNKNOWN", "OUT OF REACH")
FOLLOWS, OPEN, CLASH, TOGETHER, NOT_STUDIED = "FOLLOWS", "LEFT OPEN", "CANNOT ALL HOLD", "CAN HOLD TOGETHER", "NOT STUDIED"
ADDED = "added by us"
LIVE = "https://live.lean-lang.org/#url="

# Every sentence of the pages is here: a test looks for true, false, wrong and refuted outside `aside`.
TEXT = {
    "en": {
        "twin": "**English** | [Italiano](MAP.it.md)", "title": "# The map: {0}",
        "lead": "This page is a view of what Lean checked for [this debate]({0}). It is not a verdict on the question: no side is\n"
                "marked as right, and a colour never stands for a side. It is made by `tools/map.py` from the checked theorems and from\n"
                "[`map.tsv`](map.tsv), where a person wrote the short sentences and said which premises count as one.",
        "aside": "Setting a premise aside does not say it is false, and a conclusion left open is not refuted. Which premises are true\n"
                 "is not decided here.",
        "part": "## Where the sides part", "point": "Point {0}", "texts": "The texts that the premises name: ",
        "ids": "- **An id in brackets**, F and four digits: a text that the comment of the premise names. A comment can also name a text to\n"
               "  say what is not in it.",
        "thin": "- **Thin border**: a premise that every side of the point holds, or that nobody is said to hold, or that stands only in\n"
                "  points where no two sides part.",
        "one_side": "## Where no two sides part\n\n"
                    "Lean proved that the premises of each point below cannot all hold. Those that have a holder have the same one: the\n"
                    "others are nobody's, or a reading of ours. So the point is not a disagreement between two sides.",
        "no_holder": "## Where the map does not name two sides\n\n"
                     "Lean proved that the premises of each point below cannot all hold. In each of them at least one premise is given to no\n"
                     "holder, and those that have a holder, if any, have the same one. That is a limit of what this map attributes, not a sign\n"
                     "that nobody disagrees: an objection can come from authors that the texts name.",
        "thin_no_holder": "- **Thin border**: a premise that every side of the point holds, or that nobody is said to hold, or that stands only in\n"
                          "  points where the map does not name two sides.",
        "example": "CONDITION OF AN EXAMPLE OF {0}", "held_with": "From premises held by: {0}. With: {1}.",
        "with_ours": ["a premise of ours", "premises of ours"], "with_example": "an example of {0}", "with_text": ["a premise read in {0}", "premises read in {0}"],
        "with_case": ["a condition assumed for the case", "conditions assumed for the case"], "with_fact": ["a fact taken with no source", "facts taken with no source"], "with_none": ["a premise with no source stated", "premises with no source stated"],
        "cannot_part": "## Which premises cannot all hold",
        "no_sides": "The map does not say who holds a premise, so it draws no sides; a box can still name the text that states or reports its\n"
                    "premise. Each line below is a set of premises that, as Lean proved, cannot all hold; its card shows them. One person can\n"
                    "hold premises of several lines, and premises of both ends of one line.",
        "proved_points": "{0}: Lean proved, in `{1}` ({2}), that the {3} premises of its card cannot all hold.",
        "lead_no_sides": "This page is a view of what Lean checked for [this debate]({0}). It is not a verdict on the question, and it draws no\n"
                         "sides: no text is said to hold a set of premises. It is made by `tools/map.py` from the checked theorems and from\n"
                         "[`map.tsv`](map.tsv), where a person wrote the short sentences and said which premises count as one.",
        "legend_no_sides": "How to read the cards:\n\n"
                           "- **Square box**: a premise, with where it comes from. **Six-sided box**: a clash, proved by Lean.\n"
                           "- **Rounded box**: a conclusion. An arrow says that it follows together with the other premises of that theorem. It does\n"
                           "  not say that the conclusion holds.\n"
                           "- **RECONSTRUCTED**: not written in a text, added by us to make the step explicit.\n"
                           "- A name used twice inside one theorem is read as one thing. That too is declared by us; this page does not list those\n"
                           "  names yet.",
        "card_head_points": "| set aside | result | behind it | also in |", "unread": "SOURCE NAMED, NOT READ FOR THIS PAGE",
        "limits_no_sides": "- Which premises to accept, and who holds them.", "reported": "{0}, as reported in {1}",
        "lead_no_clash": "This page is a view of what Lean checked for [this debate]({0}). It is not a verdict on the question, and nothing in it\n"
                         "is a clash: Lean checked no theorem here that says that some premises cannot all hold. That is not a proof that the\n"
                         "texts agree. The page is made by `tools/map.py` from the checked theorems and from [`map.tsv`](map.tsv), where a\n"
                         "person wrote the short sentences and said which premises count as one.",
        "legend_no_clash": "How to read the cards:\n\n"
                           "- **Square box**: a premise, with where it comes from.\n"
                           "- **Rounded box**: a conclusion. An arrow says that it follows together with the other premises of that theorem. It does\n"
                           "  not say that the conclusion holds.\n"
                           "- **RECONSTRUCTED**: not written in a text, added by us to make the step explicit.\n"
                           "- A name used twice inside one theorem is read as one thing. That too is declared by us; this page does not list those\n"
                           "  names yet.",
        "table_head_no_clash": "| set aside | conclusions | behind it |", "card_head_no_clash": "| set aside | result | behind it |",
        "limits_no_clash": "- Which premises to accept.\n"
                           "- That a premise set aside is denied. Its opposite is another premise, with its own theorem.\n"
                           "- Whether another reconstruction of the texts would give a clash.\n"
                           "- Anything about a state marked NOT STUDIED.\n"
                           "- Any link between two theorems beyond the boxes declared as one.",
        "bare": "Conclusion: {0} Lean's word is {1}. The theorem has no premise with a name: it is proved from the definitions in its\n"
                "statement, so there is nothing to set aside. Whether those definitions describe the case well is not decided here.",
        "links_bare": "[Open the proof in the browser]({0}) - [open its negative control]({1}): a changed statement, which must fail.",
        "ours": "A READING OF OURS", "for_case": "ASSUMED FOR THE CASE, not a claim of ours", "as_fact": "TAKEN AS A FACT, no source given; not a claim of ours",
        "for_case_means": "- **ASSUMED FOR THE CASE**: it only sets the example the theorem is about; nobody claims it of the world.",
        "as_fact_means": "- **TAKEN AS A FACT**: it says something of the world, and its comment names no source; we did not check it.",
        "from_held": "From premises held by: {0}.", "from": "From the premises of {0}:", "conclusion": "Conclusion:", "more": ["{0}", "{0}, 1 premise not drawn", "{0}, {1} premises not drawn"],
        "apart": "A theorem named in no point has only its card: no theorem here sets it against the others. That is a sign neither of\n"
                 "agreement nor of refutation.",
        "without": "{0}, follows without it (IDLE)",
        "proved": "{0}: Lean proved, in `{1}` ({2}), that the {3} statements joined to the six-sided box cannot all hold.",
        "legend": "How to read it:\n\n"
                  "- **Thick border**: a premise that one side holds and that belongs to a clash. **Dashed border**: a premise in none of\n"
                  "  the texts, ADDED BY US TO COMPARE them. **Six-sided box**: a clash, proved by Lean.\n"
                  "- **Rounded box**: a conclusion. An arrow says that it follows together with the other premises of that theorem. It does\n"
                  "  not say that the conclusion holds.\n"
                  "- **RECONSTRUCTED**: not written in the text, added by us to make the step explicit.\n"
                  "- A name that both sides use inside one theorem is read as one thing on both sides. That too is declared by us; this page\n"
                  "  does not list those names yet.",
        "same": "## Counted as one premise (declared by us)",
        "same_text": "A box that stands in more than one theorem is there because we declared that the premise is the same. Lean did not check\n"
                     "this: neither that the statements have the same form, nor that they mean the same. The comments of the two Lean files\n"
                     "stand side by side, so that a reader can judge.",
        "same_text_form": "A box that stands in more than one theorem is there because we declared that the premise is the same. For each pair Lean\n"
                          "checked the form alone: one statement becomes the other when its variables are renamed one to one, and the table gives the\n"
                          "renaming. That the two mean the same is declared by us, and Lean did not check it. A premise that is a bare name has the\n"
                          "form of any other bare name, so there the check says nothing. The comments of the two Lean files stand side by side, so\n"
                          "that a reader can judge.",
        "form_head": "| premise | in one theorem | in another | form, checked by Lean |",
        "form_same": "SAME FORM, with {0}", "form_names": "SAME FORM, with the same names", "form_bare": "SAME FORM, but a bare name: any other would match",
        "form_closed": "SAME FORM, with no variable",
        "form_different": "**DIFFERENT FORM**: we count them as one all the same (the difference is in `tools/same-form.tsv`)",
        "same_head": "| premise | in one theorem | in another |", "same_none": "None: every box stands in one theorem.", "no_comment": "(no comment)",
        "same_conclusion": "Conclusions counted as one, declared by us too: {0}.",
        "table": "## One premise set aside",
        "table_head": "| set aside | conclusions | clash | behind it |",
        "table_text": "Each row sets one premise aside, in every theorem where it stands, and leaves the others assumed.",
        "one": "one at a time:<br/>{0}", "none_uses": "no conclusion uses it: each still **FOLLOWS** from its own premises", "none_here": "none: no theorem of this page has a conclusion", "no_point": "none", "others": "{0}: the others {1}",
        "cards": "## The theorems, one by one",
        "cards_text": "Each card gives the premises of one theorem and what happens when one of them is set aside. NEEDED: Lean checked a model\n"
                      "where the other premises hold and the conclusion does not. IDLE: Lean checked a proof without it. {0}: the\n"
                      "search gave no answer, which says nothing about the premise. A model written by hand is a theorem that Lean checked;\n"
                      "that it speaks of this premise is read from the negative control that names it, and Lean did not check that.",
        "card_head": "| set aside | result | behind it | where the sides part |",
        "rest": "Set aside together with any others, a premise answered {0} gives {0} again: fewer premises never give more.",
        "together": "{0}, all together", "idle_set": "IDLE: proof without any of them", "several_rest": "any other two or more among {0}",
        "several": "two or more among {0}", "several_no_model": "nobody asked about them together",
        "inside": "{0} condition(s) stand inside the conclusion, without a name: part of what it says, so not a switch.",
        "states": "{3} {0} ways to assume or set aside these premises, {1} are answered and {2} are NOT STUDIED.",
        "links": "[Open the proof in the browser]({0}) - [open its negative control]({1}): the same statement with a premise removed or weakened, which must fail.",
        "browser": "The browser editor runs the current stable Lean, not always the version of this repository. The reference check is\n"
                   "`verify.sh`.",
        "follows": "Conclusion: {0} Lean's word for the step is {1}: it follows from the premises of the card. That does not say that it holds.",
        "cannot": "{0}: {1}. Lean's word is {2}: the {3} premises of the card {4}.", "open": "show the card", "found": "NEEDED: model found by the search", "idle": "IDLE: proof without it", "hand": "model written by hand: `{0}`",
        "no_answer": "the search gave no answer ({0})",
        "limits": "## What this map does not say",
        "limits_text": "- Which premises to accept, and which side is right.\n"
                       "- That a premise set aside is denied. Its opposite is another premise, with its own theorem.\n"
                       "- Whether another reconstruction of the texts would place the disagreement elsewhere.\n"
                       "- Anything about a state marked NOT STUDIED.\n"
                       "- Any link between two theorems beyond the boxes declared as one.",
        "total": "In all: {0} theorems, {1} switch states, {2} answered, {3} NOT STUDIED.",
        "index_lead": "The map is divided into {0} parts, one page for each. The title of a part is a question, and its page does not answer it.\n"
                      "The division is ours, made for reading ([`map-parts.tsv`](map-parts.tsv)): Lean does not check it. A point keeps the same number on\n"
                      "every page.",
        "questions": "## The questions", "index_head": "| part | question | theorems | points | switch states | answered | NOT STUDIED |",
        "points_mean": "A point is a set of premises that, as Lean proved, cannot all hold. A switch state is one way to assume or set aside the premises of\n"
                       "a theorem. The counts say how much was tested; they are not a score.",
        "contents": "## The theorems of each part",
        "part_of": "This page is part {0} of {1} of [the map]({2}) of [this debate]({3}), and can be read alone. It is a view of what Lean checked, not\n"
                   "a verdict: its title is a question, and the page does not answer it. A person wrote the short sentences and said which premises\n"
                   "count as one, in [`map.tsv`](map.tsv), and put the theorems in parts, in [`map-parts.tsv`](map-parts.tsv).",
        "part_sided": "No side is marked as right, and a colour never stands for a side.",
        "part_no_sides": "It draws no sides: no text is said to hold a set of premises.",
        "part_no_clash": "Nothing on this page is a clash: no theorem of this part says that some premises cannot all hold. That is not a proof that the\n"
                         "texts agree.",
        "no_sides_part": "The page does not say who holds a premise, so it draws no sides; a box can still name the text that states or reports its\n"
                         "premise. Each line below is a set of premises that, as Lean proved, cannot all hold; its card shows them. One person can\n"
                         "hold premises of several lines, and premises of both ends of one line.",
        "elsewhere": "## In the other parts\n\n"
                     "These theorems have their card in another part. Each uses a premise or reaches a conclusion of this page, or bears on its\n"
                     "question too.",
        "shares": "shared with this page: {0}", "bears": "it bears on this question too", "concludes": "from its premises follows: {0}", "concludes_bare": "proved from the definitions in its statement: {0}",
        "numbers": "Each point has the number it has in the whole map.", "in_part": "part {0}", "whole": "The whole map",
        "total_part": "In this part: {0} theorems, {1} switch states, {2} answered, {3} NOT STUDIED.",
        FOLLOWS: "FOLLOWS", OPEN: "LEFT OPEN", CLASH: "CANNOT ALL HOLD", TOGETHER: "CAN HOLD TOGETHER", NOT_STUDIED: "NOT STUDIED",
        "open_means": "LEFT OPEN means that, with what is still assumed, the conclusion can hold or fail.",
        ADDED: "ADDED BY US TO COMPARE", "in part": "in part RECONSTRUCTED",
        sources.RECONSTRUCTED: "RECONSTRUCTED", sources.FACT: "STATED AS A FACT, not checked", sources.BARE_FACT: "STATED AS A FACT, no source given, not checked",
        sources.ATTRIBUTED: "ATTRIBUTED TO ANOTHER SOURCE", sources.STATED: "STATED IN THE TEXT", sources.DEFINITION: "DEFINITION",
        sources.NOT_STATED: "SOURCE NOT STATED", sources.CASE: "ASSUMED FOR THE CASE, not a claim of ours",
    },
    "it": {
        "twin": "[English](MAP.md) | **Italiano**", "title": "# La mappa: {0}",
        "lead": "Questa pagina \u00e8 una vista di ci\u00f2 che Lean ha verificato per [questo dibattito]({0}). Non \u00e8 un verdetto sulla questione:\n"
                "nessuna parte \u00e8 segnata come quella che ha ragione, e un colore non indica mai una parte. La produce `tools/map.py` dai\n"
                "teoremi verificati e da [`map.tsv`](map.tsv), dove una persona ha scritto le frasi brevi e ha detto quali premesse\n"
                "contano come una sola.",
        "aside": "Mettere da parte una premessa non dice che \u00e8 falsa, e una conclusione lasciata aperta non \u00e8 confutata. Quali premesse\n"
                 "siano vere non si decide qui.",
        "part": "## Dove le parti si separano", "point": "Punto {0}", "texts": "I testi che le premesse nominano: ",
        "ids": "- **Un codice fra parentesi**, F e quattro cifre: un testo che il commento della premessa nomina. Un commento pu\u00f2 nominare un\n"
               "  testo anche per dire che cosa non contiene.",
        "thin": "- **Bordo sottile**: una premessa che tutte le parti di quel punto sostengono, o che non \u00e8 attribuita a nessuno, o che sta\n"
                "  solo in punti dove non si separano due parti.",
        "one_side": "## Dove non si separano due parti\n\n"
                    "Lean ha dimostrato che le premesse di ciascun punto qui sotto non possono valere tutte. Quelle attribuite a qualcuno\n"
                    "sono attribuite alla stessa parte: le altre non sono di nessuno, o sono una lettura nostra. Il punto non \u00e8 quindi un\n"
                    "disaccordo fra due parti.",
        "no_holder": "## Dove la mappa non nomina due parti\n\n"
                     "Lean ha dimostrato che le premesse di ciascun punto qui sotto non possono valere tutte. In ognuno almeno una premessa\n"
                     "non \u00e8 attribuita a nessuno, e quelle attribuite a qualcuno, se ce ne sono, sono attribuite alla stessa parte. \u00c8 un limite\n"
                     "di ci\u00f2 che questa mappa attribuisce, non un segno che nessuno sia in disaccordo: un'obiezione pu\u00f2 venire da autori\n"
                     "che i testi nominano.",
        "thin_no_holder": "- **Bordo sottile**: una premessa che tutte le parti di quel punto sostengono, o che non \u00e8 attribuita a nessuno, o che sta\n"
                          "  solo in punti dove la mappa non nomina due parti.",
        "example": "CONDIZIONE DI UN ESEMPIO DI {0}", "held_with": "Da premesse sostenute da: {0}. Con: {1}.",
        "with_ours": ["una premessa nostra", "premesse nostre"], "with_example": "un esempio di {0}", "with_text": ["una premessa letta in {0}", "premesse lette in {0}"],
        "with_case": ["una condizione ammessa per il caso", "condizioni ammesse per il caso"], "with_fact": ["un fatto preso senza fonte", "fatti presi senza fonte"], "with_none": ["una premessa senza fonte dichiarata", "premesse senza fonte dichiarata"],
        "cannot_part": "## Quali premesse non possono valere tutte insieme",
        "no_sides": "La mappa non dice chi sostiene una premessa, quindi non disegna parti; un riquadro pu\u00f2 per\u00f2 nominare il testo che\n"
                    "afferma o riporta la sua premessa. Ogni riga qui sotto \u00e8 un insieme di premesse che, come Lean ha dimostrato, non possono\n"
                    "valere tutte; la sua scheda le mostra. Una stessa persona pu\u00f2 sostenere premesse di pi\u00f9 righe, e premesse ai due capi di una\n"
                    "stessa riga.",
        "proved_points": "{0}: Lean ha dimostrato, in `{1}` ({2}), che le {3} premesse della sua scheda non possono valere tutte.",
        "lead_no_sides": "Questa pagina \u00e8 una vista di ci\u00f2 che Lean ha verificato per [questo dibattito]({0}). Non \u00e8 un verdetto sulla questione, e\n"
                         "non disegna parti: di nessun testo si dice che sostiene un insieme di premesse. La produce `tools/map.py` dai teoremi\n"
                         "verificati e da [`map.tsv`](map.tsv), dove una persona ha scritto le frasi brevi e ha detto quali premesse contano come\n"
                         "una sola.",
        "legend_no_sides": "Come si leggono le schede:\n\n"
                           "- **Riquadro squadrato**: una premessa, con la sua provenienza. **Riquadro a sei lati**: uno scontro, dimostrato da Lean.\n"
                           "- **Riquadro arrotondato**: una conclusione. Una freccia dice che la conclusione segue insieme alle altre premesse di quel\n"
                           "  teorema. Non dice che la conclusione vale.\n"
                           "- **RICOSTRUITA**: non \u00e8 scritta in un testo, l'abbiamo aggiunta noi per rendere esplicito il passaggio.\n"
                           "- Un nome che compare due volte dentro lo stesso teorema \u00e8 letto come una cosa sola. Anche questo lo dichiariamo noi;\n"
                           "  questa pagina non elenca ancora quei nomi.",
        "card_head_points": "| messa da parte | risultato | che cosa c'\u00e8 dietro | anche in |", "unread": "FONTE INDICATA, NON LETTA PER QUESTA PAGINA",
        "limits_no_sides": "- Quali premesse accettare, e chi le sostiene.", "reported": "{0}, come riportato in {1}",
        "lead_no_clash": "Questa pagina \u00e8 una vista di ci\u00f2 che Lean ha verificato per [questo dibattito]({0}). Non \u00e8 un verdetto sulla questione, e\n"
                         "nulla di ci\u00f2 che contiene \u00e8 uno scontro: qui Lean non ha verificato alcun teorema che dica che certe premesse non\n"
                         "possono valere tutte. Questo non dimostra che i testi siano d'accordo. La produce `tools/map.py` dai teoremi verificati\n"
                         "e da [`map.tsv`](map.tsv), dove una persona ha scritto le frasi brevi e ha detto quali premesse contano come una sola.",
        "legend_no_clash": "Come si leggono le schede:\n\n"
                           "- **Riquadro squadrato**: una premessa, con la sua provenienza.\n"
                           "- **Riquadro arrotondato**: una conclusione. Una freccia dice che la conclusione segue insieme alle altre premesse di quel\n"
                           "  teorema. Non dice che la conclusione vale.\n"
                           "- **RICOSTRUITA**: non \u00e8 scritta in un testo, l'abbiamo aggiunta noi per rendere esplicito il passaggio.\n"
                           "- Un nome che compare due volte dentro lo stesso teorema \u00e8 letto come una cosa sola. Anche questo lo dichiariamo noi;\n"
                           "  questa pagina non elenca ancora quei nomi.",
        "table_head_no_clash": "| messa da parte | conclusioni | che cosa c'\u00e8 dietro |", "card_head_no_clash": "| messa da parte | risultato | che cosa c'\u00e8 dietro |",
        "limits_no_clash": "- Quali premesse accettare.\n"
                           "- Che una premessa messa da parte sia negata. Il suo opposto \u00e8 un'altra premessa, con un suo teorema.\n"
                           "- Se un'altra ricostruzione dei testi darebbe uno scontro.\n"
                           "- Nulla su uno stato segnato NON STUDIATO.\n"
                           "- Nessun legame fra due teoremi oltre ai riquadri dichiarati uguali.",
        "bare": "Conclusione: {0} La parola di Lean \u00e8 {1}. Il teorema non ha premesse con un nome: \u00e8 dimostrato a partire dalle definizioni\n"
                "del suo enunciato, quindi non c'\u00e8 nulla da mettere da parte. Se quelle definizioni descrivano bene il caso non si decide qui.",
        "links_bare": "[Apri la dimostrazione nel browser]({0}) - [apri il suo controllo negativo]({1}): un enunciato modificato, che deve fallire.",
        "ours": "UNA LETTURA NOSTRA", "for_case": "AMMESSA PER IL CASO, non una nostra tesi", "as_fact": "PRESA COME FATTO, senza fonte; non una nostra tesi",
        "for_case_means": "- **AMMESSA PER IL CASO**: fissa solo l'esempio di cui parla il teorema; nessuno la afferma del mondo.",
        "as_fact_means": "- **PRESA COME FATTO**: dice qualcosa del mondo, e il suo commento non nomina una fonte; non l'abbiamo verificata.",
        "from_held": "Da premesse sostenute da: {0}.", "from": "Dalle premesse di {0}:", "conclusion": "Conclusione:", "more": ["{0}", "{0}, 1 premessa non disegnata", "{0}, {1} premesse non disegnate"],
        "apart": "Un teorema che non compare in alcun punto ha solo la sua scheda: qui nessun teorema lo mette a confronto con gli altri.\n"
                 "Non \u00e8 segno n\u00e9 di accordo n\u00e9 di confutazione.",
        "without": "{0}, segue anche senza (IDLE)",
        "proved": "{0}: Lean ha dimostrato, in `{1}` ({2}), che le {3} affermazioni unite al riquadro a sei lati non possono valere tutte.",
        "legend": "Come si legge:\n\n"
                  "- **Bordo spesso**: una premessa sostenuta da una parte e che appartiene a uno scontro. **Bordo tratteggiato**: una\n"
                  "  premessa che non sta in nessuno dei testi, AGGIUNTA DA NOI PER CONFRONTARLI. **Riquadro a sei lati**: uno scontro,\n"
                  "  dimostrato da Lean.\n"
                  "- **Riquadro arrotondato**: una conclusione. Una freccia dice che la conclusione segue insieme alle altre premesse di quel\n"
                  "  teorema. Non dice che la conclusione vale.\n"
                  "- **RICOSTRUITA**: non \u00e8 scritta nel testo, l'abbiamo aggiunta noi per rendere esplicito il passaggio.\n"
                  "- Un nome che le due parti usano dentro lo stesso teorema \u00e8 letto come una cosa sola. Anche questo lo dichiariamo noi;\n"
                  "  questa pagina non elenca ancora quei nomi.",
        "same": "## Contate come una sola premessa (dichiarato da noi)",
        "same_text": "Un riquadro che sta in pi\u00f9 di un teorema \u00e8 l\u00ec perch\u00e9 abbiamo dichiarato che la premessa \u00e8 la stessa. Lean non lo ha\n"
                     "verificato: n\u00e9 che gli enunciati abbiano la stessa forma, n\u00e9 che significhino la stessa cosa. I commenti dei due file\n"
                     "Lean, in inglese, stanno fianco a fianco, cos\u00ec che chi legge possa giudicare.",
        "same_text_form": "Un riquadro che sta in pi\u00f9 di un teorema \u00e8 l\u00ec perch\u00e9 abbiamo dichiarato che la premessa \u00e8 la stessa. Di ogni\n"
                          "coppia Lean ha verificato solo la forma: un enunciato diventa l'altro rinominando le sue variabili una a una, e la\n"
                          "tabella d\u00e0 i nomi. Che i due significhino la stessa cosa lo dichiariamo noi, e Lean non lo ha verificato. Una premessa\n"
                          "che \u00e8 un solo nome ha la forma di qualsiasi altro nome, quindi l\u00ec la verifica non dice nulla. I commenti dei due file\n"
                          "Lean, in inglese, stanno fianco a fianco, cos\u00ec che chi legge possa giudicare.",
        "form_head": "| premessa | in un teorema | in un altro | forma, verificata da Lean |",
        "form_same": "STESSA FORMA, con {0}", "form_names": "STESSA FORMA, con gli stessi nomi", "form_bare": "STESSA FORMA, ma \u00e8 un solo nome: qualsiasi altro andrebbe bene",
        "form_closed": "STESSA FORMA, senza variabili",
        "form_different": "**FORMA DIVERSA**: le contiamo comunque come una sola (la differenza \u00e8 in `tools/same-form.tsv`)",
        "same_head": "| premessa | in un teorema | in un altro |", "same_none": "Nessuna: ogni riquadro sta in un solo teorema.",
        "no_comment": "(nessun commento)", "same_conclusion": "Conclusioni contate come una sola, anche queste dichiarate da noi: {0}.",
        "table": "## Una premessa messa da parte",
        "table_head": "| messa da parte | conclusioni | scontro | che cosa c'\u00e8 dietro |",
        "table_text": "Ogni riga mette da parte una premessa, in ogni teorema in cui compare, e lascia ammesse le altre.",
        "one": "una alla volta:<br/>{0}",
        "none_uses": "nessuna conclusione la usa: ognuna **SEGUE** ancora dalle sue premesse", "none_here": "nessuna: nessun teorema di questa pagina ha una conclusione", "no_point": "nessuno", "others": "{0}: le altre {1}",
        "cards": "## I teoremi, uno per uno",
        "cards_text": "Ogni scheda d\u00e0 le premesse di un teorema e ci\u00f2 che accade quando una di esse \u00e8 messa da parte. NEEDED (serve): Lean ha\n"
                      "verificato un modello in cui le altre premesse valgono e la conclusione no. IDLE (inattiva): Lean ha verificato una\n"
                      "dimostrazione che ne fa a meno. {0}: la ricerca non ha dato risposta, e questo non dice nulla sulla premessa.\n"
                      "Un modello scritto a mano \u00e8 un teorema verificato da Lean; che parli di quella premessa \u00e8 letto dal controllo negativo\n"
                      "che lo nomina, e questo Lean non lo ha verificato.",
        "card_head": "| messa da parte | risultato | che cosa c'\u00e8 dietro | dove le parti si separano |",
        "rest": "Messa da parte insieme ad altre qualsiasi, una premessa con risposta {0} d\u00e0 ancora {0}: meno premesse non danno mai di pi\u00f9.",
        "together": "{0}, tutte insieme", "idle_set": "IDLE: dimostrazione che fa a meno di tutte", "several_rest": "altre due o pi\u00f9 fra {0}",
        "several": "due o pi\u00f9 fra {0}", "several_no_model": "nessuno ha posto la domanda per tutte insieme",
        "inside": "Condizioni che stanno dentro la conclusione, senza nome: {0}. Sono parte di ci\u00f2 che dice, quindi non si possono mettere da parte.",
        "states": "{3} {0} modi di ammettere o mettere da parte queste premesse, {1} hanno una risposta e {2} sono NON STUDIATI.",
        "links": "[Apri la dimostrazione nel browser]({0}) - [apri il suo controllo negativo]({1}): lo stesso enunciato con una premessa tolta o indebolita, che deve fallire.",
        "browser": "L'editor nel browser usa la versione stabile corrente di Lean, non sempre quella di questo repository. Il controllo di\n"
                   "riferimento \u00e8 `verify.sh`.",
        "follows": "Conclusione: {0} La parola di Lean per il passaggio \u00e8 {1}: segue dalle premesse della scheda. Questo non dice che valga.",
        "cannot": "{0}: {1}. La parola di Lean \u00e8 {2}: le {3} premesse della scheda {4}.", "open": "mostra la scheda", "found": "NEEDED: modello trovato dalla ricerca", "idle": "IDLE: dimostrazione che ne fa a meno",
        "hand": "modello scritto a mano: `{0}`", "no_answer": "la ricerca non ha dato risposta ({0})",
        "limits": "## Che cosa questa mappa non dice",
        "limits_text": "- Quali premesse accettare, e quale parte abbia ragione.\n"
                       "- Che una premessa messa da parte sia negata. Il suo opposto \u00e8 un'altra premessa, con un suo teorema.\n"
                       "- Se un'altra ricostruzione dei testi metterebbe il disaccordo altrove.\n"
                       "- Nulla su uno stato segnato NON STUDIATO.\n"
                       "- Nessun legame fra due teoremi oltre ai riquadri dichiarati uguali.",
        "total": "In tutto: {0} teoremi, {1} stati, {2} con una risposta, {3} NON STUDIATI.",
        "index_lead": "La mappa \u00e8 divisa in {0} sezioni, una pagina per ciascuna. Il titolo di una sezione \u00e8 una domanda, e la sua pagina non d\u00e0 la\n"
                      "risposta. La divisione \u00e8 nostra, fatta per la lettura ([`map-parts.tsv`](map-parts.tsv)): Lean non la verifica. Un punto ha lo\n"
                      "stesso numero su ogni pagina.",
        "questions": "## Le domande", "index_head": "| sezione | domanda | teoremi | punti | stati | con una risposta | NON STUDIATI |",
        "points_mean": "Un punto \u00e8 un insieme di premesse che, come Lean ha dimostrato, non possono valere tutte. Uno stato \u00e8 un modo di ammettere o\n"
                       "mettere da parte le premesse di un teorema. I numeri dicono quanto \u00e8 stato provato; non sono un punteggio.",
        "contents": "## I teoremi di ogni sezione",
        "part_of": "Questa pagina \u00e8 la sezione {0} di {1} della [mappa]({2}) di [questo dibattito]({3}), e si pu\u00f2 leggere da sola. \u00c8 una vista di\n"
                   "ci\u00f2 che Lean ha verificato, non un verdetto: il titolo \u00e8 una domanda, e la pagina non d\u00e0 la risposta. Una persona ha scritto\n"
                   "le frasi brevi e ha detto quali premesse contano come una sola, in [`map.tsv`](map.tsv), e ha diviso i teoremi in sezioni, in\n"
                   "[`map-parts.tsv`](map-parts.tsv).",
        "part_sided": "Nessuna parte \u00e8 segnata come quella che ha ragione, e un colore non indica mai una parte.",
        "part_no_sides": "Non disegna parti: di nessun testo si dice che sostiene un insieme di premesse.",
        "part_no_clash": "Nulla su questa pagina \u00e8 uno scontro: nessun teorema di questa sezione dice che certe premesse non possono valere tutte. Questo\n"
                         "non dimostra che i testi siano d'accordo.",
        "no_sides_part": "La pagina non dice chi sostiene una premessa, quindi non disegna parti; un riquadro pu\u00f2 per\u00f2 nominare il testo che\n"
                         "afferma o riporta la sua premessa. Ogni riga qui sotto \u00e8 un insieme di premesse che, come Lean ha dimostrato, non possono\n"
                         "valere tutte; la sua scheda le mostra. Una stessa persona pu\u00f2 sostenere premesse di pi\u00f9 righe, e premesse ai due capi di una\n"
                         "stessa riga.",
        "elsewhere": "## Nelle altre sezioni della mappa\n\n"
                     "Questi teoremi hanno la scheda in un'altra sezione. Ciascuno usa una premessa o arriva a una conclusione di questa pagina,\n"
                     "oppure riguarda anche la sua domanda.",
        "shares": "in comune con questa pagina: {0}", "bears": "riguarda anche questa domanda", "concludes": "dalle sue premesse segue: {0}", "concludes_bare": "dimostrato dalle definizioni del suo enunciato: {0}",
        "numbers": "Ogni punto ha il numero che ha nella mappa intera.", "in_part": "sezione {0}", "whole": "Tutta la mappa",
        "total_part": "In questa sezione: {0} teoremi, {1} stati, {2} con una risposta, {3} NON STUDIATI.",
        FOLLOWS: "SEGUE", OPEN: "RESTA APERTA", CLASH: "NON POSSONO VALERE TUTTE", TOGETHER: "POSSONO VALERE INSIEME", NOT_STUDIED: "NON STUDIATO",
        "open_means": "RESTA APERTA vuol dire che, con ci\u00f2 che \u00e8 ancora ammesso, la conclusione pu\u00f2 valere oppure no.",
        ADDED: "AGGIUNTA DA NOI PER CONFRONTARE", "in part": "in parte RICOSTRUITA",
        sources.RECONSTRUCTED: "RICOSTRUITA", sources.FACT: "DATA PER FATTO, non verificata", sources.BARE_FACT: "DATA PER FATTO, nessuna fonte indicata, non verificata",
        sources.ATTRIBUTED: "ATTRIBUITA A UN'ALTRA FONTE", sources.STATED: "AFFERMATA NEL TESTO", sources.DEFINITION: "DEFINIZIONE",
        sources.NOT_STATED: "FONTE NON DICHIARATA", sources.CASE: "AMMESSA PER IL CASO, non una nostra tesi",
    }}


# --- what Lean said -------------------------------------------------------------------------------------------

def of_the(n):
    """"of the" in Italian before a number: "degli" where its name starts with a vowel (otto, undici, ottanta, ottocento)"""
    first = f"{n:,}".split(",")[0]
    return "Del" if n == 1 else "Degli" if first[0] == "8" or first == "11" else "Dei"


class Theorem:
    """One theorem of tools/ablation-report.tsv with the two lists that answer a switch state."""

    def __init__(self, row):
        self.id, self.topic, self.verdict, self.name = row["id"], row["topic"], row["verdict"], row["theorem"]
        self.short = self.name.split(".")[-1]
        self.also = []  # the other rows of the table that rest on the same theorem: one card for all of them
        self.together, self.words, self.details, self.inside = "", {}, {}, 0
        self.hand = {}  # premise: the model a person wrote for the theorem without it
        self.sets = {}  # frozenset of premises, each IDLE alone: the word for all of them set aside together

    def add(self, row):
        if row["premise"] == "(all together)":
            self.together = row["word"]
        elif row["premise"].startswith(UNNAMED):
            self.inside += 1
        elif row["premise"] != "-":
            self.words[row["premise"]], self.details[row["premise"]] = row["word"], row["detail"]

    @property
    def rows(self):
        """the ids of every row that rests on this theorem, `A0002, A0027`"""
        return ", ".join([self.id, *self.also])

    @property
    def is_clash(self):
        return self.verdict == "INCONSISTENT" and self.together == "CONTRADICTORY"

    def sufficient(self):
        """sets of premises proved to give the conclusion: all of them, and all but an IDLE one"""
        if self.verdict == "INCONSISTENT" and not self.is_clash:
            return []
        every = frozenset(self.words)
        return [every] + [every - {p} for p, w in self.words.items() if w == "IDLE"] + [every - s for s, w in self.sets.items() if w == "IDLE"]

    def modelled(self):
        """sets of premises that hold in a model where the conclusion does not"""
        every = frozenset(self.words)
        return [every - {p} for p, w in self.words.items() if w == "NEEDED" or p in self.hand] \
            + [every - s for s, w in self.sets.items() if w == "NEEDED"]

    def answer(self, aside):
        """the result when the premises of `aside` are not assumed; more premises never give less"""
        kept = frozenset(self.words) - set(aside)
        if any(s <= kept for s in self.sufficient()):
            return CLASH if self.verdict == "INCONSISTENT" else FOLLOWS
        if any(kept <= m for m in self.modelled()):
            return TOGETHER if self.verdict == "INCONSISTENT" else OPEN
        return NOT_STUDIED

    def states(self):
        """(all, answered, NOT STUDIED), counted one by one"""
        names = list(self.words)
        found = [self.answer(c) for k in range(len(names) + 1) for c in combinations(names, k)]
        return len(found), sum(w != NOT_STUDIED for w in found), found.count(NOT_STUDIED)


def theorems(root, only=None):
    """{full name with its row id: Theorem} in the order of the report"""
    out = {}
    for _, r in sources.table(root, "tools/ablation-report.tsv"):
        if r and (only is None or r["topic"] in only):
            out.setdefault((r["id"], r["theorem"]), Theorem(r)).add(r)
    for n, r in sources.table(root, SWITCHES) if os.path.exists(os.path.join(root, SWITCHES)) else []:
        if r and (only is None or r["topic"] in only):
            t, names = out.get((r["id"], r["theorem"])), r["premises"].split(", ")
            if t is None or len(set(names)) < 2 or r["word"] not in WORDS or any(t.words.get(p) != "IDLE" for p in names):
                raise config.ConfigError(f"{SWITCHES}:{n}: {r['theorem']} without {r['premises']}: not a theorem and two or more of its "
                                         "IDLE premises with a word of the report. Run tools/Ablation.lean again")
            t.sets[frozenset(names)] = r["word"]
    controls = "tools/controls.tsv"
    for _, r in sources.table(root, controls) if os.path.exists(os.path.join(root, controls)) else []:
        if r and r["claim"].startswith("model:"):
            for t in out.values():
                if t.id == r["id"] and t.short == r["declaration"].split("_control")[0]:
                    p = dropped(root, t, r["declaration"], r["claim"][len("model:"):])
                    if p:
                        t.hand[p] = r["claim"][len("model:"):].split("@")[0]
    return out


def one_each(report):
    """(the report with one entry per theorem, the names that two rows answer differently)

    Two rows may rest on one theorem: Lean's answer is about the theorem, so the entry of the first row stands for
    both, with the ids of the others in `also`."""
    out, first, differ = {}, {}, []
    for key, t in report.items():
        one = first.setdefault(t.name, t)
        if one is t:
            out[key] = t
        elif (one.verdict, one.together, one.words, one.inside, one.sets) != (t.verdict, t.together, t.words, t.inside, t.sets):
            differ.append(t.name)
        else:
            one.also.append(t.id)
            for p, model in t.hand.items():
                one.hand.setdefault(p, model)
    return out, differ


def statement(text, name):
    """the lines of a theorem up to `:=`, without its comments"""
    m = re.search(r"^theorem %s(?![\w'.])" % re.escape(name), text, re.M)
    code = re.sub(r"--.*", "", text[m.end():]) if m else ""
    return re.split(r":=", code)[0]


def binder(code, name):
    """`(name : type)` with its spaces made one, or None"""
    m = re.search(r"\(\s*%s\s*:" % re.escape(name), code)
    if not m:
        return None
    depth = 0
    for i in range(m.start(), len(code)):
        depth += {"(": 1, ")": -1}.get(code[i], 0)
        if depth == 0:
            return " ".join(code[m.start():i + 1].split())
    return None


def dropped(root, t, control, model):
    """The premise a control leaves out, when it leaves out exactly one, keeps the others word for word and its
    model is a theorem; else None: the model then speaks of something else."""
    model, _, other = model.partition("@")
    texts = []
    for rel in (f"{t.topic}/controls/{t.id}_control.lean", f"{t.topic}/snippets/{other or t.id}.lean"):
        if os.path.exists(os.path.join(root, rel)):
            texts.append(sources.read(root, rel))
    whole = "\n".join(texts)
    full, less = statement(whole, t.short), statement(whole, control)
    if not less or not statement(whole, model):
        return None
    gone = [p for p in t.words if binder(less, p) is None]
    kept = [p for p in t.words if p not in gone]
    return gone[0] if len(gone) == 1 and all(binder(full, p) == binder(less, p) for p in kept) else None


# --- what a person declared -----------------------------------------------------------------------------------

class Node:
    def __init__(self, nid, kind, en, it, line):
        self.id, self.kind, self.label, self.line = nid, kind, {"en": en, "it": it}, line
        self.at = []       # (theorem, premise name, or None for a conclusion)
        self.openly = []   # the members whose row says `= different form`
        self.records = []  # the records of tools/premises.tsv, one per premise
        self.sides, self.status = [], []
        self.example = ""  # the author of the example of which the premise is a condition

    @property
    def side(self):
        return self.sides[0] if self.sides else ""

    @property
    def names(self):
        return list(dict.fromkeys(p for _, p in self.at if p))


class Part:
    """one question of a long map: its theorems, and those of other parts that it names too"""

    def __init__(self, pid):
        self.id, self.title, self.theorems, self.also = pid, None, [], []

    def file(self, lang):
        return f"MAP-{self.id}{'.it' if lang == 'it' else ''}.md"


class Debate:
    """The map of one topic: nodes, clashes, theorems; `problems` says why it cannot be drawn."""

    def __init__(self, root, row, repo):
        self.topic, self.rel, self.problems = row["topic"], row["map"], []
        self.pages = {"en": row["page_en"], "it": row["page_it"]}
        self.root, self.repo = root, repo
        self.report, self.differ = one_each(theorems(root, {self.topic}))
        self.nodes, self.order, self.part = {}, [], {}
        self.records = {(r["id"], r["theorem"], r["premise"]): r
                        for _, r in sources.table(root, sources.PREMISES) if r and r["topic"] == self.topic}
        own = [r for _, r in sources.table(root, "ids.tsv") if r and r["kind"] == "source"]
        self.titles = {r["id"]: r["title"] for r in own if r["path"].split("/")[0] == self.topic}
        held = sources.table(root, sources.SOURCES) if os.path.exists(os.path.join(root, sources.SOURCES)) else []
        self.italian = {r["id"]: r[sources.TITLE_IT] for _, r in held if r and r.get(sources.TITLE_IT)}
        # a premise may name a source of another topic, or of the repository that repo.tsv names: it is listed with its link
        named = {f for r in self.records.values() for f in r["sources"].split(",") if f} - set(self.titles)
        self.others = {r["id"]: (r["title"], f"../{r['path']}", r["path"].split("/")[0]) for r in own if r["id"] in named}
        for r in elsewhere(root):
            if r["id"] in named:
                self.others[r["id"]] = (r["title"], f"{r['repo'].rstrip('/')}/blob/main/{r['path']}", r["repo"].rstrip("/").split("/")[-1])
        if row["sources"] != "yes":
            self.fail(f"topics.tsv: {self.topic} has a map and its column `sources` is not `yes`")
        self.names = {}  # holder: {"en": name, "it": name}
        self.texts = {}  # source id: the same, the short name of a text
        self.whole, self.piece = self, None  # a view of one part has its Part here, and the whole map in `whole`
        self.divided, self.home = [], {}  # the parts, and {theorem: the part that has its card}
        self.read_rows()
        self.check_cover()
        self.read_parts()
        self.forms = None  # {(member, member): line of tools/same-form.tsv}; None: no such file, nothing checked
        if not self.problems:
            self.describe()
            self.check_forms()
        if not self.problems:
            self.clashes = [t for t in self.order if t.is_clash]
            self.problems += audit(self)

    def fail(self, text):
        self.problems.append(text)

    def read_rows(self):
        lines = sources.read(self.root, self.rel).splitlines()
        if not lines or lines[0].split("\t") != HEADER:
            return self.fail(f"{self.rel}:1: BAD LINE, the header is not " + " ".join(HEADER))
        names = {t.name: t for t in self.report.values()}
        for name in self.differ:
            self.fail(f"{self.rel}: {name} belongs to two rows of tools/ablation.tsv, and tools/ablation-report.tsv answers them differently")
        for n, line in enumerate(lines[1:], 2):
            at, cells = f"{self.rel}:{n}", line.split("\t")
            if len(cells) != len(HEADER) or not all(c.strip() for c in cells):
                self.fail(f"{at}: BAD LINE, {len(HEADER)} non-empty fields expected")
                continue
            nid, name, part, en, it = cells
            if part in ("holder", "text"):
                self.read_name(at, part, nid, name, en, it)
                continue
            t = names.get(name)
            if t is None:
                self.fail(f"{at}: NO SUCH THEOREM {name} in tools/ablation-report.tsv for {self.topic}")
                continue
            if part != "conclusion" and part not in t.words:
                self.fail(f"{at}: NO SUCH PREMISE {part} in {name}")
                continue
            if (t, part) in self.part:
                self.fail(f"{at}: DUPLICATE row for {part} of {name}")
                continue
            kind = "premise" if part != "conclusion" else "clash" if t.verdict == "INCONSISTENT" else "conclusion"
            if nid not in self.nodes:
                if not NODE.fullmatch(nid) or RESERVED.fullmatch(nid):
                    self.fail(f"{at}: BAD NODE {nid}: letters, digits and `_`, and no word that Mermaid keeps for itself")
                self.check_label(at, nid, kind, en, it)
                self.nodes[nid] = Node(nid, kind, en, it, n)
            elif (en, it) == (OPENLY, OPENLY):
                self.nodes[nid].openly.append((t, part))
            elif (en, it) != ("=", "="):
                self.fail(f"{at}: BAD LABEL, {nid} has its labels on line {self.nodes[nid].line}: write `=` here"
                          f" (or `{OPENLY}` in both columns)")
            node = self.nodes[nid]
            if node.kind != kind:
                self.fail(f"{at}: MIXED NODE {nid} is a {node.kind} on line {node.line} and a {kind} here")
            elif kind == "clash" and node.at:
                self.fail(f"{at}: MIXED NODE {nid} is the clash of two theorems")
            elif any(other is t for other, _ in node.at):
                self.fail(f"{at}: MIXED NODE {nid} holds two parts of {name}")
            node.at.append((t, None if part == "conclusion" else part))
            self.part[(t, part)] = nid
            if t not in self.order:
                self.order.append(t)

    def read_name(self, at, part, word, name, en, it):
        """the name a reader is shown for a holder that the comments call `word` ("Court's premise"), or for a source id"""
        names = self.names if part == "holder" else self.texts
        if name != "-" or word in names:
            self.fail(f"{at}: BAD {part.upper()} {word}: one row, with `-` as the theorem")
        elif not en.isascii() or any(len(x) > 40 or BAD_SIGN.search(x) or BAD_WORD.search(x) or x.endswith(".") for x in (en, it)):
            self.fail(f"{at}: BAD {part.upper()} {word}: a name of at most 40 characters, with no full stop")
        names.setdefault(word, {"en": en, "it": it})

    def check_label(self, at, nid, kind, en, it):
        for column, label in (("label_en", en), ("label_it", it)):
            why = None
            if label in ("=", OPENLY):
                why = "the first row of a node carries the label"
            elif len(label) > MAX_LABEL:
                why = f"{len(label)} characters, at most {MAX_LABEL}"
            elif BAD_SIGN.search(label):
                why = f"the sign {BAD_SIGN.search(label).group()} breaks a diagram or a table"
            elif BAD_WORD.search(label):
                why = f"the word `{BAD_WORD.search(label).group()}` reads as a verdict"
            elif column == "label_en" and not label.isascii():
                why = "not ASCII"
            elif kind == "clash" and label.endswith("."):
                why = "the label of a clash is the title of the point, with no full stop"
            elif kind != "clash" and not label.endswith("."):
                why = "a sentence ends with a full stop"
            if why:
                self.fail(f"{at}: BAD LABEL, {column} of {nid}: {why}")

    def check_cover(self):
        """every premise and every conclusion of the listed theorems has its row"""
        listed = {(r["id"], r["theorem"], r["verdict"]) for _, r in sources.table(self.root, "tools/ablation.tsv")
                  if r and r["topic"] == self.topic}
        for key in sorted(listed ^ {(aid, t.name, t.verdict) for t in self.report.values() for aid in [t.id, *t.also]}):
            self.fail(f"tools/ablation.tsv and tools/ablation-report.tsv differ on {' '.join(key)}")
        for t in self.report.values():
            for part in [*t.words, "conclusion"]:
                if (t, part) not in self.part:
                    self.fail(f"{self.rel}: NO ROW for {part} of {t.name}")
        self.expected = sum(len(t.words) + 1 for t in self.report.values())
        self.examined = len(self.part)

    def read_parts(self):
        """the parts of a long map, from the file beside map.tsv; no file, one page"""
        rel = f"{os.path.dirname(self.rel)}/{PARTS}"
        if not os.path.exists(os.path.join(self.root, rel)):
            return
        lines = sources.read(self.root, rel).splitlines()
        if not lines or lines[0].split("\t") != PARTS_HEADER:
            return self.fail(f"{rel}:1: BAD LINE, the header is not " + " ".join(PARTS_HEADER))
        names, parts = {t.name: t for t in self.report.values()}, {}
        for n, line in enumerate(lines[1:], 2):
            at, cells = f"{rel}:{n}", line.split("\t")
            if len(cells) != len(PARTS_HEADER) or not all(c.strip() for c in cells):
                self.fail(f"{at}: BAD LINE, {len(PARTS_HEADER)} non-empty fields expected")
                continue
            pid, name, en, it = cells
            if pid not in parts and not PART_ID.fullmatch(pid):
                self.fail(f"{at}: BAD PART {pid}: small letters, digits and `-`")
            part = parts.setdefault(pid, Part(pid))
            if name == "-":
                if part.title:
                    self.fail(f"{at}: DUPLICATE title of {pid}")
                self.check_title(at, pid, en, it)
                part.title = {"en": en, "it": it}
                continue
            t = names.get(name)
            if t is None:
                self.fail(f"{at}: NO SUCH THEOREM {name} in the map of {self.topic}")
            elif (en, it) not in (("=", "="), ("also", "also")):
                self.fail(f"{at}: BAD LINE, the row of a theorem has `=` in both title columns, or `also` in both")
            elif t in part.theorems + part.also:
                self.fail(f"{at}: DUPLICATE row for {name} in the part {pid}")
            elif en == "also":
                part.also.append(t)
            elif t in self.home:
                self.fail(f"{at}: TWO PARTS for {name}, {self.home[t].id} and {pid}: its card stands in one, write `also` in both title columns of the other row")
            else:
                part.theorems.append(t)
                self.home[t] = part
        for t in names.values():
            if t not in self.home:
                self.fail(f"{rel}: NO PART for {t.name}")
        for part in parts.values():
            if not part.title:
                self.fail(f"{rel}: NO TITLE for the part {part.id}")
            if not part.theorems:
                self.fail(f"{rel}: NO THEOREM in the part {part.id}")
        self.divided = list(parts.values())

    def check_title(self, at, pid, en, it):
        for column, title in (("title_en", en), ("title_it", it)):
            why = "a title is a question, with its question mark" if not title.endswith("?") else \
                f"{len(title)} characters, at most {MAX_LABEL}" if len(title) > MAX_LABEL else \
                f"the sign {BAD_SIGN.search(title).group()} breaks a table" if BAD_SIGN.search(title) else \
                f"the word `{BAD_WORD.search(title).group()}` reads as a verdict" if BAD_WORD.search(title) else \
                "not ASCII" if column == "title_en" and not title.isascii() else None
            if why:
                self.fail(f"{at}: BAD TITLE, {column} of {pid}: {why}")

    def view(self, part):
        """the same map with the theorems and the clashes of one part; boxes, numbers of points and links are those of the whole"""
        out = copy.copy(self)
        out.piece = part
        out.order = [t for t in self.order if self.home[t] is part]
        out.clashes = [t for t in self.clashes if self.home[t] is part]
        return out

    def pairs(self, node):
        """every two members of a node, `(theorem, part)`, the theorem that comes first in the file first"""
        members = sorted(((t, p or "conclusion") for t, p in node.at), key=lambda m: self.whole.order.index(m[0]))
        return list(combinations(members, 2))

    def check_forms(self):
        """every declared pair has its line in tools/same-form.tsv, and no pair of different form passes in silence"""
        if not os.path.exists(os.path.join(self.root, FORMS)):
            return
        found, wanted = {}, {}
        for n, line in enumerate(sources.read(self.root, FORMS).splitlines(), 1):
            cells = line.split("\t")
            if n == 1 or len(cells) != len(FORMS_HEADER):
                if cells != FORMS_HEADER:
                    self.fail(f"{FORMS}:{n}: BAD LINE, " + ("the header is not " + " ".join(FORMS_HEADER) if n == 1 else f"{len(FORMS_HEADER)} fields expected"))
                continue
            r = dict(zip(FORMS_HEADER, cells))
            if r["topic"] != self.topic:
                continue
            key = tuple(cells[1:6])
            if key in found:
                self.fail(f"{FORMS}:{n}: DUPLICATE line for {' '.join(key)}")
            if r["word"] not in (SAME, DIFFERENT) or r["kind"] not in (BARE, STATEMENT) or not r["detail"]:
                self.fail(f"{FORMS}:{n}: BAD LINE, {r['word']!r} and {r['kind']!r} are not words of tools/SameForm.lean")
            found[key] = r
        again = "run tools/SameForm.lean with SAME_FORM_OUT=. (its first lines say how)"
        self.forms = {}
        for node in self.nodes.values():
            differ = set()
            for a, b in self.pairs(node):
                key = (node.id, a[0].name, a[1], b[0].name, b[1])
                wanted[key] = True
                if key not in found:
                    self.fail(f"{FORMS}: NO LINE for {node.id}, {a[1]} of {a[0].name} and {b[1]} of {b[0].name}: {again}")
                    continue
                r = self.forms[(a, b)] = found[key]
                if r["word"] == DIFFERENT:
                    differ |= {a, b}
                    if a not in node.openly and b not in node.openly:
                        self.fail(f"{self.rel}:{node.line}: DIFFERENT FORM in one node, {node.id}: {a[1]} of {a[0].name} and {b[1]} of {b[0].name}: "
                                  f"{r['detail']}. Give them two nodes, or write `{OPENLY}` in both label columns of the row that differs")
            for m in node.openly:
                if m not in differ:
                    self.fail(f"{self.rel}: {m[1]} of {m[0].name} says `{OPENLY}`, and {FORMS} gives no pair of {node.id} where it does")
        for key in found:
            if key not in wanted:
                self.fail(f"{FORMS}: STALE LINE for {' '.join(key)}, which {self.rel} does not declare: {again}")

    def shown_pairs(self, node):
        """the first member with each other one, and any other pair of different form"""
        pairs = self.pairs(node)
        return [(a, b) for a, b in pairs if a == pairs[0][0] or self.forms and self.forms[(a, b)]["word"] == DIFFERENT]

    def describe(self):
        """the side and the status of every premise, from tools/premises.tsv"""
        for node in self.nodes.values():
            held = []  # the holders that each record names; two tags in one comment are two holders of one premise
            for t, p in node.at if node.kind == "premise" else []:
                r = self.records.get((t.id, t.name, p))
                if r is None:
                    self.fail(f"{sources.PREMISES}: NO RECORD of {p} ({t.name}), which {self.rel} draws")
                    continue
                for aid in t.also:
                    twin = self.records.get((aid, t.name, p))
                    if twin is None or any(twin[k] != r[k] for k in ("tag", "status", "reconstructed", "sources", "comment")):
                        self.fail(f"{sources.PREMISES}: {p} ({t.name}) has one record in {t.id} and another in {aid}")
                node.records.append(r)
                node.status.append((r["status"], r["reconstructed"] == "in part"))
                sides = self.sides(r)
                if sides and sides not in held:
                    held.append(sides)
            examples = list(dict.fromkeys(example_of(r) for r in node.records))
            if len(examples) > 1:
                self.fail(f"{self.rel}:{node.line}: TWO EXAMPLES in one node, {node.id}: " + " and ".join(x or "none" for x in examples))
            node.example = self.holder(examples[0]) if examples and examples[0] else ""
            node.status = list(dict.fromkeys(node.status))
            node.sides = list(dict.fromkeys(s for sides in held for s in sides))
            if len({frozenset(sides) for sides in held}) > 1:
                self.fail(f"{self.rel}:{node.line}: TWO SIDES in one node, {node.id}: " + " and ".join(", ".join(sides) for sides in held))
            named = list(dict.fromkeys(r["sources"] for r in node.records if r["sources"]))
            if not node.sides and len(named) > 1:
                self.fail(f"{self.rel}:{node.line}: TWO SOURCES in one node, {node.id}: " + " and ".join(named))
        for node in self.nodes.values():
            held = [self.holders(t) for t, _ in node.at] if node.kind == "conclusion" else []
            if any(h != held[0] for h in held):
                self.fail(f"{self.rel}:{node.line}: TWO SIDES in one node, {node.id}: "
                          + " and ".join(", ".join(h) or "no side" for h in held))
        for word in self.names:
            if not any(word in (*node.sides, node.example) for node in self.nodes.values()):
                self.fail(f"{self.rel}: BAD HOLDER {word}: no premise of the map is held by it")
        for word in self.texts:
            if not any(word in r["sources"].split(",") for node in self.nodes.values() for r in node.records):
                self.fail(f"{self.rel}: BAD TEXT {word}: no premise of the map names it")
        held = dict.fromkeys(s for node in self.nodes.values() for s in (*node.sides, node.example) if s not in ("", ADDED))
        for side in held if self.names else []:
            if side not in self.names and side not in self.titles:
                self.fail(f"{self.rel}: NO NAME for the holder {side}: write its row, part `holder`")

    def sides(self, record):
        """the holders that the tags of a premise name, each by the id of its text when the register has one alone"""
        if "comparison premise" in record["comment"]:
            return [ADDED]
        return list(dict.fromkeys(self.holder(m.group(1)) for m in sources.HOLDER.finditer(record["tag"])))

    def holder(self, name):
        if name in self.names:
            return name
        known = self.written_by(name)
        return known[0] if len(known) == 1 else name

    def written_by(self, name):
        """the sources of the topic whose title opens with this author"""
        word = sources.HOLDER_WORD.get(name, name)
        return [f for f, title in self.titles.items() if re.search(r"\b%s\b" % re.escape(word), title.split(",")[0])]

    def reported_in(self, node):
        """the texts that attribute a premise to its holder: the sources its comments name, without the holder's own"""
        out = []
        for r in node.records if node.side not in ("", ADDED) or node.example else []:
            if r["status"] == sources.ATTRIBUTED:
                named = [f for f in r["sources"].split(",") if f]
                own = {f for name in [m.group(1) for m in sources.HOLDER.finditer(r["tag"])] + [example_of(r)] if name for f in self.written_by(name)}
                out += [f for f in named if f not in own] or named
        return list(dict.fromkeys(out))

    def cited(self, node):
        """the sources that the comments of a premise name"""
        return list(dict.fromkeys(f for r in node.records for f in r["sources"].split(",") if f))

    # --- questions the pages ask ---

    def node(self, t, part="conclusion"):
        return self.nodes[self.part[(t, part)]]

    @property
    def shown(self):
        """the boxes of the page: all of them, or those of the theorems of its part"""
        return [n for n in self.nodes.values() if self.piece is None or any(t in self.order for t, _ in n.at)]

    @property
    def reached(self):
        """the clashes that the page speaks of: its own, and those of another part that use a premise of it"""
        if self.piece is None:
            return self.clashes
        near = {t for n in self.shown for t in self.points_of(n)}
        return [t for t in self.whole.clashes if t in self.clashes or t in near]

    @property
    def outside(self):
        """[(theorem of another part, the boxes it shares with this page)], with those that the part names with `also`"""
        found = [(t, [n for n in self.shown if any(x is t for x, _ in n.at)]) for t in self.whole.order if t not in self.order]
        return [(t, common) for t, common in found if common or t in self.piece.also]

    def point(self, t):
        return self.whole.clashes.index(t) + 1

    def points_of(self, node):
        return [t for t, _ in node.at if t.is_clash and node.kind == "premise"]

    def held(self, node):
        return node.side not in ("", ADDED)

    def disputed(self, node):
        """a premise with a holder, in a point where the sides part and not every side holds it"""
        return self.held(node) and any(self.parts(t) and set(self.holders(t)) - set(node.sides) for t in self.points_of(node))

    def holders(self, t):
        """the sides whose premises a theorem uses"""
        return list(dict.fromkeys(s for p in t.words for s in self.node(t, p).sides if s != ADDED))

    def parts(self, clash):
        """whether two sides part here: no single holder holds every premise of the clash that has one"""
        held = [set(self.node(clash, p).sides) for p in clash.words if self.held(self.node(clash, p))]
        return bool(held) and not set.intersection(*held)

    def ours(self, node):
        """a premise that a person of this project wrote and that nobody is said to hold"""
        return node.side == ADDED or not node.side and all(s == (sources.RECONSTRUCTED, False) for s in node.status)

    def no_holder(self, clash):
        """whether a premise of the clash is given to no holder: then the map cannot say that no two sides part there"""
        return any(not self.held(n) and not self.ours(n) and not n.example
                   and any(s in (sources.NOT_STATED, sources.STATED, sources.ATTRIBUTED) for s, _ in n.status)
                   for n in (self.node(clash, p) for p in clash.words))

    def others_of(self, goal):
        """{(kind, name): [premises]}: what a conclusion rests on beside the premises of its holders, each premise once"""
        out = {}
        holders = [s for t, _ in goal.at for s in self.holders(t)]
        own = set(holders) | {f for t, _ in goal.at for p in t.words for r in self.node(t, p).records
                              for m in sources.HOLDER.finditer(r["tag"]) for f in self.written_by(m.group(1))}
        for node in dict.fromkeys(self.node(t, p) for t, _ in goal.at for p in t.words):
            named = list(dict.fromkeys(f for r in node.records for f in r["sources"].split(",") if f))
            if self.held(node) or not named and all(s == sources.DEFINITION for s, _ in node.status) \
                    or own & set(named) and not self.ours(node) and not node.example:
                continue
            kinds = [("ours", "")] if self.ours(node) else [("example", node.example)] if node.example else [("text", f) for f in named] or \
                [("case" if any(sources.of_the_case(r) for r in node.records) else
                  "fact" if any(s == sources.BARE_FACT for s, _ in node.status) else "none", "")]
            for kind in kinds:
                out.setdefault(kind, []).append(node)
        order = ("ours", "example", "text", "case", "fact", "none")
        return dict(sorted(out.items(), key=lambda x: order.index(x[0][0])))

    @property
    def sided(self):
        """whether any premise has a holder; else the page names no sides"""
        return any(self.held(n) for n in self.shown)

    @property
    def shared(self):
        """whether a point has a premise that all its sides hold, or no two sides: the legend then says how they look"""
        return self.sided and any(not self.parts(c) or any(set(self.node(c, p).sides) >= set(self.holders(c)) for p in c.words)
                                  for c in self.reached)

    def drawn(self, clash):
        """[(theorem, premises of it that belong to the clash)] for the conclusions a member with a side leads to"""
        members = {self.part[(clash, p)] for p in clash.words}
        out = []
        for t in self.whole.order:
            if t.verdict != "INCONSISTENT":
                here = [p for p in t.words if self.part[(t, p)] in members]
                if any(self.held(self.node(t, p)) for p in here):
                    out.append((t, here))
        return out


def example_of(record):
    """the author whose example a stipulated condition belongs to, as its comment names them, or ''"""
    m = EXAMPLE.search(sources.unquoted(record["comment"])) if "stipulated" in record["tag"] else None
    return m.group(1) if m else ""


def elsewhere(root):
    """the rows of the sources that live in the repository which repo.tsv names; none when its register is not there"""
    name = config.repo(root)["elsewhere"]
    return [r for r in ids.read_elsewhere(root)[1] if r["kind"] == "source"] if name and os.path.exists(os.path.join(root, name)) else []


def audit(debate):
    """What the drawing rests on, looked up again in the report: a clash, an arrow or an answer without it is a problem."""
    problems = []
    rows = {}
    for _, r in sources.table(debate.root, "tools/ablation-report.tsv"):
        if r and r["topic"] == debate.topic:
            rows[(r["theorem"], r["premise"])] = r
    sets = [(r["theorem"], set(r["premises"].split(", ")), r["word"])
            for _, r in (sources.table(debate.root, SWITCHES) if os.path.exists(os.path.join(debate.root, SWITCHES)) else []) if r]
    for t in debate.clashes + [t for t in debate.order if t.verdict == "INCONSISTENT" and t not in debate.clashes]:
        r = rows.get((t.name, "(all together)"), {"verdict": "", "word": "no word"})
        if (r["verdict"], r["word"]) != ("INCONSISTENT", "CONTRADICTORY"):
            problems.append(f"{debate.rel}: NOT A CLASH: {t.name} is {r['verdict'] or 'unlisted'}, {r['word']}: "
                            "only an INCONSISTENT theorem with the word CONTRADICTORY is drawn as one")
    for t in debate.order:
        every = frozenset(t.words)
        for p, w in t.words.items():
            r = rows.get((t.name, p))
            if w not in WORDS or r is None or r["word"] != w:
                problems.append(f"{debate.rel}: EDGE WITHOUT A WORD: {p} of {t.name} has {w!r}, "
                                f"the report {r['word'] if r else 'no row'!r}")
        for k in range(len(every) + 1):
            for aside in combinations(t.words, k):
                said = t.answer(aside)
                proof = not aside or k == 1 and rows.get((t.name, aside[0]), {}).get("word") == "IDLE" \
                    or any(n == t.name and w == "IDLE" and set(aside) <= s for n, s, w in sets)
                model = any(rows.get((t.name, p), {}).get("word") == "NEEDED" or p in t.hand for p in aside) \
                    or any(n == t.name and w == "NEEDED" and s <= set(aside) for n, s, w in sets)
                want = [CLASH, TOGETHER] if t.verdict == "INCONSISTENT" else [FOLLOWS, OPEN]
                if proof and model:
                    problems.append(f"{debate.rel}: CONTRADICTION: {t.name} without {', '.join(aside)} has a proof and a model")
                elif said != (want[0] if proof else want[1] if model else NOT_STUDIED):
                    problems.append(f"{debate.rel}: ANSWER WITHOUT A PROOF OR A MODEL: {t.name} without "
                                    f"{', '.join(aside) or 'nothing'} says {said}")
    return problems


# --- the page -------------------------------------------------------------------------------------------------

STYLES = ["  classDef plain fill:#ffffff,stroke:#222222,color:#111111",
          "  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111",
          "  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a",
          "  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c"]


class Page:
    def __init__(self, debate, lang):
        self.d, self.lang, self.t = debate, lang, TEXT[lang]
        self.problems = []

    def cell(self, text):
        return text.replace("|", "\\|")

    def label(self, node):
        return node.label[self.lang]

    def status(self, node):
        if node.side == ADDED:
            return self.t[ADDED]
        if node.example and not node.side:
            return ""  # the box says whose example it is
        out = []
        for s, part in node.status:
            word = self.t["unread"] if s == sources.NOT_STATED and unread(node) else self.t[s]
            if s == sources.ATTRIBUTED and self.d.reported_in(node):
                word = ""  # said beside the holder
            elif s == sources.BARE_FACT and not self.who(node):
                # no text is named: a condition of the case is claimed by nobody, a claim about the world lacks its source
                kinds = {sources.of_the_case(r) for r in node.records if r["status"] == s}
                word = " / ".join(self.t[k] for k, case in (("for_case", True), ("as_fact", False)) if case in kinds)
            out.append(", ".join(x for x in (word, self.t["in part"] if part else "") if x))
        return " / ".join(dict.fromkeys(x for x in out if x))

    def who(self, node):
        """who holds a premise and in whose text it is read: its holders, or nobody but us, else the sources its comment names"""
        if node.side == ADDED:
            return ""
        if self.d.ours(node):
            return self.t["ours"]
        if node.example and not node.side:
            who, texts = self.t["example"].format(self.source(node.example)), ", ".join(self.source(f) for f in self.d.reported_in(node))
            return self.t["reported"].format(who, texts) if texts else who
        named = node.sides or dict.fromkeys(f for r in node.records for f in r["sources"].split(",") if f)
        who, texts = (", ".join(self.source(f) for f in x) for x in (named, self.d.reported_in(node)))
        return self.t["reported"].format(who, texts) if texts else who

    def title(self, fid, title):
        """the title of a source in the language of the page, where tools/sources.tsv has it"""
        return self.d.italian.get(fid, title) if self.lang == "it" else title

    def source(self, fid):
        """the name a reader knows a text by, `Ambrosi 2026`: the words of its title before the first comma"""
        if fid in self.d.names:
            return self.d.names[fid][self.lang]
        if fid in self.d.texts:
            return self.d.texts[fid][self.lang]
        name = self.title(fid, self.d.titles.get(fid, "")).split(",")[0].strip()
        return name if 0 < len(name) <= 40 and '"' not in name else fid

    def box(self, node):
        if node.kind == "clash":
            return f'{node.id}{{{{"{self.t[CLASH]}<br/>{node.at[0][0].short}"}}}}:::clash'
        if node.kind == "conclusion":
            sides = list(dict.fromkeys(s for t, _ in node.at for s in self.d.holders(t)))
            form = self.t["from_held" if any(s in self.d.names for s in sides) else "from"]
            head = form.format(", ".join(self.source(s) for s in sides)) if sides else self.t["conclusion"]
            more = [self.other(kind, name, len(nodes)) for (kind, name), nodes in self.d.others_of(node).items()] if sides else []
            if more:
                head = self.t["held_with"].format(", ".join(self.source(s) for s in sides), "; ".join(more))
            return f'{node.id}(["{head}<br/>{self.label(node)}"]):::plain'
        head = ", ".join(x for x in (self.who(node), self.status(node)) if x)
        cited = [f for f in self.d.cited(node) if not re.search(r"\b%s\b" % re.escape(f), head)]
        head += f" ({', '.join(cited)})" if cited else ""
        style = "added" if node.side == ADDED else "disputed" if self.d.disputed(node) else "plain"
        return f'{node.id}["{head}<br/>{self.label(node)}<br/>({", ".join(node.names)})"]:::{style}'

    def other(self, kind, name, count):
        """one item of what a conclusion rests on beside the premises of its holders"""
        said = self.t["with_" + kind]
        return (said if isinstance(said, str) else said[count > 1]).format(self.source(name) if name else "")

    def diagram(self, clashes):
        """the clashes, their members and the conclusions of the members, one group per point"""
        lines, seen, groups = ["```mermaid", "flowchart LR"], set(), []
        for c in clashes:
            title = self.t["point"].format(self.d.point(c))
            leads = self.d.drawn(c)
            ids = ", ".join(dict.fromkeys([t.rows for t, _ in leads] + [c.rows]))
            group = [f'  subgraph point_{self.d.point(c)}["{title} - {self.label(self.d.node(c))} ({ids})"]', "    direction LR"]
            size = 0
            for node in [self.d.node(c, p) for p in c.words] + [self.d.node(c)] + [self.d.node(t) for t, _ in leads]:
                if node.id not in seen:
                    seen.add(node.id)
                    size += 1
                    group.append("    " + self.box(node))
            group += [f"    {self.d.part[(c, p)]} --- {self.d.part[(c, 'conclusion')]}" for p in c.words]
            for t, here in leads:
                used = [p for p in here if t.words[p] != "IDLE"]
                rest = len(t.words) - len(used)
                goal = self.d.part[(t, "conclusion")]
                if used:
                    text = self.t["more"][min(rest, 2)].format(t.rows, rest)
                    group.append(f"    {' & '.join(self.d.part[(t, p)] for p in used)} -->|\"{text}\"| {goal}")
                group += [f"    {self.d.part[(t, p)]} -.->|\"{self.t['without'].format(t.rows)}\"| {goal}" for p in here if p not in used]
            groups.append(size)
            lines += group + ["  end"]
        if len(clashes) == 1 and len(self.d.whole.clashes) > 1 and groups[0] > MAX_POINT:
            self.problems.append(f"{self.d.rel}: TOO LARGE: point {self.d.point(clashes[0])} has {groups[0]} boxes, at most {MAX_POINT}")
        if sum(groups) > MAX_NODES:
            self.problems.append(f"{self.d.rel}: TOO LARGE: a diagram has {sum(groups)} boxes, at most {MAX_NODES}")
        return lines + STYLES + ["```"], groups

    def sides_part(self):
        clashes, t = self.d.clashes, self.t
        if not clashes:
            return [self.legend(), "", *self.texts()]
        if not self.d.sided:
            out = [t["cannot_part"], ""]
            out += [t["no_sides_part" if self.d.piece else "no_sides"], "", *(self.proof(c) for c in clashes)]
            return out + ["", self.legend(), "", *self.texts()]
        out = [t["part"], ""] if any(self.d.parts(c) for c in clashes) else []
        # one diagram for each point: side by side, three points are four times as wide as a page of GitHub
        rest = [c for c in clashes if not self.d.parts(c)]
        for head, group in ((None, [c for c in clashes if self.d.parts(c)]), (t["one_side"], [c for c in rest if not self.d.no_holder(c)]),
                            (t["no_holder"], [c for c in rest if self.d.no_holder(c)])):
            if group and head:
                out += ([""] if out else []) + [head, ""]
            for c in group:
                out += self.diagram([c])[0] + [""]
            out += [self.proof(c) for c in group]
        named = {x for c in self.d.whole.clashes for x in [c, *(x for x, _ in self.d.drawn(c))]}
        if any(x not in named for x in self.d.order):
            out += ["", t["apart"]]
        return out + ["", self.legend(), "", *self.texts()]

    def legend(self):
        """how to read the boxes, with the lines that this page needs"""
        t = self.t
        if not self.d.reached:
            return t["legend_no_clash"] + self.last_lines()
        if not self.d.sided:
            return t["legend_no_sides"] + self.last_lines()
        rest = [c for c in self.d.reached if not self.d.parts(c)]
        thin = "\n" + t["thin_no_holder" if any(self.d.no_holder(c) for c in rest) else "thin"] if self.d.shared else ""
        return t["legend"] + thin + self.last_lines()

    def last_lines(self):
        """the lines of the legend that only some pages need: a condition of the case, a fact without a source, the ids"""
        said = [self.status(n) for n in self.d.shown if n.kind == "premise"]
        lines = [self.t[k + "_means"] for k in ("for_case", "as_fact") if any(self.t[k] in x for x in said)]
        return "".join("\n" + x for x in lines + [self.t["ids"]] * any(self.d.cited(n) for n in self.d.shown))

    def proof(self, c):
        """the line of one clash: its title, its theorem, how many premises"""
        name = self.t["point"].format(self.d.point(c))
        return f'- <a id="point-{self.d.point(c)}"></a>' + self.t["proved" if self.d.sided else "proved_points"].format(
            f"**{name}, {self.label(self.d.node(c))}**", c.short, c.rows, len(c.words))

    def texts(self):
        """the sources of the topic that a record names, then those of another topic or repository, with their link"""
        named = {f for n in self.d.shown for f in (*self.d.cited(n), *n.sides, n.example)}
        said = [f"**{f}** {self.title(f, title)}" for f, title in self.d.titles.items() if f in named]
        for f, (title, link, where) in sorted(self.d.others.items()):
            if self.d.piece and f not in named:
                continue
            name = self.d.texts[f][self.lang] + ", " if f in self.d.texts else ""
            said.append(f"**{f}** {name}{self.title(f, title)} ([{where}]({link}))")
        return [self.t["texts"] + "; ".join(said) + ".", ""] if said else []

    def declared(self):
        t, rows, conclusions = self.t, [], []
        for node in self.d.shown:
            if len(node.at) < 2:
                continue
            if node.kind == "conclusion":
                forms = "".join(f"; `{a.short}`, `{b.short}`: {self.form(((a, p), (b, q)))}" for (a, p), (b, q) in self.d.shown_pairs(node)) \
                    if self.d.forms is not None else ""
                conclusions.append(f"{self.label(node)} (" + ", ".join(f"`{x.short}`{self.beside(x)}" for x, _ in node.at) + forms + ")")
                continue
            said = {(x, p): f"`{x.short}`{self.beside(x)}, `{p}`: {self.cell(r['comment']) or t['no_comment']}" for (x, p), r in zip(node.at, node.records)}
            for a, b in self.d.shown_pairs(node):
                rows.append(f"| {self.label(node)} | {said[a]} | {said[b]} |" + (f" {self.form((a, b))} |" if self.d.forms is not None else ""))
        checked = self.d.forms is not None
        head = [t["same_text_form"], "", t["form_head"], "|---|---|---|---|"] if checked else [t["same_text"], "", t["same_head"], "|---|---|---|"]
        out = [t["same"], ""] + ([*head, *rows] if rows else [t["same_none"]]) + [""]
        return out + ([t["same_conclusion"].format("; ".join(conclusions)), ""] if conclusions else [])

    def form(self, pair):
        """what Lean said of the form of a pair, with the variables that change their name"""
        r = self.d.forms[pair]
        if r["word"] == DIFFERENT:
            return self.t["form_different"]
        if r["kind"] == BARE:
            return self.t["form_bare"]
        if r["detail"] == "-":
            return self.t["form_closed"]
        changed = [x for x in r["detail"].split(", ") if len(set(x.split("="))) > 1]
        return self.t["form_same"].format(", ".join(f"`{x}`" for x in changed)) if changed else self.t["form_names"]

    def behind(self, t, p):
        """the proof or the model behind the answer for one premise"""
        word = t.words[p]
        out = [self.t["found"]] if word == "NEEDED" else [self.t["idle"]] if word == "IDLE" else []
        if p in t.hand:
            out.append(self.t["hand"].format(t.hand[p]))
        return "; ".join(out) or self.t["no_answer"].format(word)

    def point_link(self, clash):
        k = self.d.point(clash)
        return f"[{self.t['point'].format(k).lower()}]({self.page(clash)}#point-{k})"

    def page(self, x):
        """the file that has the card of a theorem, or nothing when it is this page"""
        return "" if self.d.piece is None or x in self.d.order else self.d.home[x].file(self.lang)

    def beside(self, x):
        """` (part 2)`, with its link, after the name of a theorem of another part"""
        return f" ([{self.t['in_part'].format(self.d.divided.index(self.d.home[x]) + 1)}]({self.page(x)}#card-{x.name}))" if self.page(x) else ""

    def unused(self):
        """the words for a premise that no conclusion uses; where every theorem is a clash, nothing "still follows" """
        return self.t["none_uses" if any(not x.is_clash for n in self.d.shown for x, _ in n.at) else "none_here"]

    def all_switches(self):
        t, grouped = self.t, {}
        for node in self.d.shown:
            if node.kind != "premise":
                continue
            goals, points, why = [], [], []
            for x, p in node.at:
                word = t[x.answer([p])]
                if x.is_clash:
                    points.append(t["others"].format(self.point_link(x), word))
                else:
                    goals.append(f"{self.label(self.d.node(x))} **{word}**{self.beside(x)}")
                why.append(f"`{x.short}`: {self.behind(x, p)}")
            cells = (" ".join(goals) or self.unused(), *(["; ".join(points) or t["no_point"]] if self.d.reached else []), "<br/>".join(dict.fromkeys(why)))
            grouped.setdefault(cells, []).append(node)
        out = [t["table"], "", t["aside"], "", t["table_text"] + " " + t["open_means"], ""]
        out += [t["table_head"], "|---|---|---|---|"] if self.d.reached else [t["table_head_no_clash"], "|---|---|---|"]
        for cells, nodes in grouped.items():
            names = "<br/>".join(f"{self.label(n)} (`{'`, `'.join(n.names)}`)" for n in nodes)
            out.append(f"| {t['one'].format(names) if len(nodes) > 1 else names} | " + " | ".join(cells) + " |")
        return out + [""]

    def card_list(self):
        """links to the cards, for a map with more than MAX_POINT of them"""
        if len(self.d.order) <= MAX_POINT:
            return []
        return [self.card_link(x) for x in self.d.order] + [""]

    def card_link(self, x, page=""):
        label = self.label(self.d.node(x))
        if self.d.divided and not x.is_clash:  # far from its card a conclusion would read as a claim of ours
            label = self.t["concludes" if x.words else "concludes_bare"].format(label)
        return f"- [{x.rows} `{x.short}`]({page}#card-{x.name}): " + (f"{self.t[CLASH]}: {label}" if x.is_clash else label)

    def heading(self, x):
        """the heading of a card, with the place that the list links to"""
        return ([f'<a id="card-{x.name}"></a>', ""] if self.d.piece or len(self.d.order) > MAX_POINT else []) + [f"### {x.rows} `{x.short}`", ""]

    def card(self, x):
        t, goal = self.t, self.d.node(x)
        arrow, plain = ("---", True) if x.is_clash else ("-->", False)
        lines = ["```mermaid", "flowchart LR"]
        lines += ["  " + self.box(self.d.node(x, p)) for p in x.words] + ["  " + self.box(goal)]
        if len(x.words) + 1 > MAX_NODES:
            self.problems.append(f"{self.d.rel}: TOO LARGE: {x.name} has {len(x.words) + 1} boxes, at most {MAX_NODES}")
        for p, w in x.words.items():
            word = w if w in ("NEEDED", "IDLE") else t["hand"].format(x.hand[p]).replace("`", "") if p in x.hand else t[NOT_STUDIED]
            lines.append(f"  {self.d.part[(x, p)]} {'-.->' if w == 'IDLE' and not plain else arrow}|\"{word}\"| {goal.id}")
        lines += STYLES + ["```"]
        if not x.words:
            out = [*self.heading(x), t["bare"].format(self.label(goal), x.verdict), "",
                   f"<details><summary>{t['open']}</summary>", "", *lines, ""]
            out += [t["inside"].format(x.inside), ""] if x.inside else []
            return out + [t["links_bare"].format(*self.links(x)), "", "</details>", ""]
        said = t["cannot"].format(self.point_link(x), self.label(goal), x.verdict, len(x.words), t[CLASH]) if x.is_clash \
            else t["follows"].format(self.label(goal), x.verdict)
        out = [*self.heading(x), said, "",
               f"<details><summary>{t['open']}</summary>", "", *lines, "", t["aside"], ""]
        # the last column says where else a premise is part of a clash
        head = "card_head_no_clash" if not self.d.reached else "card_head" if self.d.sided and all(self.d.parts(c) for c in self.d.reached) \
            else "card_head_points"
        end = " |" if self.d.reached else ""
        out += [t[head], "|---|---|---" + ("|---|" if end else "|")]
        for p in x.words:
            node = self.d.node(x, p)
            where = ", ".join(self.point_link(c) for c in self.d.points_of(node) if c is not x) or "-"
            out.append(f"| {self.label(node)} (`{p}`) | {t[x.answer([p])]} | {self.behind(x, p)} |" + (f" {where} |" if end else ""))
        free = [p for p, w in x.words.items() if w != "NEEDED" and p not in x.hand]
        for s, word in x.sets.items():
            # the largest sets that can go, and the smallest that cannot: the others follow from them
            if word == "IDLE" and not any(w == "IDLE" and s < o for o, w in x.sets.items()) or word == "NEEDED":
                names = ", ".join(f"`{p}`" for p in x.words if p in s)
                why = t["idle_set"] if word == "IDLE" else t["found"]
                out.append(f"| {t['together'].format(names)} | {t[x.answer(s)]} | {why} |" + (" -" + end if end else ""))
        unknown = [c for k in range(2, len(free) + 1) for c in combinations(free, k) if x.answer(c) == NOT_STUDIED]
        if unknown:
            names = ", ".join(f"`{p}`" for p in free)
            out.append(f"| {t['several_rest' if x.sets else 'several'].format(names)} | {t[NOT_STUDIED]} | {t['several_no_model']} |" + (" -" + end if end else ""))
        total, answered, rest = x.states()
        out += [""] + ([t["rest"].format(t[TOGETHER if x.is_clash else OPEN])] if len(free) < len(x.words) else [])
        out += [t["states"].format(total, answered, rest, "Of the" if self.lang == "en" else of_the(total))] + ([t["inside"].format(x.inside)] if x.inside else [])
        return out + ["", t["links"].format(*self.links(x)), "", "</details>", ""]

    def links(self, x):
        return [LIVE + raw(self.d.repo, rel) for rel in (f"{x.topic}/snippets/{x.id}.lean", f"{x.topic}/controls/{x.id}_control.lean")]

    def name(self):
        """(file name of the topic page, its title)"""
        page = self.d.pages[self.lang]
        m = re.search(r"^# (.+)$", sources.read(self.d.root, page), re.M)
        return os.path.basename(page), m.group(1) if m else self.d.topic

    def lead(self):
        return self.t["lead_no_clash" if not self.d.clashes else "lead" if self.d.sided else "lead_no_sides"].format(self.name()[0])

    def limits(self):
        t = self.t
        return t["limits_no_clash"] if not self.d.reached else t["limits_text"] if self.d.sided else "\n".join([t["limits_no_sides"], *t["limits_text"].split("\n")[1:]])

    def sums(self):
        """(theorems, states, answered, NOT STUDIED) of the page"""
        counts = [x.states() for x in self.d.order]
        return (len(counts), *(sum(c[i] for c in counts) for i in range(3)))

    def body(self):
        """the points, the switches and the cards: a whole map, or one part of it"""
        t = self.t
        out = self.sides_part() + (self.elsewhere() if self.d.piece else []) + self.all_switches() + self.declared()
        out += [t["cards"], "", t["cards_text"].format(t[NOT_STUDIED]), "", t["browser"], "", *self.card_list()]
        for x in self.d.order:
            out += self.card(x)
        return out + [t["limits"], "", self.limits(), ""]

    def text(self):
        t = self.t
        out = [t["twin"], "", t["title"].format(self.name()[1]), "", self.lead(), "", t["aside"], ""]
        return "\n".join(out + self.body() + [t["total"].format(*self.sums())]) + "\n"

    # --- a map in parts ---

    def elsewhere(self):
        """the theorems of other parts that use a box of this page, or that this part names too"""
        out = []
        for x, common in self.d.outside:
            why = self.t["shares"].format(" ".join(self.label(n) for n in common)) if common else self.t["bears"]
            where = self.d.home[x]
            place = f"{self.t['in_part'].format(self.d.divided.index(where) + 1)}, {where.title[self.lang]}"
            out.append(self.card_link(x, self.page(x)) + (f" ({self.point_link(x)})" if x.is_clash else "") + f" - {place} - {why}")
        return [self.t["elsewhere"], "", *out, ""] if out else []

    def part_text(self):
        """the page of one part, with what a reader needs who opens it first"""
        t, parts, here = self.t, self.d.divided, self.d.piece
        k, index = parts.index(here), f"MAP{'.it' if self.lang == 'it' else ''}.md"
        lead = [t["part_of"].format(k + 1, len(parts), index, self.name()[0]), t["part_sided" if self.d.sided else "part_no_sides"]]
        lead += [t["numbers"] if self.d.clashes else t["part_no_clash"]]
        out = [t["twin"].replace("MAP", f"MAP-{here.id}"), "", f"# {here.title[self.lang]}", "", *lead, "", t["aside"], ""]
        out += self.body() + [t["total_part"].format(*self.sums()), ""]
        around = [self.part_link(p) for p in parts[max(k - 1, 0):k]] + [f"[{t['whole']}]({index})"] + [self.part_link(p) for p in parts[k + 1:k + 2]]
        return "\n".join(out + [" - ".join(around)]) + "\n"

    def part_link(self, part):
        return f"[{self.t['in_part'].format(self.d.divided.index(part) + 1).capitalize()}: {part.title[self.lang]}]({part.file(self.lang)})"

    def index(self):
        """MAP.md of a divided map: what it is, the questions with their counts, the legend, the total"""
        t, parts = self.t, self.d.divided
        out = [t["twin"], "", t["title"].format(self.name()[1]), "", self.lead(), "", t["aside"], "", t["index_lead"].format(len(parts)), "",
               t["questions"], "", t["index_head"], "|---|---|---|---|---|---|---|"]
        for k, part in enumerate(parts, 1):
            view = Page(self.d.view(part), self.lang)
            count, *states = view.sums()
            cells = [k, f"[{part.title[self.lang]}]({part.file(self.lang)})", count, len(view.d.clashes), *states]
            out.append("| " + " | ".join(map(str, cells)) + " |")
        out += ["", *([t["points_mean"], ""] if self.d.clashes else []), t["total"].format(*self.sums()), "", self.legend(), "", *self.texts(), t["contents"], ""]
        for part in parts:
            out += [self.part_link(part) + ":", "", *(self.card_link(x, part.file(self.lang)) for x in self.d.order if self.d.home[x] is part), ""]
        return "\n".join(out + [t["limits"], "", self.limits()]) + "\n"


def unread(node):
    """whether a premise names a source and the record says "not stated": nobody opened that source for the page"""
    return any(r["status"] == sources.NOT_STATED and r["sources"] for r in node.records)


def raw(repo, rel):
    """the address of the plain file, from the address of the repository in repo.tsv"""
    m = re.fullmatch(r"https://github\.com/([\w.-]+/[\w.-]+?)/?", repo["url"])
    if not m:
        raise config.ConfigError(f"repo.tsv: a map needs a url of the form https://github.com/owner/name, not {repo['url']}")
    return f"https://raw.githubusercontent.com/{m.group(1)}/main/{rel}"


# --- the exports ----------------------------------------------------------------------------------------------

def argdown(debate):
    """The same map for the Argdown tools. A view: Argdown checks none of it."""
    out = ["===", f"title: \"The map: {debate.topic}\"",
           "subTitle: \"A view. Argdown checks nothing here; each argument names the Lean theorem that does.\"", "===", "",
           "// #reconstructed: not written in the text. #added: in none of the texts, added to compare them.",
           "// declared: true marks what a person declared and Lean did not check (one box in several theorems).", ""]
    if debate.forms is not None:
        out[-1:] = [f"// Of a box in several theorems Lean checked the form alone, not the meaning: {FORMS}.", ""]
    tag = {sources.RECONSTRUCTED: "reconstructed", sources.FACT: "fact", sources.BARE_FACT: "fact #no-source", sources.STATED: "stated",
           sources.ATTRIBUTED: "reported", sources.DEFINITION: "definition", sources.NOT_STATED: "source-not-stated",
           sources.CASE: "condition-of-the-case"}
    for node in debate.nodes.values():
        if node.kind == "clash":
            continue
        tags = []
        if node.kind == "premise":
            who = node.sides if debate.held(node) else [f for r in node.records for f in r["sources"].split(",") if f]
            who = who + ([f"example-of-{node.example}"] if node.example else [])
            tags = ["#" + x for x in dict.fromkeys(who + (["added"] if node.side == ADDED else ["source-not-read" if s == sources.NOT_STATED and unread(node) else tag[s] for s, _ in node.status]))]
        data = " {declared: true}" if len(node.at) > 1 or node.side == ADDED else ""
        out.append(" ".join([f"[{node.id}]: {node.label['en']}", *tags]) + data)
    for x in debate.order:
        data = [f'row: "{x.rows}"', f'verdict: "{x.verdict}"', f'lean: "{x.name}"']
        for key, names in (("idle", [p for p, w in x.words.items() if w == "IDLE"]),
                           ("notStudied", [p for p in x.words if x.answer([p]) == NOT_STUDIED])):
            data += [f"{key}: [" + ", ".join(f'"{p}"' for p in names) + "]"] if names else []
        said = "Cannot all hold: " + debate.node(x).label["en"] if x.is_clash else debate.node(x).label["en"]
        out += ["", f"<{x.short}>: {said} {{{', '.join(data)}}}", ""]
        out += [f"({k}) [{debate.part[(x, p)]}]" for k, p in enumerate(x.words, 1)] + ["----"]
        goal = debate.node(x).id
        out.append(f"({len(x.words) + 1}) [{goal}]" + (f": The {len(x.words)} statements above cannot all hold." if x.is_clash else ""))
        if x.is_clash and len(x.words) == 2:  # `><` joins two statements: a clash of more has no such form
            a, b = (debate.part[(x, p)] for p in x.words)
            out += ["", f"[{a}]", f"  >< [{b}]"]
    return "\n".join(out) + "\n"


def export(debates):
    out = {"about": "What Lean checked for each debate, as boxes and switches. A premise set aside is not denied. A state follows "
                    "from a set in `sufficient` that it contains, is left open by a set in `modelled` that contains it, and is else "
                    "NOT STUDIED. `declared` marks what a person declared and Lean did not check.",
           "generated_by": "tools/map.py", "topics": []}
    if any(d.forms is not None for d in debates):
        out["about"] += " `forms` gives what Lean said of the form alone of every two statements declared as one, never of their meaning."
    for d in debates:
        nodes = [{"id": n.id, "kind": n.kind, "label_en": n.label["en"], "label_it": n.label["it"], "side": n.side,
                  "status": [s for s, _ in n.status], "disputed": d.disputed(n), "declared": len(n.at) > 1 or n.side == ADDED,
                  **({"sides": n.sides} if len(n.sides) > 1 else {}), **({"example_of": n.example} if n.example else {}),
                  "at": [{"theorem": t.name, "part": p or "conclusion"} for t, p in n.at]} for n in d.nodes.values()]
        rows = []
        for t in d.order:
            total, answered, rest = t.states()
            rows.append({"argument": t.id, **({"also": t.also} if t.also else {}), "theorem": t.name, "verdict": t.verdict, "clash": t.is_clash, "conclusion": d.part[(t, "conclusion")],
                         "premises": [{"name": p, "node": d.part[(t, p)], "word": w, "model_by_hand": t.hand.get(p, "")} for p, w in t.words.items()],
                         "sufficient": [sorted(s) for s in t.sufficient()], "modelled": [sorted(s) for s in t.modelled()],
                         "states": {"all": total, "answered": answered, "not_studied": rest}})
        out["topics"].append({"topic": d.topic, "nodes": nodes, "theorems": rows})
        if d.divided:
            out["topics"][-1]["parts"] = [{"id": p.id, "title_en": p.title["en"], "title_it": p.title["it"], "theorems": [t.name for t in d.order if d.home[t] is p],
                                           "also": [t.name for t in p.also]} for p in d.divided]
        if d.forms is not None:
            out["topics"][-1]["forms"] = [{k: r[k] for k in FORMS_HEADER[1:]} for r in d.forms.values()]
    return json.dumps(out, indent=1, ensure_ascii=True) + "\n"


# --- the check ------------------------------------------------------------------------------------------------

def build(debate):
    """({file: text}, problems)"""
    pages = [Page(debate, lang) for lang in ("en", "it")]
    made = {f"{debate.topic}/MAP{end}": page.index() if debate.divided else page.text() for page, end in zip(pages, (".md", ".it.md"))}
    made[f"{debate.topic}/map.argdown"] = argdown(debate)
    for part in debate.divided:
        for lang in ("en", "it"):
            pages.append(Page(debate.view(part), lang))
            made[f"{debate.topic}/{part.file(lang)}"] = pages[-1].part_text()
    return made, list(dict.fromkeys(p for page in pages for p in page.problems))


def print_states(root):
    grand = [0] * 5
    by_topic = {}
    for t in theorems(root).values():
        by_topic.setdefault(t.topic, []).append(t)
    for topic, items in by_topic.items():
        items = [t for t in items if t.words]
        counts = [t.states() for t in items]
        row = [len(items), *(sum(c[i] for c in counts) for i in range(3)), sum(c[2] == 0 for c in counts)]
        grand = [a + b for a, b in zip(grand, row)]
        print("{0}: {1} theorems with a named premise, {2} states, {3} answered, {4} NOT STUDIED; every state answered for {5}".format(topic, *row))
    print("all: {0} theorems with a named premise, {1} states, {2} answered, {3} NOT STUDIED; every state answered for {4}".format(*grand))


def main(argv):
    write, args = "--write" in argv, [a for a in argv if a != "--write"]
    states = bool(args) and args[0] == "states"
    root = (args[1:] if states else args) or [config.find_root()]
    if len(root) != 1 or root[0].startswith("-"):
        print("usage: python3 tools/map.py [--write | states] [ROOT]")
        return 2
    root = root[0]
    made, problems, debates, left = {}, [], [], []
    try:
        if states:
            print_states(root)
            return 0
        rows = config.load(root)
        for row in rows:
            old = [f for f in ("MAP.md", "MAP.it.md", "map.argdown") if os.path.exists(os.path.join(root, row["topic"], f))]
            pages = [f for f in sorted(os.listdir(os.path.join(root, row["topic"]))) if PART_PAGE.fullmatch(f)]
            if row["map"] == "-":
                problems += [f"{row['topic']}/{f}: STALE, topics.tsv gives {row['topic']} no map" for f in old + pages]
                continue
            debate = Debate(root, row, config.repo(root))
            files, more = build(debate) if not debate.problems else ({}, [])
            problems += debate.problems + more
            made.update(files)
            left += [f"{row['topic']}/{f}: STALE, no part has this page: remove it" for f in pages if files and f"{row['topic']}/{f}" not in files]
            debates.append(debate)
    except (config.ConfigError, OSError) as e:
        print(f"map: {e}")
        return 1
    if os.path.exists(os.path.join(root, FORMS)):
        known = {d.topic for d in debates}
        for n, line in enumerate(sources.read(root, FORMS).splitlines()[1:], 2):
            if line.split("\t")[0] not in known:
                problems.append(f"{FORMS}:{n}: STALE LINE, {line.split(chr(9))[0]} has no map")
    if not debates and not problems and not os.path.exists(os.path.join(root, EXPORT)):
        print("map: no topic of topics.tsv has a map, nothing to do")
        return 0
    if debates and not problems:
        made[EXPORT] = export(debates)
    elif not debates and os.path.exists(os.path.join(root, EXPORT)):
        problems.append(f"{EXPORT}: STALE, no topic of topics.tsv has a map")
    written = write and not problems
    if written:
        for rel, text in made.items():
            os.makedirs(os.path.dirname(os.path.join(root, rel)), exist_ok=True)
            with open(os.path.join(root, rel), "w", encoding="utf-8", newline="\n") as fh:
                fh.write(text)
    elif not write:
        for rel, text in made.items():
            if not os.path.exists(os.path.join(root, rel)) or sources.read(root, rel) != text:
                problems.append(f"{rel}: STALE, run python3 tools/map.py --write")
    problems += left
    for p in problems:
        print(p)
    for d in debates:
        line = f"{d.topic}: {d.examined} rows of map.tsv used of {d.expected} expected"
        if not d.problems:
            counts = [t.states() for t in d.order]
            kinds = [n.kind for n in d.nodes.values()]
            line += f"; {len(d.order)} theorems, {kinds.count('premise')} premises, {kinds.count('conclusion')} conclusions, " \
                    f"{kinds.count('clash')} clashes; {sum(c[0] for c in counts)} switch states, " \
                    f"{sum(c[1] for c in counts)} answered, {sum(c[2] for c in counts)} NOT STUDIED"
            words = [r["word"] for r in d.forms.values()] if d.forms is not None else []
            pairs = sum(len(d.pairs(n)) for n in d.nodes.values())
            line += f"; {pairs} pairs counted as one, " + (f"{words.count(SAME)} of the same form, {words.count(DIFFERENT)} of a different form"
                                                           if d.forms is not None else "form not checked")
            line += f"; {len(d.divided)} parts" if d.divided else ""
        print(line)
    print(f"map: {len(problems)} problem(s)" + (", nothing written" if write and not written else ""))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
