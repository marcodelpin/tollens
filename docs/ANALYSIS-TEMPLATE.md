**English** | [Italiano](ANALYSIS-TEMPLATE.it.md)

# Analysis page template

The skeleton of an analysis page made with Tollens, and the checklist of rule 5.3 of the
[method guide](METHOD.md). Copy the block below into the page, replace every `<...>`, and keep the
sections in this order. A section that does not apply (a D section for a single published text)
is left out, and the checklist says so with "n/a". Rule numbers refer to the method guide.

````markdown
# <Title: what is analysed, in a few words>

**Synopsis.** <What was analysed and its size; what the method says and does not say (4.2); the
main results in a few bullets; who prepared it and with which tools (1.4).> (4.10: this is page 1; a
page break follows.)

Lean <version of lean-toolchain>, core only. Method guide v<N>.
Status of the analysis: <status line of tools/depth.py, or "not yet registered in ids.tsv">.
Search level: <0 | 1 | 2 | 3> (<the count of fact premises that reach a higher level, if any; the
cap at level 2, the stopping point at level 3>) (2.9).

## How to read this page (4.1)

- **Position N**: a line of reasoning assembled from the listed units, not a person (2.1).
- **A bare number** (12): a unit of the record, <a message | a paragraph> (1.2).
- **`<PREFIX>1_<name>` ... `<PREFIX>n_<name>`**: the theorems of this page, in page order (3.1).
  <One line per other code family or code-font name the page uses; one line per old code that
  collides with another meaning.>
- **Tags**: `[fact]` a claim about the world; `[moral premise]` a value; `[definition]` a choice
  of words; `[taste]` a preference, with nothing to settle and kept out of the verdicts;
  RECONSTRUCTED: no unit states it, added so that the argument follows (2.2).
- **Verdicts**: VALID, INVALID, INCONSISTENT, CONSISTENT, CONDITIONAL, as in the README. VALID
  means the conclusion follows from the premises, not that it is true (4.2). Each verdict has the
  colour of what Lean produced for it (a proof, a countermodel, a proof of False, a model), not of
  its truth (4.8).
- **Marks** (4.9): `*` (VALID only) a fact premise has less evidence than its kind of claim needs;
  `+` a premise is RECONSTRUCTED; `=` (VALID only, views of a pair) a premise both sides accept,
  not verified. A mark is not a verdict word. `*1/2`: a fact premise has evidence of grade 1 where
  its kind of claim needs 2 (scale 0-4). Found / needed; not a probability. Every chip keeps its
  verdict tint; border: no mark solid; `*` dashed; `=` alone double; `+` alone dotted.
- **Claim classes** (2.7): class G grave charge, needs 4; class X extraordinary, needs 4; class H
  harm or trend with a cause, needs 3; class P population, needs 2; class O ordinary, needs 1 (2 if
  disputed); class S self-report, needs 1; class T taste, needs none. Class letters are not scope
  letters.
- **Evidence grade** (2.8): 0 none; 1 said; 2 a single study read at the source; 3 replicated; 4
  corpus. It measures the evidence read, not the truth of the claim.
- **Search level** (2.9): 0 text only; 1 cited sources checked; 2 bounded search; 3 full research.
- **Colours** (4.8): <one line per colour: what it marks, and the letter, word or mark that carries
  the same meaning; the contrast ratio of its text>.
- **Participant letters** (D, participants view only, 1.3): <A, B, ...: pseudonyms, one colour
  each, the same on every page; one line per letter that also means something else here (3.1)>.

## The text (1.1, 1.2, 1.4, 1.5)

- Source: <F id, or "a private discussion, not published">.
- Units: <n>, numbered from the first one read; still truncated: <0 | list>.
  <If not 0: "Every finding below holds in this record.">
- Senders (D, 1.5): confirmed for <n> of <m> units (<k> by own header, <j> by adjacency in one
  view); unresolved: <0 | list>. The per-unit record of the evidence is private.
- Participants' copy (D, 1.3): pseudonyms <shown | not shown>, decided by the commissioner on
  <date>.
- Author of this analysis: <stake in the question>; <units written by the author, if any>.
- AI use: <what was written with AI assistance, and who checked it>.

## Positions (2.1)

- **Position 1** (units <list>): <the line of reasoning, one or two sentences>.
- **Position 2** (units <list>): <...>.

## Participants (D, participants view only, 1.3, 1.5, 2.1)

| record test | participant A | participant B |
|---|---|---|
| <n. the question> | <result per claim, with confirmed unit numbers> | <...> |

<Test results only: no total, no score, no ranking of participants. Units with an unresolved
sender are not used (1.5).>

## Theorems (4.3)

### <PREFIX>1_<name>

1. **Verdict.** <VERDICT><marks computed from the premise record, 4.9>, <what its premises rest
   on, in the terms of 2.3> (4.2). <One footnote per mark, in the words of 4.9; for `*`, the
   search clause of 2.9.>
2. **Question.** <the question the theorem answers>.
3. **Argument.** <premise by premise, with its Lean name, its tag and its units>.
4. **What it shows.** <...>.
5. **What stays open.** <...>.

<One block per theorem. Where a unit has two readings, one theorem per reading (2.4).>

## Premises and their status (2.3, 2.6, 2.7, 2.8, 2.9)

| premise (Lean name) | tag | status in the record | units | class (reason) | required | grade | searched | external evidence, analyst-added |
|---|---|---|---|---|---|---|---|---|
| `<name>` | `[fact]` | source given: <F id or reference> / no source given / RECONSTRUCTED / disputed by <unit> | <units> | class <G / X / H / P / O / S / T> (<questions answered in order, trigger words quoted; class X: contrary source ids>; <retrospective, if set after the evidence>) | <0-4 / none> | <0-4> | <yes / no; level 2 and 3 only> | <none | study n: supports / contradicts / another population> |

<A premise that is not `[fact]` has "-" in the class, required, grade and searched columns.>
Theorems whose mark changes under the neighbouring class (2.7): <list, with the class that changes
it | none>.

## External evidence, analyst-added (2.6)

| study | year | venue | population | read at the primary source | type, team, dataset, replicates | bears on | bearing |
|---|---|---|---|---|---|---|---|
| study <n>: <title or reference> | <year> | <journal, publisher, institution> | <who or what it measured> | <yes, in full | abstract only | no, summary only> | <type; team; dataset; replicates study m / none> | `<premise>` | <supports | contradicts | another population> |

<Found by the analyst, not given by any unit; credited to no participant and to no author of the
text.>

## Findings (2.5, 4.6)

| record test | Position 1 | Position 2 |
|---|---|---|
| <n. the question> | <result, with unit numbers> | <result, with unit numbers> |

<A claim about a group carries its count and its unit numbers (4.6).>

## Disagreement map (4.7)

### Position 1 and Position 2

| crux | kind | how it could be settled | units |
|---|---|---|---|
| `<claim>` | <fact / definition / moral / taste> | <fact: the data or study that would decide it / definition: the terms to agree on / moral: argued, may stay open / taste: a preference, nothing to settle, in no verdict> | <units> |

Agreed: <the claims both sides hold, with units | nothing found in the record>.
Agreed, not verified (4.7, 4.9): <`<premise>` (class <c>: needs grade r, has g; units of each
side) | none>.
Verdicts in this pair (4.9): <`<theorem>`: VERDICT with its marks in this pair, `=` in place of
`*` for common ground, `=*` for classes G and X>.

<One block per pair of positions that disagree; D, participants view only: one block per pair of
participants, on confirmed units (1.5).>

## What each side gives up (4.5)

- **Position 1**: <the premises it drops if a finding against it is accepted>.
- **Position 2**: <...>.

## Review (5.1, 5.2)

- Human review: <none yet | asked of the holders on <date>; denied premises: <list>>.
- Consent to publish: <n/a | recorded on <date>>.

## Checklist (5.3)

<The checklist below, filled.>
````

## Checklist of rule 5.3

Each line is answered "yes", "no" (with the reason) or "n/a" (with the scope that does not apply).

| rule | question | answer |
|---|---|---|
| 1.1 | Is every unit recovered in full, or are the truncated units listed and the findings marked "in this record"? | |
| 1.2 | Are the units numbered once, and does every bare number on the page fall inside the range? | |
| 1.3 | D: are the participants absent by name from every published file, and do quotations drop the addressee? Is the commissioner's decision on the participants' copy recorded with its date, and does a public page carry no participants view? | |
| 1.4 | Are the analyst's stake and the use of AI stated, and are the analyst's own units cited as such? | |
| 1.5 | D: is the sender of every unit confirmed by its own header or by adjacency in one view, never carried across views, with the unresolved units marked and the per-unit evidence kept? | |
| 2.1 | Does every position list at least one unit (T: cite its source id)? D: is every result about a participant a record test result with unit numbers, with no total, score or ranking? | |
| 2.2 | Is every premise tagged (`[fact]`, `[moral premise]`, `[definition]`, `[taste]` or a label of the topic), and every added premise marked RECONSTRUCTED? | |
| 2.3 | Does every Lean hypothesis of a cited theorem have one status row, describing the record only? | |
| 2.4 | Does every unit with two readings have one theorem per reading? | |
| 2.5 | D: has every record test been run on every position, the analyst's included, with no fallacy label on a person? | |
| 2.6 | Is every analyst-added study recorded with year, venue, population and whether it was read at the primary source, credited to no participant, and kept out of the status column? | |
| 2.7 | Does every `[fact]` premise of a cited theorem have a class, a required grade and a reason with the questions answered in order, set before its evidence was read and blind to the holder (or declared retrospective)? Does every class X reason cite contrary sources of grade 3 or more, and are the theorems that change under the neighbouring class listed? | |
| 2.8 | Does every `[fact]` premise of a cited theorem have an evidence grade on the evidence read, with every source counted recorded by type, team, dataset, replication and reading, and does each theorem take the lowest grade of its fact premises? | |
| 2.9 | Does the status line state the search level, the lower level where it does not hold for every fact premise with the count of those that reach the higher one, and is every missing source described by what was done, never as absent? | |
| 2.10 | Was every source the page attributes a claim to opened, or named as not obtained with what was tried (open-access copy, institutional repository, preprint, author page, archive.org texts and web snapshots)? | |
| 3.1 | Does the page use one code scheme, with no letter that already means something to its reader? | |
| 3.2 | Is every verdict one of the five words, with countermodels named as evidence of INVALID? | |
| 3.4 | Does every theorem cited as INVALID have its line in `tools/steps.tsv`, saying whether the text takes the step, points the gap out, or does not state the step in this form? | |
| 4.1 | Does the page open with "How to read this page", covering every code, tag, verdict word, bare number, code-font name, colour, pseudonym letter, mark, claim class, the grade scale and the search level? | |
| 4.2 | Does every verdict line, for every theorem, say what its premises rest on? | |
| 4.3 | Does every theorem have the five fields? | |
| 4.4 | Is the page free of addresses to a reader, with internal points kept in an internal file? | |
| 4.5 | D: does the summary state findings with unit numbers and what each side gives up, for every position? | |
| 4.6 | Does every claim about a group carry its count and its unit numbers? | |
| 4.7 | Does every pair of positions that disagree (D: and of participants, in a participants view) have its cruxes, each with a kind (fact, definition, moral, taste) and how it could be settled, and what the two sides agree on, with the common ground not verified listed apart? Is every taste crux kept out of the verdicts? | |
| 4.8 | Does every colour come with a letter, a word or a mark, does the page read the same in greyscale and in print, are the contrast ratios recorded, and does every verdict have the colours of what Lean produced for it? | |
| 4.9 | Does every verdict carry the marks its premise record gives (`*` with its number, `+`, and `=` in the views of a pair), each with its footnote, with `*` and `=` on VALID only? | |
| 4.10 | Is page 1 a cover with a title and a synopsis of the results, do the status line and legend open page 2, do main sections start a page, are theorem blocks, table rows, legend and status line unsplit, do verdict chips keep their colour in print, and is single-audience material in an appendix? | |
| 4.11 | Does the source line say the text was analysed in full, or name what is missing and its effect, with no tool names, file names, test labels or revision notes in the text? | |
| 5.1 | Have the holders been asked "is this your premise?", or does the page say "human review: none yet"? | |
| 5.2 | D: is the consent of the participants recorded before publication? | |
| 5.3 | Does the page state the method guide version beside its Lean version line, and its search level on its status line? | |
