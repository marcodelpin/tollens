**English** | [Italiano](METHOD.it.md)

# Method guide - how an analysis of a text is made with Tollens

Method guide version: **21** (2026-12-25)

This guide is the process to follow when Tollens is used to analyse a text: a published piece (an
article, a ruling, an editorial) or a discussion among several people. It is written for whoever
does the analysis, a person or an AI agent, and it is refined over time: each refinement changes a
rule, raises the version and adds a row to the refinement log at the end. The root `README.md`
says what Lean checks and what the verdict words mean; this guide says how the text is collected,
mapped, formalized, presented and reviewed before and after Lean is run. The page skeleton and
the checklist are in [`ANALYSIS-TEMPLATE.md`](ANALYSIS-TEMPLATE.md).

## Terms

- **Unit**: the smallest piece of the text that is cited: a message of a discussion, a paragraph
  of a published text.
- **Record**: the collected text with its units numbered (rule 1.2).
- **Position**: a line of reasoning assembled from listed units (rule 2.1).
- **Record test**: a question asked of every position against the record, for example "does any
  unit give a source for this fact?", "does any unit answer this objection?", "does the summary of
  this position match the units it cites?". An analysis lists its record tests once, numbered, and
  runs each on every position (rule 2.5).
- **Participants view**: a view of the record of a discussion that shows the sender of each unit by
  pseudonym (rules 1.3, 1.5). The other views show positions only.
- **Commissioner**: whoever asked for the analysis.
- **Crux**: a claim that one side of a disagreement asserts and the other denies or lacks (rule
  4.7).
- **Analyst-added evidence**: a study or a dataset that the analyst found and that no unit of the
  record gives (rule 2.6).
- **Claim class**: the kind of a fact claim, which sets the evidence grade the claim needs (its
  **required grade**): class G, X, H, P, O, S or T (rule 2.7). A class letter is always written
  after the word "class" or in the class column, so that it is not read as a scope letter.
- **Evidence grade**: a number from 0 to 4 that measures the body of evidence read for a fact
  premise (rule 2.8); it is not a probability and says nothing of truth.
- **Search level**: how far the sources of an analysis were searched, from 0 (the text only) to 3
  (full research), declared on the status line (rule 2.9).
- **Common ground** of a pair: a fact premise that at least one holder of each side of the pair
  asserts or concedes (rules 4.7, 4.9).
- **Mark**: a sign after a verdict word (`*`, `+`, `=`), computed from the premise record, that says
  what the verdict rests on (rule 4.9). A mark is not a verdict word.
- **Scope** of a rule: **G** any analysis; **D** an analysis of a discussion only; **T** the
  variant for a single published text, given where it differs from G.
- **Check**: how a breach is found. *Mechanical*: a script of this repository finds it (the script
  is named). *Written*: the analyst confirms it in the checklist of the page, and a reviewer can
  confirm it by reading. Where a mechanical check is planned but not yet written, the rule says so;
  until then the check is written.

## 1. Collect

### 1.1 Recover the whole text first (G)

- **Rule.** Recover every unit in full before any finding is written. List any unit still cut
  short (an exported preview, a collapsed quote, a page behind a paywall); while the list is not
  empty, every finding holds "in this record" and says so.
- **Why.** A verdict on a cut unit judges another text: the missing sentence can be the premise
  or the qualification on which the verdict turns.
- **Example.** A message ends with "..." in the export; the full message adds "but only for paid
  work". The reading "the speaker rejects the practice" becomes "the speaker rejects it for paid
  work".
- **Check.** Written: one "truncated: yes/no" flag per unit in the record; the page states the
  number of units still truncated.

### 1.2 Number the units once (G)

- **Rule.** Number the units once, in order, from the first one read; the numbers never change
  afterwards. In the pages a bare number always means a unit, and any other number carries its
  unit of measure or its name.
- **Why.** A renumbered record breaks every citation already written, and a bare number that is
  sometimes a unit and sometimes a count is read the wrong way.
- **Example.** "Position 2 rests on 7 and 12" means units 7 and 12; "seven messages" is a count.
- **Check.** Written: every unit reference on the page falls inside the numbered range.

### 1.3 Participants stay private (D)

- **Rule.** Participants of a discussion get pseudonyms kept in a private file outside the
  published pages; no name appears in any output; a quotation drops the person it is addressed to.
  A participants view may show the pseudonym of each unit's sender, with one stable colour per
  participant, the same on every page of the analysis (rule 4.8); the pseudonym letters are listed
  in the legend (rule 4.1), and a letter that also means something else to the reader (rule 3.1)
  gets a legend line saying which is which. The private record may carry a participants view.
  Whether the copy written for the participants carries one is decided per analysis by the
  commissioner, and the decision is recorded with its date. A public page carries none.
- **Why.** Positions are judged, not people. Without the senders a participant cannot tell who said
  what, nor see their own line of reasoning; in a small group a pseudonym can be traced back to a
  person, so what the group sees is the commissioner's decision, not the analyst's.
- **Example.** "As I told you, <name>, the licence forbids it" is quoted as "the licence forbids it"
  (unit 14). In the participants view the same unit is shown as `B-14`, in the colour of B.
- **Check.** Written: the published files are compared with the private list of names before
  every commit; the list itself stays outside the repository. The commissioner's decision on the
  participants' copy is recorded in the internal file, with its date.

### 1.4 Declare the analyst (G)

- **Rule.** The page states the analyst's stake in the question and how AI was used. When the
  analyst also took part in the discussion, their units are cited as "by the author of this
  analysis" and are tested like every other unit.
- **Why.** A reader weighs an analysis differently when its author holds one of the positions;
  saying so is the condition for testing those units alike.
- **Example.** "The author of this analysis wrote units 5 and 9 and holds Position 1. The
  formalization and the draft text were written with AI assistance and checked by the author."
- **Check.** Written: the two fields of the template are filled.

### 1.5 Confirm the sender of every unit from the record (D)

- **Rule.** The sender of every unit is confirmed from the record: by the unit's own name header,
  or by its adjacency to a unit whose sender is confirmed, observed in one view (one screen, one
  page, one export) with no other unit in between. A sender is never carried across views: the
  last sender of one screen does not pass to the first unit of the next. A unit whose sender
  cannot be confirmed is marked "sender unresolved", and no statement about a participant (rules
  2.1, 2.5, 4.7) rests on it while it stays so. A private per-unit record keeps the evidence: the
  unit, the sender, and how the sender was confirmed (header, or adjacency in which view), or
  "unresolved".
- **Why.** A sender carried over from a neighbouring view put units under a participant whom the
  record did not show as their author; a result about that participant would then rest on units
  they may not have written.
- **Example.** "Unit 24: own header, view 3. Unit 25: no header, follows unit 24 in view 3 with
  nothing in between: same sender. Unit 26: first unit of view 4, no header: sender unresolved."
- **Check.** Written: the per-unit record has one row per unit, each with a header, an adjacency
  (and its view) or "unresolved"; the page states the number of unresolved units, and every
  statement about a participant cites confirmed units only.

## 2. Map

### 2.1 A position is a line of reasoning, not a person (D, T variant)

- **Rule.** A position is a line of reasoning assembled from listed units, named "Position N";
  several participants can share one, and one participant can hold parts of two. T: the position
  is the argument of the text, cited by its source id (F0001...). D: in a participants view (rule
  1.3) the line of each participant, made of the units confirmed as theirs (rule 1.5), may be
  tested as well. Whether it is consistent, and whether a claim in it gives a source, are record
  tests (rule 2.5) run on every participant alike; their results are reported per claim and per
  participant, with unit numbers, as test results, never as a grade, a score, a total or a
  ranking of participants.
- **Why.** A reader took a position code for a person, and read a finding on the position as a
  judgement on someone. Positions also hide the line of a single participant, whose consistency is
  a fair question; a grade or a ranking would turn the answer into a judgement on the person.
- **Example.** "Position 2 (units 3, 8, 21): a work made with a generator is not the author's own
  work." In a participants view: "Record test 5 (is the participant's line consistent?):
  participant B, consistent, units 3, 8, 12; participant D, units 4 and 19 cannot both hold."
- **Check.** Written: every position lists at least one unit; every result about a participant is
  a record test result with unit numbers, with no total, score or rank.

### 2.2 Tag every premise by kind (G)

- **Rule.** Each premise is tagged `[fact]`, `[moral premise]`, `[definition]` or `[taste]` in
  the Lean comment above it (a topic may add labels of its own, as the README says). `[taste]`
  marks a preference: nothing settles it, and rule 4.7 keeps it out of the verdicts. A premise
  that no unit states, added to make the argument follow, is marked RECONSTRUCTED. A premise that only sets the case a theorem
  is about ("there is a devaluation"), and that no text is named for, is tagged `[condition of the case]`: it is a claim of
  nobody. A comment with this tag that names a text is refused.
- **Why.** A reader who rejects a conclusion has to know whether the premise in question is a
  claim about the world, a value, a choice of words or a preference; an added premise must not
  pass for the author's.
- **Example.** `-- [fact] RECONSTRUCTED: the cost of the service grew after the change (no unit
  gives a figure)`. `-- [taste] the old layout looks better (unit 17)`.
- **Check.** Mechanical for published rows: `tools/depth.py` reads the tag lines of each theorem
  of a row registered in `ids.tsv`; it requires a source only on `[fact]` and `[EMPIRICAL ...]`
  tag lines, so a `[taste]` line needs none. A premise that `tools/premises.tsv` records as a fact without a source keeps the
  row at depth 1, unless its tag declares a condition of the case ([ADR 0008](adr/0008-depth-of-recorded-facts.md)). Written
  before the rows are registered.

### 2.3 Record the status of every premise (G)

- **Rule.** Each premise has one status: *source given* (which one), *no source given*,
  RECONSTRUCTED, or *disputed* (by which unit). "No source given" describes the sentence, not the
  person who wrote it. The status describes the record: evidence the analyst finds outside it
  does not change it, and goes in a column of its own (rule 2.6). How much evidence a fact
  premise has is its grade (rule 2.8), recorded beside the status, not in place of it.
- **Why.** The status is what a verdict rests on (rule 4.2); without it a premise with no source
  looks as solid as a premise with one.
- **Example.** `cost_grew`: no source given (unit 6); disputed by unit 11, which gives an older
  figure.
- **Check.** Written: one status row per Lean hypothesis of every cited theorem. Planned
  (mechanical): a premise record per analysis compared with the hypotheses that
  `tools/claims.py` already extracts from the snippets.

### 2.4 Name both readings (G)

- **Rule.** Where a unit or a text admits two readings, name both; each reading gets its own
  theorem.
- **Why.** Picking one reading in silence decides the verdict before Lean is run.
- **Example.** "Nobody asked for this" read as "no request was made" and as "no request was
  granted": two theorems, `Q2_no_request_made` and `Q2_no_request_granted`.
- **Check.** Written: the page lists the readings for each unit that has more than one.

### 2.5 Run every record test on every position (D)

- **Rule.** Every record test is run on every position, the analyst's included. Results are
  reported with unit numbers; a fallacy name is never attached to a person or to a message.
- **Why.** A test run on one side only is a choice of target, not a test; a fallacy label on a
  person is a verdict on the person.
- **Example.** "Record test 3 (an objection left unanswered): Position 1, objection in unit 10,
  no later unit answers it. Position 2, objection in unit 4, answered in unit 7."
- **Check.** Written: the matrix of positions by record tests has no empty cell.

### 2.6 Keep the evidence the analyst finds apart from the record (G)

- **Rule.** A study or a dataset that the analyst finds, and that no unit gives, is recorded as
  analyst-added, with its year, its venue, its population (who or what it measured), and whether
  it was read at the primary source or only through a summary. It is never credited to a
  participant or to the author of the text. The status of the premise in the record (rule 2.3,
  for instance "no source given in the record") stays as it is; the external evidence goes in a
  column of its own, with its bearing on the premise: supports, contradicts, or measures another
  population.
- **Why.** A study credited to a participant changes what the record says they wrote; a study
  read only through a summary may not say what the summary says; a study of another population
  may not bear on the claim at all.
- **Example.** "`cost_grew`: no source given in the record (unit 6). External evidence,
  analyst-added: a 2024 survey in a trade journal, small firms in one country, read at the
  primary source; supports, for that country only."
- **Check.** Written: every external source has its year, venue, population, "read at the primary
  source: yes/no" and "analyst-added"; the status column of rule 2.3 names no external source.

### 2.7 Class every fact claim before its evidence is read (G)

- **Rule.** Each `[fact]` premise gets one claim class, and the class sets the evidence grade
  (rule 2.8) the premise needs. The class is found by asking the questions below in this order, of
  the claim's own wording; the first "yes" decides.
  1. Class G, grave charge: does it charge an identifiable person or group with a grave wrong?
     Required grade 4, from documents or records, with independent sources of two or more kinds
     that converge; one testimony never suffices, whoever gives it.
  2. Class X, extraordinary: does it contradict a named body of evidence of grade 3 or more?
     Required grade 4; the reason cites the sources of that body.
  3. Class H, harm or trend with a cause: does it attribute a harm or a trend to a cause? Required
     grade 3.
  4. Class P, population: is it a general claim about a population or a tendency? Required grade 2.
  5. Class O, ordinary: is it a single event, rule or document, such that nobody is harmed if it is
     wrong? Required grade 1, or 2 once a unit disputes it.
  6. Class S, self-report: is it the speaker's report of their own preference, feeling or
     intention, not in their own favour and involving no third party? Required grade 1.
  7. Class T, taste: is it a preference that nothing settles? No grade is required: it is held,
     not proved; it is tagged `[taste]` (rule 2.2) and stays out of the verdicts (rule 4.7).

  Gravity (class G) and implausibility (class X) are separate questions: a claim can be grave and
  plausible, or harmless and implausible. The class is set before the evidence for the claim is
  read, and blind to the holder: the questions are asked of the wording with the holder's name
  and position set aside, so the same words get the same class whoever holds them. Each class is
  recorded with its reason (the questions answered in order, the words of the claim that gave the
  "yes" quoted, and for class X the ids of the contrary sources), who set it, and whether a unit or
  a reviewer disputes it; a premise that is not `[fact]` carries no class. A class set after the
  evidence was read is declared retrospective. A denial is classed by the same questions: once a
  grave charge has met grade 4, its denial contradicts a body of grade 4 evidence, is class X, and
  needs grade 4 itself. The page lists the theorems whose mark (rule 4.9) would change if a premise
  took the class next to its own in the order G X H P O S T.
- **Why.** The same evidence was enough for an ordinary claim and far too little for a grave one,
  and no rule said how much each kind of claim needs. A class chosen after the evidence is read,
  or after the holder is known, can be picked to fit the verdict one wants; asking the questions
  in a fixed order, on the wording alone, and recording the answers makes the choice open to
  review. Gravity raises the proof needed, as in the civil standard of proof that grows with the
  seriousness of the allegation.
- **Example.** An invented case. Unit 12: "the treasurer of the club kept the members' fees".
  Reason: "class G yes: 'the treasurer', 'kept the members' fees'". One member's account (unit 14)
  does not suffice, whatever its grade; the club's bank statements and an independent audit, two
  kinds of source that converge, can reach grade 4. If they do, the reply in unit 20, "the
  treasurer never touched the fees", is class X (contrary: the statements and the audit) and needs
  grade 4 as well. Unit 3, "I like dark chocolate", is class S: a witness who saw the speaker eat
  it gives grade 1, which suffices. "Dark chocolate tastes better" is class T.
- **Check.** Written: every `[fact]` premise of a cited theorem has a class, a required grade and a
  reason with the answers in order; every class X reason cites contrary sources of grade 3 or more;
  the history of the premise record shows each class set before its evidence, or the class is
  declared retrospective; the page lists the theorems that change under the neighbouring class.
  Mechanical where the premise record is built by a script that checks these points.

### 2.8 Grade the evidence for every fact premise (G)

- **Rule.** Each `[fact]` premise gets an evidence grade from 0 to 4, on the body of evidence
  actually read for it, from the record (rule 2.3) and analyst-added (rule 2.6) alike:
  - 0 none: no source, or a source named but not read;
  - 1 said: hearsay, an anecdote, a testimony, "research" with no study named;
  - 2 single: one study or dataset read at the primary source and not replicated, however often it
    is cited; several experiments of one team count as one;
  - 3 replicated: two or more independent studies that converge, or one study and an independent
    replication of it;
  - 4 corpus: a systematic review, or three or more independent studies by two or more methods that
    converge, with a recorded search for contrary evidence.

  Independent means no shared author and no shared dataset. The grade drops by one when the
  evidence measured another population or another outcome than the claim names, and by one when a
  source of equal grade contradicts it; it never goes below 0. The grade of a theorem is the lowest
  grade among its fact premises. The record of each source keeps its type, its team, its dataset,
  whether it replicates another source, and how it was read (in full, abstract only, not read). The
  status in the record (rule 2.3) does not change with the grade. A grade measures the evidence
  read, not the truth of the claim, and it is not a probability.
- **Why.** A premise backed by hearsay and a premise backed by several independent studies that
  converge both had the status "source given", and a single much-cited study that nobody had
  replicated read as settled. The scale follows the GRADE approach to the certainty of evidence,
  the Oxford CEBM levels of evidence (2011), the IPCC guidance on evidence and agreement (AR5) and
  the Admiralty grading of sources and information.
- **Example.** `cost_grew`: no source given in the record (unit 6), grade 0 from the record; an
  analyst-added survey of the small firms of one country, read at the primary source, is one study
  (2) of another population than the claim names (all firms), so the premise has grade 1. "A
  friend told me" is grade 1; ten papers of one team on one dataset are grade 2.
- **Check.** Written: every `[fact]` premise of a cited theorem has a grade; every source counted
  has its type, team, dataset, replication and reading recorded; the grade of each theorem is the
  lowest of its fact premises. Planned (mechanical): grades computed from the source record and
  compared with the page.

### 2.9 Declare the search level (G)

- **Rule.** The status line of the page declares how far the sources were searched, on one of four
  levels:
  - 0 text only: no source was looked for;
  - 1 cited sources checked: every source a unit gives was opened at its primary location;
  - 2 bounded search: a search with a declared cap (time, databases, number of results), recorded
    per fact premise as searched or not searched;
  - 3 full research: every fact premise searched to a declared stopping point, its sources read in
    full, and their independence, convergence, replication and contrary evidence assessed (rule
    2.8).

  A level counts only when it holds for every fact premise of the cited theorems; otherwise the
  page gives the lower level that holds, and the count of the premises that reach the higher one.
  A missing source is described by what was done, in one of these words: "no source given" (the
  record, rule 2.3), "not searched" (level 0 or 1, or a premise left out of the search), "searched
  within the cap, none found" (level 2), "searched in full, none found" (level 3); never "no source
  exists". The search level is not the depth of the README, which is measured per row: the two are
  separate measures.
- **Why.** Analyses ranged from a reading of the text alone to a full search of the sources, and
  nothing on the page said which; "no source given" was read as "no source exists".
- **Example.** "Search level: 1 (level 2 for 7 of 16 fact premises; cap: two databases, the first 50
  results of each)." "`cost_grew`: no source given; searched within the cap, none found."
- **Check.** Written: the status line states the level, with the count where it applies; at level 2
  or 3 every fact premise is recorded as searched or not; no sentence says that a source does not
  exist.

### 2.10 Read the originals; look in the open archives before calling a source unobtained (G)

- **Rule.** When the analysed text, or a verdict the page compares with, comes from an earlier
  text (a manuscript, a first version, the paper that stated an objection), the page reads that
  text itself, not only the papers that report it. Before calling a source unobtained, the analyst
  looks for an open copy at least in: the publisher's open-access copy; institutional repositories
  (found through the DOI in an open-access index); preprint servers; the author's own page;
  archive.org, both its texts and its web snapshots of a page that now refuses automated access.
  A source still missing is named on the source line with what was tried, and every statement that
  rests only on a report of it says so ("reported by ..."). A copy that needs a login or a loan is
  not opened by the analyst: the page names it as obtainable that way.
- **Why.** A page on a classic argument cited the original manuscript, the objection and the first
  variant only through two later papers. The originals were in open archives; read, they moved the
  date of a finding by twenty years, corrected an attribution and showed that the author had
  written the disputed condition in an earlier note.
- **Example.** "Source: the 1970 manuscript (collected works, volume III) and the variant (as
  transcribed in the 2004 book), analysed in full. Not obtained, reported through others: the
  1987 paper (a library loan only)."
- **Check.** Written: every source the page attributes a claim to was opened, or is named as not
  obtained with what was tried; no claim rests on a summary of a source that an open archive holds.

### 2.11 Look up every quotation in its source, and read on to the end of the sentence (G)

- **Rule.** Every quotation, in the page and in the comments of the snippets, is looked up word by
  word in the source it cites. The analyst reads on to the end of the sentence of the source. When
  the source goes on with "but", "if", "only", "unless" or a like word, the page quotes that part
  too, or says beside the quotation what was left out. The same holds for what stands before the
  quotation in its sentence: a denial or a condition ("it is false that", "not", "if", "unless") is
  quoted or stated. The source is named beside the quotation. Quotation marks are for the words of a
  source, for a word that is mentioned, for a gloss or a term of the page, and for a title; a paraphrase
  of a source carries none.
- **Why.** Independent reviews of new pages found quotations that stopped before a condition and
  words that were not the source's. Lean cannot see either: the proof stays green.
- **Example.** Hayek writes that the adjustments of the price system "are probably never 'perfect' in the
  sense in which the economist conceives of them in his equilibrium analysis". Stopped at "perfect", it
  seems to say that they fail by any standard.
- **Check.** Mechanical on the topics marked `quotes` in `topics.tsv`: `verify.sh` fails on a quotation
  with no line in `tools/quotes.tsv`; `tools/quotes.py --fetch` downloads the sources, finds the
  words and prints what stands before and after them in the sentence. The ledger holds hashes, never
  the text of a source. `tools/source-copies.tsv` records which copy of each source was read, so that a later
  run can often tell a source that changed from a reading that did ([ADR 0010](adr/0010-source-copies.md)). A cut, a denial or condition before the quotation, and a source that is not one
  named beside it each need a reason in the ledger. Two labels take a text out of the look-up:
  "translation", only on an Italian page, with the English text it translates; and "not a quotation",
  with a reason that no other text of the page has. `--fetch` looks the words of both up too, and
  prints those that a source of the page has, for a person to read.
- **Limits of the check.** It compares words, not punctuation, capitals or accents, and does not see
  whether a quotation is fair, a translation right or a reason true. "Named beside" is loose: the ids and the
  authors named in the paragraph or, when it has none, in the last one that has. The words that count as a
  denial or a condition are a list in the tool. Text in single quotation marks, in a block with no marks,
  inside backticks or in a code block is not read. A reason given for a source covers every occurrence of
  the same words on a page. Signs are not compared: "-5" and "5" read alike. A line "not found", "not fetched" or "unreadable" is
  not a check passed, and neither is a label.

### 2.12 Name the source of a premise in its comment, in a form a program can read (G)

- **Rule.** The comment of every premise opens with its tag and gives, in brackets, the source id with the
  passage beside it: "(Enquiry 4.16, F0190)". It says whose claim it is ("Hume's premise"), and says so when the text
  read only reports it ("as Lange reports it"). RECONSTRUCTED opens the comment when the whole premise is ours, and
  stands beside the clause when only a clause is. A source that does not state the premise can be named, with
  those words. After a change, `python3 tools/sources.py --write` makes the record again, and the analyst reads
  the difference.
- **Why.** With the source in free prose nobody can ask which premises rest on a document, or which rest on none.
- **Example.** `onlyMarket [Mises's premise, as Lange reports it]: ... (Lange 1938, pages 61-62, F0197)` is
  recorded as attributed by one source to another, not as stated by Mises.
- **Check.** Mechanical on the topics marked `sources` in `topics.tsv`: `verify.sh` fails on an unknown source id, on a
  premise without a record, and on a comment that differs from its record. Limits: it repeats the
  comment, and cannot see whether the comment reads the source well ([ADR 0005](adr/0005-sources-as-data.md)).

## 3. Formalize

### 3.1 One code scheme per analysis (G)

- **Rule.** One analysis uses one code scheme: one prefix, numbered in page order, followed by a
  descriptive name (house form `N2_delay_too_long`). No prefix uses a letter that already means
  something in the documents a reader of the page will see (the id letters of the README, the
  old codes of `ids.tsv`, the scope letters of this guide). Published Lean names never change: an
  old collision gets a line in the legend of rule 4.1, not a rename.
- **Why.** One code had two meanings in the same set of pages, and a reader could not tell which
  one a sentence meant.
- **Example.** An analysis uses `Q1_...` to `Q9_...` for its theorems and "Position 1..3" for its
  positions; it does not use `P`, which the README reserves for premises.
- **Check.** Partly mechanical: `python3 tools/ids.py check` rejects a duplicate old code in
  `ids.tsv`. Planned (mechanical): a code table per analysis checked for uniqueness against
  `ids.tsv`. Written until then.

### 3.2 Only the five verdict words (G)

- **Rule.** A verdict is one of the five words of the README: VALID, INVALID, INCONSISTENT,
  CONSISTENT, CONDITIONAL. A countermodel is what Lean produces for INVALID, not a verdict.
- **Why.** A sixth word ("countermodel", "weak", "partly valid") has no definition a reader can
  look up, and it hides which of the five holds.
- **Example.** "INVALID (countermodel `Q4_without_cost_countermodel`)", not "COUNTERMODEL".
- **Check.** Mechanical for published rows: `tools/claims.py rows` (run by `verify.sh`) requires a
  verdict keyword in every verdict cell, the same keywords in both languages.

### 3.3 Ask whether the premises can stand together, and what each one does (G)

- **Rule.** For every theorem cited as VALID or INCONSISTENT the analyst reads the answers of
  `tools/Ablation.lean`: whether all the premises have a model together, and, for each premise,
  whether the conclusion can fail without it. A page calls a premise needed only when a checked model
  shows it (NEEDED, or a model written by hand in the snippet, which Lean checks too), and unused only when
  the conclusion is proved without it (IDLE). UNKNOWN and
  OUT OF REACH are written as such, or not mentioned: they are not a weaker form of NEEDED. A VALID
  whose premises contradict each other says so beside the verdict, unless that is its subject.
- **Why.** Anything follows from premises that contradict each other, so such a VALID is empty. And a
  control that fails when a premise is removed shows only that this proof uses it; another proof may not.
- **Example.** In Spinoza's P11 (`spinoza_p11`) axiom 7 is IDLE: the conclusion is proved without it.
  In P7 the principle of sufficient reason is NEEDED: a model has the other premises and no P7.
- **Check.** Mechanical: the CI runs the tool and fails when `tools/ablation-report.tsv` or
  [`PREMISES.md`](PREMISES.md) differs from what the library gives. Each answer NEEDED, IDLE or TOGETHER
  has a proof accepted by Lean's kernel. The theorems of each row are listed in `tools/ablation.tsv`,
  by hand; `tools/test_ablation.py` checks that no row is missing. Limits: small models only, and no
  quantifier over all the numbers ([ADR 0004](adr/0004-premise-ablation.md)).

### 3.4 Say whose step it is when a conclusion does not follow (G)

- **Rule.** For every theorem cited as INVALID the analyst opens the passage again and asks three
  questions in this order; the first yes is the value recorded in `tools/steps.tsv`.
  (1) In the passages read, does the text draw this conclusion from these premises, and state no other
  premise for it? `text`; in doubt, not this value. (2) Does the text itself say that these premises do
  not give the conclusion? `pointed`; where it says so in other words, the note begins with "Our
  reading". (3) Otherwise `ours`: no text read states the step in this form. The line also gives the
  passage, the step in plain words and, where the row has one, the theorem in which the conclusion
  follows once a premise is added. The sentences speak of the step, and never judge its author.
- **Why.** INVALID beside the name of an author was read as a finding about the author, also where the
  author had pointed the gap out.
- **Example.** The row of Hume's paragraph on "is" and "ought" (A0149) opens with INVALID. The value is
  `pointed`: Hume says that a reason should be given for the step. The conclusion follows in
  `IO1_with_bridge`, once the premise `bridge` is added.
- **Check.** Mechanical for the form: `tools/steps.py` (run by `verify.sh`) stops on a row that opens with
  INVALID and has no line, and on a page [`STEPS.md`](STEPS.md) that differs from the table. The answers
  to the three questions are read by a person: no program checks them
  ([ADR 0009](adr/0009-whose-step.md)).

## 4. Present

### 4.1 Open with "How to read this page" (G)

- **Rule.** The page opens with a section "How to read this page" that explains every code
  family, every tag, every verdict word, what a bare number means (rule 1.2), every name set in
  code font, every colour and pseudonym letter the page uses (rules 1.3, 4.8), every mark and the
  number that goes with `*` or `=` (rule 4.9), the claim classes and their required grades (rule
  2.7), the scale of the evidence grade (rule 2.8) and the search level (rule 2.9).
- **Why.** A reader who meets `Q3_cost_grew`, `[fact]` and VALID in the first paragraph with no
  key reads them by guess.
- **Example.** "`Q1`...`Q9`: the theorems of this page, in page order. Position N: a line of
  reasoning, not a person. A bare number (12) is a unit of the record. `*1/2`: a fact premise has
  evidence of grade 1 where its kind of claim needs 2 (scale 0-4). Found / needed; not a
  probability."
- **Check.** Written. Planned (mechanical): the legend generated from the code table of rule 3.1.

### 4.2 VALID is not TRUE (G)

- **Rule.** The legend has one line saying that VALID means "follows from the premises", not
  "true". Every verdict line, for every theorem alike, says what its premises rest on, in the
  terms of rule 2.3.
- **Why.** VALID beside a fact with no source given reads as true; and qualifying the verdict of
  one theorem only singles out one position.
- **Example.** "VALID, but it rests on a fact with no source given (`cost_grew`)." "VALID; its
  premises are a definition and a moral premise, no fact."
- **Check.** Partly mechanical: `verify.sh` requires a qualifier after each verdict keyword of a
  published row (it does not read what the qualifier says). Planned (mechanical): verdict lines
  generated from the premise record of rule 2.3 and compared with the page.

### 4.3 Five fields per theorem, in words (G)

- **Rule.** Each theorem gets, in plain words: (1) the verdict and what it rests on (rule 4.2);
  (2) the question it answers; (3) the argument, premise by premise, with unit numbers; (4) what
  it shows; (5) what stays open.
- **Why.** The verdict line alone does not say what is at stake, or what the verdict leaves
  undecided.
- **Example.** "Question: does the cost argument need a figure? Argument: units 6 and 9 give the
  premises `cost_grew` and `cost_matters`... Shows: the conclusion follows only with `cost_grew`.
  Open: whether `cost_grew` is true; no unit gives a source."
- **Check.** Written: the five fields are present for every theorem.

### 4.4 Write for every reader (G)

- **Rule.** The page addresses no one in particular, not even whoever asked for the analysis.
  Internal open points (to-dos, doubts of the analyst, questions for the commissioner) go in a
  separate internal file that is not published.
- **Why.** A page written to one reader reads as advice to one side, and internal notes in a
  public page mix the analysis with its making.
- **Example.** "You may want to check unit 12" becomes, in the internal file, "open point: unit
  12 not yet compared with the original".
- **Check.** Written: a reviewer reads the page for addresses to a reader. `tools/test_voice.py`
  rejects a short list of advice phrases in every page.

### 4.5 A summary for the participants (D)

- **Rule.** A summary written for the group states the findings with unit numbers or short
  quotations, and for every position a paragraph "what each side gives up": the premises the
  position has to drop if a finding against it is accepted.
- **Why.** A summary that lists only findings reads as a score; saying what each side gives up
  shows where the sides part.
- **Example.** "Position 1 gives up `cost_grew` or the conclusion of unit 6; Position 2 gives up
  the reading of unit 3 as a general rule."
- **Check.** Written: one entry per position.

### 4.6 Count a claim about a group before writing it (G)

- **Rule.** A summary claim about a group of units or of positions ("everyone who addressed X
  holds Y", "no unit gives a source", "most participants agree") is checked by count against the
  record before it is written, and the page gives the count with the unit numbers.
- **Why.** A headline of a summary said that everyone who addressed a point held one view; the
  count against the record found a unit that did not.
- **Example.** "Five of the six units that address the cost (4, 6, 9, 11, 15) call it too high;
  unit 20 does not."
- **Check.** Written: each such claim on the page carries its count and its unit numbers.

### 4.7 Map each disagreement (G)

- **Rule.** For each pair of positions that disagree (D: and, in a participants view, each pair of
  participants, on confirmed units only, rule 1.5), the page lists the cruxes: the claims one side
  asserts and the other denies or lacks. Each crux is classified as fact, definition, moral or
  taste, and the page says how it could be settled: a fact, by naming the data or the study that
  would decide it; a definition, by naming the terms the two sides would have to agree on; a moral
  crux is argued, and the page says that it may stay open; a taste crux is a preference, with
  nothing to settle. A taste crux is kept out of the verdicts: no theorem is written to decide it,
  the page does not report it as a point won or lost, and a verdict line whose premises include
  one names it as a preference (rule 4.2). The page also lists what the two sides already agree
  on; a fact premise that both sides accept while its grade is below the one its class needs is
  listed apart, as common ground not verified, with the units where each side accepts it, and the
  verdicts of the pair show it with the mark `=` (rule 4.9).
- **Why.** Positions and findings do not say on which points two sides part, nor whether a point
  can be settled at all; a preference treated as a fact gets a verdict it cannot have, and a
  disagreement shown without its common ground looks wider than it is.
- **Example.** "Position 1 and Position 2. Cruxes: `cost_grew` (fact: settled by the provider's
  yearly figures); whether a template counts as own work (definition: settled by agreeing on the
  term); `fair_to_charge` (moral: argued, may stay open); `old_layout_nicer` (taste: a preference,
  nothing to settle, in no verdict). Agreed: the service changed (unit 3), and the change was
  announced (units 2, 5). Agreed, not verified: `demand_fell` (class P: needs grade 2, has 1;
  units 4 and 13)."
- **Check.** Written: every pair of positions that disagree has an entry; every crux has a kind,
  its units and how it could be settled; every entry lists what is agreed, or says "nothing found
  in the record", and lists the common ground not verified, or says "none".

### 4.8 Colour is never the only carrier; a verdict has the colour of what Lean produced (G)

- **Rule.** A meaning shown by colour is also shown by a letter, a word or a mark: the colour of a
  participant comes with the participant's letter in every cited unit (`C-24`), the status of a
  premise is written in words (a border style may back it), and the support of a verdict is its
  mark (rule 4.9). The page reads the same in greyscale and in print, and its text meets the WCAG
  AA contrast ratio against its ground, recorded with the colours. Each verdict word has the colour
  of the kind of result Lean produced for it (README, "Verdict types"): the colour names that
  result, not the truth of the conclusion (rule 4.2).

  | verdict | what Lean produced | text and border | tint | contrast on tint / on white |
  |---|---|---|---|---|
  | VALID | a proof | `#1d5a2c` | `#e6f1e8` | 7.1 / 8.2 |
  | INVALID | a countermodel | `#8a3a12` | `#f6e9df` | 6.5 / 7.8 |
  | INCONSISTENT, CONDITIONAL | a proof of False | `#8a1c1c` | `#f6e2e2` | 7.5 / 9.3 |
  | CONSISTENT | a model | `#1a4a7a` | `#e1ebf5` | 7.6 / 9.1 |
  | no verdict yet | nothing | `#4a4a4a` | `#ececea` | 7.5 / 8.9 |

  A verdict is shown as a chip: the word in capitals, always written, with a full border and
  corners of 3px, and no tick or cross; its ground and border style follow its marks (rule 4.9). A
  speaker is shown as a pill (`C-24`): dark text with a 4px left border in the participant's colour,
  so that a speaker never looks like a verdict.
- **Why.** A reader who does not tell colours apart, or who reads a printed copy, loses a meaning
  carried by colour alone. Verdicts all shown on one neutral ground lost, at a glance, the kind of
  result Lean produced, which an earlier presentation convention had shown by colour; the colour
  names that product (a proof, a countermodel, a proof of False, a model), and the legend line of
  rule 4.2 still says that VALID is not TRUE. Under red-green colour deficiency the hues of VALID
  and INVALID merge (measured), so the word, the mark and the border carry the meaning and the hue
  only backs it.
- **Example.** VALID with no mark: the word in dark green on a light green tint, solid border.
  INVALID: dark brown on a light brown tint. In greyscale the two differ by their word, which is
  enough. Unit 24 shown as `C-24`: the letter C with a left border in the colour of C; in print the
  border stays and the tint is dropped.
- **Check.** Written: every verdict has the colours of its row of the table, with its word written;
  every colour has a letter, a word or a mark beside it; the page is read in greyscale; the
  contrast ratios are recorded.

### 4.9 Mark what each verdict rests on (G)

- **Rule.** A verdict carries marks computed from the premise record (rules 2.2, 2.7, 2.8), never
  typed by hand. A mark follows the verdict word and is not a verdict word (rule 3.2).
  - No mark: every fact premise has at least the grade its class needs, and no premise is
    RECONSTRUCTED.
  - `*` (VALID only): a fact premise has a grade below the one its class needs. The mark carries
    the number `g/r` of the premise with the largest shortfall (on a tie, the one with the lower
    g): g the grade found, r the grade required, as in VALID`*1/2`, set as a superscript where the
    medium allows. A VALID with no fact premise carries no number, and its verdict line says "no
    fact premise".
  - `+` (every verdict): a premise of any kind is RECONSTRUCTED.
  - `=` (VALID only, in the views of a pair: the disagreement map and the verdicts of the pair,
    rule 4.7): a fact premise below its required grade is common ground of the pair. In that view
    it raises `=`, with the same number, instead of `*`; for classes G and X both marks show
    (`=*`), since the agreement of two sides does not make a grave charge or an extraordinary claim
    hold. The verdict of the page, outside any pair, keeps `*`.

  `*` and `=` apply to VALID only, because only VALID passes the truth of its premises on to its
  conclusion; the other four words say the same whether the premises are true or not. The marks
  are written in the order `=`, `*`, number, `+` (VALID`=*0/2+`). The chip of rule 4.8 shows them
  by its border; every chip keeps the tint of its verdict, so the colour always shows: no mark,
  solid border; `*`, with or without other marks, dashed border; `=` without `*`, double border;
  `+` alone, dotted border. Each mark has one footnote under the verdict:
  - `*`: "Follows from the premises, but a fact premise has less evidence than its kind of claim
    needs: <name> (class <c>: needs grade r, has g). The conclusion is as good as that premise.",
    followed by the search clause of rule 2.9 for that premise ("not searched", "searched within
    the cap, none found", "searched in full, none found");
  - `+`: "Rests on a premise that no unit states, added by the analyst: <names>. If the holder
    rejects it, the verdict does not concern their position.";
  - `=`: "Rests on a premise both sides accept, not verified: <name> (class <c>: needs grade r, has
    g), accepted in units <list of each side>. The verdict holds within this exchange, not outside
    it."
- **Why.** A VALID that rested on a fact with hearsay only looked the same as a VALID that rested
  on facts with independent studies that converge, and a premise added by the analyst was visible
  only in the premise table. Two sides who both accepted an unverified fact had a verdict between
  them judged by a standard neither of them applied, while their agreement does not verify the
  fact for anyone else.
- **Example.** "VALID`*1/2+`. Follows from the premises, but a fact premise has less evidence than
  its kind of claim needs: `demand_fell` (class P: needs grade 2, has 1). The conclusion is as good
  as that premise. Searched within the cap, none found. Rests on a premise that no unit states,
  added by the analyst: `price_matters`. If the holder rejects it, the verdict does not concern
  their position." In the disagreement map of Position 1 and Position 2, where both sides accept
  `demand_fell` (units 4 and 13), the same theorem is VALID`=1/2+`.
- **Check.** Written: every verdict carries the marks its premise record gives, each with its
  footnote, and `*` and `=` with their number; the legend explains them (rule 4.1). A mark leaves
  the verdict keyword that `tools/claims.py rows` reads unchanged. Planned (mechanical): marks
  computed from the premise record and compared with the page.

### 4.10 A document opens with a cover, then the reading aids, then the analysis (G)

Rule. A document that presents an analysis (page or PDF) is laid out the same way every time:
- page 1 is the cover: a title that names the subject in plain words, and a synopsis that says what
  was analysed (the text or discussion, its size), what the method does and does not say (rule 4.2),
  the main results in a few lines, and who prepared it and with which tools (rule 1.4);
- page 2 opens with the status line (rule 5.3) and the legend (rule 4.1), then the analysis;
- each main section starts a new page; a theorem block (rule 4.3), a table row, the legend and the
  status line never split across pages; a heading never ends a page; code longer than a page starts
  its own page and may run on;
- every verdict chip keeps its colour (rule 4.8) in print as on screen;
- material for one audience only (a message to the participants, its translation, internal notes)
  goes to an appendix or a separate file, never before the cover.

Why. A reader opening the PDF must know what it is about from page 1; a page that opens with a status
line and a legend reads as a fragment, and a theorem cut in two loses its argument.

Example. Cover: "The authors' discussion on X, formalized", a synopsis of six lines and five result
bullets; page 2: status line and legend; section 1 on page 3.

Check. Mechanical: the first section of the document is the cover and holds a title and a synopsis;
the print style breaks before each main section after the first and forbids breaks inside theorem
blocks, table rows, legend and status line. Written: the synopsis states the results faithfully.

### 4.11 Say whether the text was analysed in full, not how it was obtained (G)

Rule. The document states the completeness of what was analysed in one line: "analysed in full" when
every unit is there and whole; otherwise which units are missing or incomplete, why, and which findings
that affects (rule 1.1). It does not describe how the text was collected or repaired, how the analysis
was produced (tools, files, scripts, review rounds, revision history), or the names of internal tests;
a reader needs the result and its limits, not the workshop.
Messages or paragraphs outside the subject analysed (an earlier note on another topic, the analyst's
own remarks after the discussion) are not part of the text: the document does not mention them, and the
source line stays "the whole discussion, analysed in full". The line may give the date and time span
of the discussion, so a reader can find its messages in the original.

Why. A sentence such as "revised on the full text of messages 11, 19 and 23" makes a reader wonder what
was wrong with those messages, which is an implementation detail and says nothing about the analysis.

Example. "Source: the whole discussion, 48 messages, analysed in full." Or: "Source: 46 of 48 messages;
messages 8 and 41 could not be recovered, so findings 2 and 4 hold for this record only."

Check. Written: the source line says "in full" or names what is missing and its effect; a reviewer
looks for tool names, file names, test labels and revision notes in the published text.

### 4.12 A map of the debate is a view; what we declare in it looks declared (G)

- **Rule.** A topic with several theorems on one question can have a map (`<topic>/map.tsv`, from which `tools/map.py` makes
  `MAP.md`). The analyst writes one short sentence per premise and per conclusion, in both languages, in words that each
  side would accept as its own. Two rows share a box only when the analyst has read both comments and holds that they state the
  same premise. Lean then compares the form of the two statements (`tools/SameForm.lean`): a pair of different form gets two boxes,
  or the map says openly that the forms differ. The same form is no reason to join two premises: the meaning is still declared by
  the analyst. A clash is drawn only from an INCONSISTENT theorem. The box names who holds the premise, which is not always who
  wrote the text: a premise that two sides hold carries both tags in its comment, and a view that a text reports is given to its
  holder, with the text it is read in. A clash inside one author, or with a reading of ours, is not shown as a disagreement
  between two sides, and a map in which nobody is said to hold a premise draws no sides. When a premise of a clash has no holder, the
  page says that the map does not name two sides, never that nobody disagrees. A condition of an example names whose example it
  is, when its comment says so (`(McMahan's example`): it is neither a claim of that author nor an assumption of ours. A conclusion
  names every holder and, by rule, what else it rests on; its sentence does not repeat what the box says already. A premise is
  "set aside", never "denied" or "off", and a state nobody asked about stays NOT STUDIED. A map with no checked clash says that
  nothing in it is a clash, which does not show that the texts agree. A map too long to read on one page is divided by question
  (`map-parts.tsv` beside `map.tsv`): each part has a title that is a question, in words that no side would refuse and that suggest
  no answer, and every theorem has its card in one part.
- **Why.** A drawing is read faster than a page and trusted more. A line that no theorem supports, a colour for a side, or a
  shared box shown without saying who declared it, would be taken for something Lean proved.
- **Example.** The premise `horizon` of `N2_delay_too_long` and `hA` of `N5_horizon_inconsistent` have two names and one box; `horizon`
  of `N2_delay_acceptable` has the same name as the first, says the opposite, and has its own box: Lean finds `H < 8` against `8 <= H`.
- **Check.** Mechanical for the form: `verify.sh` fails on a premise without a row, a box with two sides, a clash that is no INCONSISTENT
  theorem, an answer without a proof or a model, a pair of different form that the map does not admit (when the topic's repository has
  `tools/same-form.tsv`), and a page that differs from its data. Read by a person: whether the sentences
  are neutral, whether the title of a part presupposes an answer, and whether two premises in one box are the same ([ADR 0007](adr/0007-debate-map.md)).

## 5. Review

### 5.1 Ask the holders before a final version (G, T variant)

- **Rule.** Before a final version, the holder of each position is asked, premise by premise, "is
  this your premise?". A premise the holder denies is corrected or marked RECONSTRUCTED, and every
  test and theorem that uses it is run again. T: when the author of the text cannot be reached,
  the page keeps "human review: none yet".
- **Why.** The analyst's reading of a premise is the step nothing automatic checks (README,
  Limits); the holder is the one who can deny it.
- **Example.** The holder of Position 2 says that unit 8 is a question, not a claim: the premise
  drawn from it is removed and the theorem that used it is rebuilt.
- **Check.** Mechanical once used: a human review needs an evidence row in `tools/reviews.tsv`
  (README, "Depth and review"); `tools/depth.py` reads it. No row has one yet.

### 5.2 Consent before publishing a discussion (D)

- **Rule.** A private exchange is published only with the consent of its participants, and its
  positions are then given in paraphrase.
- **Why.** The participants wrote for one another, not for the public.
- **Example.** A discussion in a closed group stays in the private record; the published page
  gives "Position 1 holds that the licence forbids the practice", not the messages.
- **Check.** Written: the page or the internal file records the consent.

### 5.3 State the guide version and fill the checklist (G)

- **Rule.** The page states "Method guide vN" beside its Lean version line and its search level
  (rule 2.9) on its status line, and carries the checklist of the template, filled.
- **Why.** A reader and a later reviewer must know which rules the page was written against, and
  how far its sources were searched.
- **Example.** "Lean 4.36.0, core only. Method guide v3." "Search level: 1 (level 2 for 7 of 16
  fact premises)."
- **Check.** Written: the version line, the search level and the checklist are present.

### 5.4 Keep the comparison with other projects up to date (G)

- **Rule.** This rule concerns the repository, not a single page. A change that adds or extends a function updates its row
  in [`RELATED-WORK.md`](RELATED-WORK.md) and in the Italian twin, in the same commit: yes, in part or no, since when, a link, and
  what ours does not do. Before a release the projects that changed since the last reading are read
  again, the sentences that stopped being true are corrected, and the date of reading is moved.
- **Why.** A comparison ages on both sides. A reader who finds one stale line has no reason to trust the others.
- **Example.** The map of a debate gets a link to its ADR in the row "Argument map", with the date and the
  limit "four topics have a map so far".
- **Check.** Mechanical for the form: `tools/test_related.py` fails when an ADR has no link in the table, when the links,
  the projects in bold, the status or the date of a row and its twin differ, when a status is not one of the three words, or when a date is in the future. By hand, with the
  network: `tools/related.py --since-page` lists the projects to read again. That a sentence about another
  project is true is checked only by reading.

## How the guide changes

- The guide has one integer version. One refinement is one commit that edits the rule (or adds
  one), raises the version, and appends one row to the refinement log, in this file and in
  `METHOD.it.md` together.
- Rule numbers are `stage.number`, never reused and never renumbered; a new rule takes the next
  free number of its stage; a rule that is withdrawn keeps its number with the words "withdrawn
  in vN". No letter codes.
- An ADR in `docs/adr/` is written only when a refinement changes a contract of the repository:
  the verdict vocabulary, the depth criteria, or what a checker accepts.
- A refinement does not rewrite the pages written before it. A page is corrected when a breach
  misleads its reader; the log says, per refinement, whether it applies to pages already written.
- The guide does not quote the phrases that `tools/test_voice.py` rejects: it would fail that test.

## Refinement log

| version | date | trigger | rules | rationale | applies to pages already written |
|---|---|---|---|---|---|
| 1 | 2026-12-09 | the first reading of a discussion came from an export that cut some messages short; the full messages changed what they said | 1.1 | findings are written on the whole record, or say that they hold in this record | no |
| 1 | 2026-12-09 | the record of a discussion carried the names of its participants | 1.3 | positions are judged, not people; pseudonyms stay private | no |
| 1 | 2026-12-09 | a fallacy finding against one position was withdrawn once the order of the messages and the scope of each were read | 2.5 | every record test on every position, results with unit numbers, no fallacy label on a person | no |
| 1 | 2026-12-10 | a reader took a position code for a person, and one letter code had two meanings | 2.1, 3.1, 4.1 | positions spelled "Position N"; one code scheme per analysis; a legend opens the page | no: an old collision gets a legend line, not a rename |
| 1 | 2026-12-10 | a draft page addressed the person who asked for it and carried internal open points | 4.4 | the page is written for every reader; internal points go to an internal file | no |
| 1 | 2026-12-10 | VALID beside a fact with no source given read as true, and only one position's verdict was qualified | 2.3, 4.2 | every verdict line says what its premises rest on, for all theorems alike | only where a bare verdict misleads |
| 1 | 2026-12-10 | the verdict line alone did not say what a theorem was about | 4.3 | five fields per theorem, in words | no |
| 1 | 2026-12-10 | a summary headline said everyone who addressed a point held one view; a count against the record found an exception | 4.6 | claims about a group are counted before they are written | no |
| 1 | 2026-12-10 | first version of the guide: the rules above gathered by stage, with the numbering of units, the analyst's declaration, the tags, the two readings, the verdict words, the summary, the review by the holders, consent and the checklist | 1.2, 1.4, 2.2, 2.4, 3.2, 4.5, 5.1, 5.2, 5.3 | one procedure instead of rules scattered in the README and in single pages | no |
| 2 | 2026-12-10 | the positions of a discussion were mapped, but the pages did not say on which points two sides part, how each point could be settled, or whether a point was a matter of taste | 4.7, 2.2 | every disagreement mapped by crux, each crux classified as fact, definition, moral or taste with how it could be settled, and the common ground listed; a new tag `[taste]`, kept out of the verdicts | no |
| 2 | 2026-12-10 | the sender of several units of a record had been carried over from a neighbouring view and could not be confirmed | 1.5 | a sender is confirmed from the record in one view, or the unit is marked unresolved; a per-unit record keeps the evidence | no |
| 2 | 2026-12-10 | the participants of a discussion could not tell who said what, nor whether the line of each participant was consistent | 1.3, 2.1 | a participants view with pseudonyms and one colour per participant; what the participants' copy shows is the commissioner's recorded decision; results per participant are test results, never grades or rankings | no |
| 2 | 2026-12-10 | colours were proposed to tell participants apart at a glance, and a green verdict would read as true | 4.8, 4.1 | colour is never the only carrier; the page reads the same in greyscale and in print; verdicts are never green or red | no |
| 2 | 2026-12-10 | published studies bearing on facts of a discussion were found by the analyst, not by the participants | 2.6, 2.3 | analyst-added evidence recorded with year, venue, population and whether read at the primary source, never credited to a participant; the status in the record stays separate | no |
| 3 | 2026-12-10 | verdicts shown on one neutral ground lost, at a glance, the kind of result Lean produced, which an earlier presentation convention had shown by colour | 4.8, 4.1 | the "never green or red" clause of 4.8 is replaced: each verdict word has the colour of the result Lean produced (proof, countermodel, proof of False, model), with the hues and contrast ratios recorded; colour names that result, not truth (4.2 unchanged); word, mark and border carry the meaning | no: a page on a neutral ground does not mislead |
| 3 | 2026-12-10 | a VALID resting on a fact with no source or hearsay only looked the same as one resting on well-sourced facts, and a premise added by the analyst showed only in the premise table | 4.9, 4.1, 4.8 | marks computed from the premise record: `*` with the number found/required (VALID only), `+` for a RECONSTRUCTED premise, a footnote per mark, ground and border per mark; a mark is not a verdict word, so no ADR | only where a bare verdict misleads |
| 3 | 2026-12-10 | two sides of a discussion both accepted an unverified fact, and the verdict between them was judged by a standard neither side applied | 4.9, 4.7 | in the views of a pair, a fact premise both sides accept below its required grade is common ground: mark `=` instead of `*` (both for classes G and X); the page verdict keeps `*` | no |
| 3 | 2026-12-10 | a premise backed by hearsay and one backed by several independent studies that converge had the same status, and one much-cited unreplicated study read as settled | 2.8, 2.3 | an evidence grade 0-4 per fact premise on the evidence read, after GRADE, Oxford CEBM, IPCC and the Admiralty code; minus one for indirectness or an equal contrary source; the theorem takes its lowest grade; the record status stays separate | no |
| 3 | 2026-12-10 | analyses ranged from the text alone to a full search of the sources with nothing saying which, and "no source given" read as "no source exists" | 2.9, 5.3 | a search level 0-3 on the status line, counted only when it holds for every fact premise; a missing source described by what was done (not searched, searched and none found), never as absent | no |
| 3 | 2026-12-10 | the same evidence was enough for an ordinary claim and too little for a grave one, and no rule said how much each kind of claim needs | 2.7 | claim classes G X H P O S T with their required grades, asked in fixed order on the wording before the evidence is read, blind to the holder, with the reason recorded; a denial of a grave charge that met grade 4 is class X; the theorems sensitive to the neighbouring class are listed | no |
| 4 | 2026-12-10 | a printed analysis opened with a status line and a legend, gave no title or synopsis, and split theorems and tables across pages | 4.10 | the reader learns from page 1 what the document is about and reads each argument whole | no; pages written from now on |
| 5 | 2026-12-10 | a page said it had been "revised on the full text" of three messages, an implementation detail that made readers wonder what was wrong with them | 4.11 | the reader gets the completeness of the record and its effect on the findings, never the workshop | no; pages written from now on |
| 6 | 2026-12-10 | a source line listed the messages left outside the discussion and who wrote them, detail that belongs to no finding | 4.11 | units outside the subject are not part of the text and are not mentioned | no; pages written from now on |
| 7 | 2026-12-10 | a reader holding the original chat could not tell where the analysed discussion starts and ends | 4.11 | the source line may give the date and time span, nothing more | no |
| 8 | 2026-12-10 | a page cited an original manuscript, an objection and a first variant only through later papers; the originals were in open archives and changed a date, an attribution and an open question | 2.10 | read the originals; search the open archives before calling a source unobtained | only where a page attributes a claim to a source it did not open |
| 9 | 2026-12-22 | independent reviews of new pages found quotations cut before a condition and words that were not the source's | 2.11 | a machine can compare words and read on to the end of a sentence; whether the quotation is fair stays with the reader | the four newest topics are covered; the quotations of the others are counted, not checked |
| 10 | 2026-12-22 | a review of the quotation check found that a label could hide a wrong quotation, that a denial before the quotation was not seen, and that a source other than the one named passed | 2.11 | what a check sets aside needs a reason as much as what it reports | the four topics of the check were gone through again; one quotation was completed with the condition that opens its sentence |
| 11 | 2026-12-22 | a control showed only that one proof uses a premise, and nothing asked whether the premises of a VALID can hold together | 3.3 | a small model, or a proof without the premise, answers both questions and Lean can check it | every page: the report covers all the rows; what it leaves UNKNOWN or OUT OF REACH stays open |
| 12 | 2026-12-23 | nobody could ask which premises rest on a document without reading every comment | 2.12 | the comments already say it in an almost regular form; a program can read them and keep the answer as data | eight topics are covered; the others are counted, not checked |
| 13 | 2026-12-23 | a reader could not see in one place where two sides part, nor what a conclusion loses without a premise | 4.12 | the theorems and the ablation report already hold the answer; a drawing must not look like a verdict or hide what was declared | pages already written need no map; one is added topic by topic |
| 14 | 2026-12-23 | the comparison page listed as missing several things that had been built, and some projects had changed since they were read | 5.4 | what goes stale in silence needs a moment at which it is looked at, and a form that a program can check | it concerns no analysis page; the comparison page was rewritten by function |
| 15 | 2026-12-23 | two premises counted as one were compared by eye only | 4.12 | Lean can compare the form of two statements, and a pair with a value in the place of a variable, or an opposite sign, looks alike to the eye; the meaning stays declared by us | a map already written needs its pages written again; they say that the form is not checked, until its repository adds `tools/same-form.tsv` |
| 16 | 2026-12-23 | a map gave a premise held by both sides to one of them, called a reported view only "attributed", and showed a clash inside one author as two sides parting | 4.12 | a reader takes the name in the box for the holder, and the heading for a disagreement; a debate in which nobody is said to hold a premise has no sides to draw | a map already written needs its pages written again; its text changes where it has one of these cases |
| 17 | 2026-12-23 | a map said that a point was not a disagreement where it had only given no holder to a premise, named one author for a conclusion that also used a premise of ours and an example of another author, and had no way to say whose example a condition belongs to | 4.12 | what the map does not attribute is a limit of the map, not a fact about the authors; a reader takes the names over a conclusion for all those it rests on | a map already written needs its pages written again; its text changes where a clash has a premise with no holder, where a conclusion rests on more than its holders, or where a comment names an example |
| 18 | 2026-12-23 | a case set for a theorem with no text named was tagged as a fact and read as a claim of ours; a map with no checked clash had a section on where the sides part; a row counted as sourced while its own record said that a fact has no source | 2.2, 4.12 | what only sets the case is claimed by nobody; an empty section suggests a disagreement that nothing on the page supports; one repository cannot say two things about one premise | a map already written needs its pages written again; a row with such a fact goes to depth 1 until the source is found or the condition is declared |
| 19 | 2026-12-23 | the map of a topic with 40 theorems was one page of over 1700 lines, which nobody reads through | 4.12 | a reader comes with one question, and a page about that question can be read alone; a title that presupposes an answer would take a side before the first premise | a map already written may stay on one page: without the file of the parts nothing changes |
| 20 | 2026-12-24 | a verdict INVALID stood beside the name of an author who had named the gap himself, and beside forms that no text states | 3.4 | INVALID is said of a form, and a reader took it as a finding about the author | yes for the nine rows that open with INVALID; the other INVALID theorems are counted on the page, and not recorded yet |
| 21 | 2026-12-25 | the quotation ledger had the date of a look-up and not the copy of the source that was read (pointed out by the author of another project) | 2.11 | when a result changes, a reader must know whether the source changed or our reading did | the sources of the four covered topics were read again and their copies recorded; no quotation changed |
