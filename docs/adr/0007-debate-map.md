**English** | [Italiano](0007-debate-map.it.md)

# ADR 0007 - The map of a debate: what it may say

- Status: accepted
- Date: 2026-12-23
- Scope: `tools/map.py`, `tools/SameForm.lean`, `tools/same-form.tsv`, the column `map` of `topics.tsv`, `<topic>/map.tsv`, `<topic>/map-parts.tsv`, `<topic>/MAP.md`, `<topic>/MAP-<part>.md`, `<topic>/map.argdown`, `docs/map.json`
- Refines: [ADR 0004](0004-premise-ablation.md), [ADR 0005](0005-sources-as-data.md)

## Context

A debate is spread over many theorems. A reader who does not know Lean cannot see in one place which premises the
two sides part on, nor what happens to a conclusion when a premise is given up. A drawing shows both, and can
also mislead: it looks like a ruling on the question, and a box shared by two arguments looks proved to be the same.

## Decision

1. **The map is a view.** It is made by a program from what Lean already checked, and holds no result of its own.
   The check fails when a committed file differs from the one the data give.
2. **A person writes one file**, `<topic>/map.tsv`: a short sentence per box, in English and Italian, and which premises
   count as one. Everything in it is declared. Every premise and every conclusion of the listed theorems has a row.
3. **A clash is a theorem.** It is drawn only for a theorem listed INCONSISTENT with the word CONTRADICTORY, and joined to
   all its premises. No line is drawn because two premises share a name or look opposed.
4. **An arrow is a theorem too**, and carries the word of the ablation report for that premise, or says how many premises
   are not drawn.
5. **"The same premise" is said by us; Lean checks the form alone.** For every two premises in one box, `tools/SameForm.lean` asks
   whether one statement becomes the other when its variables are renamed one to one: never a variable to a value, never two
   variables to one, and one renaming for all the pairs of the same two theorems. The answers are in `tools/same-form.tsv`,
   which `verify.sh` compares with the library. A pair of different form is refused, unless the map says `= different form` in the row
   that differs; the page then shows it. The page prints the renaming, says that the meaning is declared by us, and puts the
   comments of the two Lean files side by side. A repository without the file keeps its map, and the page says that the form is not checked. A box cannot join premises of two
   sides, two parts of one theorem, or a premise and a conclusion.
6. **A switch has two positions, assumed and set aside.** There is no position "denied". The answers are FOLLOWS, LEFT OPEN,
   CANNOT ALL HOLD, CAN HOLD TOGETHER and NOT STUDIED, and come from two lists per theorem:
   - sets of premises proved sufficient: all of them, all but one that is IDLE, and all but several that were proved idle together;
   - sets that hold in a model where the conclusion does not: all but one that is NEEDED, or all but the one that a negative control
     drops when the control names a model written by hand.

   A set that contains a sufficient one follows; a set contained in a modelled one is left open; any other is NOT STUDIED.
7. **A side has no colour.** Colour and border mark a clash, a premise that belongs to one, and a premise added by us. The words
   true, false, wrong and refuted appear only in the fixed sentence that says what a switch does not mean.
8. **Who wrote the text is not always who holds the premise.** A court ruling reports the views of others. The holder is read
   from the tag in the Lean comment (`[Court's premise]`), a row `holder` of `map.tsv` gives the name shown in each language, and
   a reconstructed premise that nobody is said to hold is shown as a reading of ours. Two tags in one comment
   (`[Lange's premise] [Mises's premise]`) say that both hold it: the box names both, and in a clash between them it is not
   drawn as disputed. A premise that the record calls attributed is shown with its holder and the text it is read in
   ("Mises 1920, as reported in Lange 1938"); a row `text` of `map.tsv` gives a text its short name.
9. **A clash is not always a disagreement between two sides.** The sides part when no single holder holds all the premises of the
   clash that have a holder. A clash inside one author, or between an author and a reading of ours, stands under a heading of its own.
   When a premise of the clash is given to no holder, the page says only that the map does not name two sides: who disagrees there is
   not known from the data, and the text may name them.
10. **A map may have no sides.** When no premise has a holder, the page says so: it lists the clashes, the switches and the cards,
    and speaks of no side. One person can hold premises of both ends of a clash.
11. **A source may be registered in the other repository**, the one that `elsewhere` in `repo.tsv` names. The page lists it with a
    link to its page there. A source that the register says was not read is shown as named and not read, never as stating the premise.
12. **A conclusion names all that it rests on.** The box gives the holders of its premises, then, by rule, the rest: a premise of ours,
    an example, the texts of others, what is assumed for the case, a fact taken with no source, a premise with no source stated. A definition with no source is
    not counted, nor a premise read in a text of one of those holders. A conclusion with no holder keeps the plain word "Conclusion".
    The sentence of the box, written by a person, does not say it a second time.
13. **A condition of an example belongs to the example.** The comment names the author (`(McMahan's example, as reported in F0168)`,
    under the tag `[fact, stipulated]`), and the box says whose example it is and where it is reported. The author does not become a
    holder: a condition set for an example is not a claim. A condition that names nobody stays "assumed for the case".
14. **A case with no text named has a tag of its own**, `[condition of the case]`. It is shown as "assumed for the case, not a claim
    of ours", and a comment with this tag that names a text is refused. A claim about the world recorded as a fact with no source is
    another thing, and has other words: "taken as a fact, no source given; not a claim of ours". The legend explains each of the two
    that the page uses.
15. **A map with no checked clash has no section on where the sides part.** Its lead says that nothing in it is a clash, and that this
    does not show that the texts agree. The card of a theorem without named premises says that it is proved from the definitions in its
    statement, and that whether they describe the case well is not decided there.
16. **The title of a source follows the language of the page** where `tools/sources.tsv` has its Italian line (column `title_it`, optional). Its
    words must be in the registry or on an Italian page of the repository. Without it the title stays as in the registry.
17. **A long map may be divided by question.** The map of a topic with 40 theorems was one page of 1753 lines. A file beside `map.tsv`,
    `map-parts.tsv`, gives each part an id, a title in the two languages and its theorems; a repository without it keeps the same bytes.
    - The title is a question. The tool refuses one without a question mark, or with a word of verdict; that it presupposes no answer
      and uses the words of no side is read by a person.
    - Every theorem has its card in exactly one part. A second part can name it in a row of its own (`also`), and then links to the card.
      The check fails on a theorem in no part, or in two without that row.
    - `MAP.md` becomes an index: what the map is, the questions with their links and counts, the legend, the total. The page of a part
      repeats the lead, the legend and the fixed sentences, because a reader may arrive there first.
    - A premise that stands in theorems of two parts has its box on both pages, and its row in the table of switches gives every
      theorem where it stands. So a clash is shown in one part and linked from the other. A point keeps the number of the whole map.
    - In a list of links a conclusion is never printed bare: far from its card it would read as a claim of the page.
    - A page says that nothing on it is a clash of itself alone, not of the debate.
    - `docs/map.json` and `map.argdown` stay whole. The first also lists the parts.

## Limits

- The division into parts is ours. Another one could put side by side two theorems that this one keeps apart; no result depends on it.

- The form is compared sign by sign: `H < 8` and `8 > H` count as different, and no definition is unfolded. A premise that is one
  variable alone (`rejected : Rejected2011`) has the form of any other such premise: there the check says nothing, and the page says so.
- Renamings are compared two theorems at a time, not chained through a third.
- Two atomic facts swapped in the same way in two theorems pass every check. Only the sentences and the comments show it.
- Two premises that are IDLE one at a time may each do the work of the other. `tools/Ablation.lean` asks Lean about every set of them
  (at most 6 premises) and writes the answers in `tools/switch-report.tsv`; a repository without that file shows such states as NOT STUDIED,
  and so does a set for which the search gave no answer. On this date one published theorem has such sets, A0146, with 4 states.
- That a model written by hand answers for a premise is read from the negative control. The tool checks that the control leaves out that
  premise alone, keeps the others word for word, and that the model is a theorem. It does not check that the model fits.
- The author of an example is read from one form of words in the comment, just after an opening bracket. In any other form it is not seen,
  and the box shows the premise as before.
- A name used by both sides inside one theorem is read as one thing. The page says this, and does not list the names.
- Each point has its own diagram, from left to right, of at most 9 boxes (24 when there is a single point): the three
  points of the first debate in one drawing were four times as wide as a page of GitHub.
- On this date 188 theorems of this repository have a named premise: of their 2780 states 1692 are answered and 1088 are NOT
  STUDIED (`python3 tools/map.py states`).

## Consequences

A topic gets a map with a `map.tsv` and its path in the column `map`; a `map-parts.tsv` beside it is optional; its column `sources` must be `yes`. The column is optional: a repository without
it works as before. After a change of a theorem, a comment or a label, `python3 tools/map.py --write` makes the files again,
and the difference is read before the commit.
