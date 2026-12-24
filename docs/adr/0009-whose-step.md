**English** | [Italiano](0009-whose-step.it.md)

# ADR 0009 - Whose step it is, when a conclusion does not follow

- Status: accepted
- Date: 2026-12-24
- Scope: `tools/steps.tsv`, `tools/steps.py`, the pages `docs/STEPS.md` and `docs/STEPS.it.md`, one step of `verify.sh`
- Refines: [ADR 0001](0001-verifier-contract.md), [ADR 0005](0005-sources-as-data.md)

## Context

INVALID is said of a set of premises and a conclusion. On a page it stands beside the name of an author, and a reader takes it as a
finding about that author. In several rows the author is the one who pointed the gap out: Hume on "is" and "ought", Nietzsche on the
origin of a value. In others no text states the step in the form that Lean checked: we wrote it. No record said which case it was.

## Decision

1. **One line per theorem cited as INVALID**, in `tools/steps.tsv`: the row, the theorem, whose step it is, the source, the passage,
   the step in plain words, a note, and the theorems of the same row in which the conclusion follows once a premise is added. Every
   sentence is written in both languages.
2. **Three values, asked in this order.** The first that applies is recorded.
   - `text`: in the passages read, the text draws this conclusion from these premises and states no other premise for it. In doubt this
     value is not used, and it always carries a note.
   - `pointed`: the text itself says that these premises do not give the conclusion. Where it says so in other words than ours, the
     note begins with "Our reading".
   - `ours`: no text read here states the step in this form. It has no source and no passage.
3. **The value is ours, the form is checked.** `tools/steps.py`, run by `verify.sh`, accepts a line only if the row and the
   theorem exist, the theorem is marked INVALID in its snippet, the source is on record, both languages are there, no sentence
   contains a word that judges, and each added premise is one that Lean's report has for that theorem. A source recorded as not read
   cannot carry the value `text` or `pointed`.
4. **A row that opens with INVALID must have its lines**, and a row with one line has a line for each of its theorems marked INVALID.
   The other INVALID theorems are counted and listed on the page, and stop nothing.
5. **The page is generated** from the table. `verify.sh` stops when the two differ.
6. **A repository without the table** is read as before.

## Consequences

- Nine rows open with INVALID: eight here, with 12 theorems (`pointed` 11, `ours` 1, `text` none), and one in tollens-debates, A0017,
  with 4 theorems, all `ours`. The other theorems marked INVALID, 32 here and 15 there, are listed as not answered yet.
- No theorem, verdict or depth changes. Reading the passages again led to corrections on the page of the classics, and to new
  wording for A0017 on the page of abortion.
- A new row that opens with INVALID cannot be published without saying whose step it is.

## Limits

- The program cannot know whether the passage takes the step or says that it does not follow. That is a reading, made by a person.
- Another passage of the same text, which the row does not read, may state the missing premise. A question, an example or an irony may
  state one too.
- `ours` says that no text read here states the step in this form. It does not say that nobody holds it.
- Nobody checks by program that the theorem is a faithful form of the passage ([README](../../README.md#limits)).
- A theorem with a countermodel whose comment has neither the word INVALID nor the word countermodel is not asked for a line, and the
  count does not include it.
- The list of words that judge catches words, not a tone. The comment of a theorem and its line are both written by hand, and can
  part.
