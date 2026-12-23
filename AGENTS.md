# AGENTS.md

Instructions for an AI agent that works in this repository.

## Analysing a text

- Any analysis of a text (a published piece or a discussion) follows the current version of
  [`docs/METHOD.md`](docs/METHOD.md), the method guide. Read it whole before starting; its rules are
  numbered `stage.number` and are cited by number.
- Build the page from [`docs/ANALYSIS-TEMPLATE.md`](docs/ANALYSIS-TEMPLATE.md), state the guide
  version beside the Lean version line, and fill the checklist of rule 5.3.
- Lean decides form, never truth: the meaning of the verdict words and what the checks of this
  repository do and do not cover are in `README.md` ("Method", "Verdict types", "Limits").

## Two repositories

- This one is the engine (`Proofs/Core/`, `tools/`, `verify.sh`, the method guide) and eight topics. The
  contested public debates are in [tollens-debates](https://github.com/marcodelpin/tollens-debates), which uses this one as a Lake dependency; the
  old paths are in [`MOVED.md`](MOVED.md), the reasons in
  [ADR 0006](docs/adr/0006-two-repositories.md).
- No tool names a topic. A new topic is a row of `topics.tsv`; `python3 tools/topics.py check` finds a
  folder without one.
- New ids here are below 5000. An id of `ids-elsewhere.tsv` may be cited in prose, never used for a row.
- A change of the engine is also tried on tollens-debates before it is published.

## Refining the method

A refinement is one commit that, in both `docs/METHOD.md` and `docs/METHOD.it.md`:

1. edits the rule (or adds one with the next free number of its stage; numbers are never reused);
2. raises the guide version on the version line;
3. appends one row to the refinement log (version, date, trigger in generic words, rules, rationale,
   whether it applies to pages already written).

A refinement that changes a contract (the verdict vocabulary, the depth criteria, what a checker
accepts) also gets an ADR in `docs/adr/`.

## The comparison page

A change that adds or extends a function updates its row in `docs/RELATED-WORK.md` and its twin in the same
commit (rule 5.4 of the guide). `tools/test_related.py` checks the form. Before a release run
`python3 tools/related.py --since-page` (it needs the network) and read again the projects it lists.

## Text rules

- English files are ASCII only; each has an Italian twin `.it.md` in proper Italian.
- No private content in any file: no names of participants, no quotations of private exchanges.
- `python3 -m unittest tools/test_voice.py` scans every `.md` page for advice phrases addressed to
  one side; keep it green, and do not quote those phrases.
- `bash verify.sh` re-checks every row (it needs Lean, see `README.md`, "How to verify").
