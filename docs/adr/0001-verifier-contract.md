**English** | [Italiano](0001-verifier-contract.it.md)

# ADR 0001 - The verifier contract: what `ALL VERIFIED` guarantees

- Status: accepted
- Date: 2026-12-09
- Scope: `verify.sh`, `tools/claims.py`, `tools/controls.tsv`, `tools/depth.py`, and the wording of
  the pages that describe them

## Context

`verify.sh` prints `ALL VERIFIED` when every argument of `ids.tsv` has a snippet that compiles, a
negative control that is rejected for the intended reason, and a published table row that matches
the snippet. Two rounds of external review of the material before publication found that the
guarantee was weaker than the pages said, in three places.

1. **Rows were bound to snippets loosely.** The row checker skipped what it did not recognise. A
   verdict row with an empty id cell was not an argument row, so nothing checked it. A theorem
   name misspelled in the Theorems column was neither a declaration of the snippet nor of the
   library, so it was ignored. A code in parentheses followed by more text, `(ME1, with the clinical
   premise that ...)`, did not match the pattern for a cited code, so the code was never looked up;
   one published row cited a theorem its snippet does not contain. A blank line inside a table
   cut every later row off from the header, so Markdown printed those rows as plain text, and the
   checker, which looked only at the line, did not notice.
2. **A rejected control was read as more than it shows.** A control removes a premise and must
   fail to compile for a proof reason. That shows that the published proof uses the premise. It
   does not show that the premise is necessary: another proof, or a weaker premise, might still
   give the verdict. Some controls fail for any premise removed (they apply the original theorem
   and leave its argument open), and in one case the "twin" that must compile proves a different
   property from the one the control removes.
3. **Depth levels could be met without evidence.** A level of the depth scale (a sourced premise,
   a formalized objection, a calibration against a published result) could be credited from a tag
   or a free-text note, while the page called the same comparison informal; a manually entered
   review value survived regeneration with no evidence row.

## Decision

The output `ALL VERIFIED` means exactly what the following rules check; a page may claim no more.

1. **A row is bound to its snippet by a strict checker** (`tools/claims.py rows`).
   - In every argument table (a table whose header starts with `#` or `id`) every row has a valid
     argument id; a row with an empty or malformed id cell is a failure, not a skipped line.
   - An argument row must be part of a table (a header and a separator line above it); a row that
     Markdown would print as text is a failure.
   - Every name the row cites in a proof-citing position exists in the snippet the row points to,
     as a declaration or as a premise binder, or in the snippet of another row it names by id. The
     proof-citing positions are: every token of the Theorems column; every code that opens a
     parenthesized group, with or without text after it (`(ME1)`, `(ME1, with ...)`, `(M5 and EQ4
     are ...)`); every backticked name inside parentheses in the Lean-verdict column. A cited name
     declared in the library but not in the snippet is a failure; a cited name declared nowhere
     (a typo) is a failure. Names of other formalizations and of Lean itself are listed one by one
     in the checker, never matched by pattern.
   - The header of the snippet agrees with its row. Its `Check:` line names the snippet's own
     path. Every verdict cell, in both languages, holds a verdict keyword (VALID, INVALID,
     INCONSISTENT, CONSISTENT, CONDITIONAL; the Italian pages may print VALIDO, INVALIDO,
     INCONSISTENTE, CONSISTENTE, CONDIZIONALE), and the Italian cell names the same keywords as
     the English one. Where the verdict column holds only the verdict (the abortion positions,
     whose theorems have a column of their own) the header `Verdict:` equals the cell, qualifiers
     included; where the cell also carries the theorem names and the explanation (the other
     tables) the header is a summary and names the same verdict keywords as the cell.
   - Any failure makes `ALL VERIFIED` impossible.
   - Beside the checks, `tools/claims.py coverage` reports, per topic, the hypotheses of the cited
     theorems whose names the English pages never mention. The count is a guide for review, not a
     check: a page may describe a premise in other words.
2. **A negative control claims only that the published proof uses the premise.** The pages say
   "the proof uses this premise", not "the premise is necessary". Necessity is claimed for a
   premise only where a countermodel theorem is named for it: a declaration that builds a model
   in which the other premises hold and the conclusion fails. The control manifest records, per
   control block, either the countermodel declaration (`model:<declaration>`) or that the block
   shows proof use only; a block that names a model that the snippet or the control does not
   declare fails, and a twin must state the same property as the block it accompanies.
3. **Depth criteria need explicit evidence.** A level is credited only when the files name the
   evidence: a source on the premise's own line, an objection or reply that is a theorem or a row,
   a calibration that names the published formal result and states agreement. A page that calls a
   comparison informal does not count it as a formal calibration. A review value other than
   machine-checked requires a review evidence row; without one the derived value is
   machine-checked.

## Consequences

- Rule 1 is enforced by `tools/claims.py rows` from this change on, with unit tests in
  `tools/test_claims.py` for the empty id cell, the unknown name, and the code in parentheses
  followed by text. Rows that the strict checker rejects stay rejected until the row or the
  snippet is corrected; they are not exempted.
- Rules 2 and 3 change the wording of the root README and of the topic pages, the columns of
  `tools/controls.tsv`, and the derivation in `tools/depth.py`. They are binding from the date of
  this record; each check is added with a test that fails on the material before the change.
- The cost is that the checker rejects some rows that a reader would understand, for example a
  structural comparison written as a code in parentheses. The remedy is to add the cited
  declaration to the snippet or, where the reference is a comparison and not a proof, to reword
  the row so that it says so explicitly; never to relax the checker.

## Update 2026-12-22: axiom audit of the whole library

`verify.sh` reads axiom reports only for the declarations its snippets name, so a library theorem that
no snippet names could rest on `native_decide` without a failure. `tools/AxiomAudit.lean`, a
separate step of the CI (`lake env lean tools/AxiomAudit.lean`, after `lake build`), now collects
the axioms of every declaration of every library module, private ones included, and fails when one
is not `propext`, `Classical.choice` or `Quot.sound`, or when a file under `Proofs/` is not reached
by `Proofs.lean`. What this does not add: the audit says that no proof uses another axiom, not that a
theorem states what its row or its source says, and it is not a second check of the proofs.
`ALL VERIFIED` itself comes from `verify.sh`, which does not run the audit: the two are separate
results, and the CI requires both.

## Update 2026-12-22: the library accepted by external checkers

Lean 4.37 can export a project and have the export replayed by checkers other than its own kernel
(`lake check --paranoid`). On 2026-12-22, with Lean 4.37.1, the whole library was accepted by Lean's
kernel, by its `paranoid` variant and by four external checkers: `lean4lean`, `nanoda`, `con-leche` and
`con-ron`, with no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The run covers about
63,800 declarations, most of them from the Lean core that the library imports.

Command, from the repository root after `lake build`, on a machine without `bubblewrap`:
`lake check --paranoid --inadvisably-no-sandbox`. It takes about 12 minutes and 1.6 GB of memory; with
`bubblewrap` installed, leave the last option out.

What this adds: a proof accepted because of a defect in one checker would have to pass the others too.
What it does not add: it says nothing about whether a statement is a faithful reading of its source, and
the snippets are covered through the library declarations they copy, not on their own.

## Update 2026-12-23: the external checkers run in the CI

Until this date the check was run by hand, and this page said that it was run before a release. On some
releases of 22 and 23 December 2026 it was not. It was run again on 23 December, and both repositories were accepted.

Now a job of the CI, `checkers`, runs `lake check --paranoid` at every push, here and in tollens-debates,
inside the sandbox. `tools/kernels.py` reads the report and passes only if each of the six checks is in it with a
success. This matters when Lean is updated: Lean 4.38 stops bundling `lean4lean` and `nanoda` for the time
being, and without that list the job would go on passing with two checkers fewer than this page names.

The job runs after a push, so a version is public for about a quarter of an hour before its result is known.
