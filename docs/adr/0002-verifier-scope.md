**English** | [Italiano](0002-verifier-scope.it.md)

# ADR 0002 - The scope of the verifier: honest mistakes, not crafted edits

- Status: accepted
- Date: 2026-12-09
- Scope: `verify.sh`, the checkers in `tools/`, and the Limits section of the root README
- Refines: [ADR 0001](0001-verifier-contract.md)

## Context

ADR 0001 made the row checker strict and listed what `ALL VERIFIED` guarantees. An external review
of the next release then built edits that keep every check green while changing what a page shows
or says. They fall into two groups.

1. **Slips a careful author can make.** A qualified theorem name that skips a namespace
   (`Classics.spinoza_p7` for `Classics.Spinoza.spinoza_p7`) was accepted. An Italian verdict cell
   cut down to its code (`INCONSISTENT (CN1)`) passed as qualified, because the letters of the code
   counted as words. Deleting the comment of an unsourced fact premise could raise the depth level
   when another theorem of the same file tagged a binder with the same name. The end of a legal
   range (`13-20` written `13-29` in one language) was not compared. And `verify.sh` ran only one of
   the unit-test files, so a red test in the others did not stop the run.
2. **Edits made to pass the checks.** A row moved into an indented fenced code block, an escaped
   pipe inside a cell, a reversed or sparse range of theorem codes (`N4-N2`, `X1-X103` with only the
   two ends declared), a declaration placed in front of a control so that its error supplies the
   expected failure, a control theorem whose name merely contains the word `control`, a row indented
   by hand or opened with an HTML tag, a ledger entry moved into an HTML comment. None of these is a
   mistake a careful author makes while writing a row; each needs someone who knows the checker and
   writes against it.

Closing the second group one pattern at a time would turn the checkers into a Markdown parser and
a Lean front end, and each closed pattern leaves the next one open.

## Decision

1. **`verify.sh` is a check against the honest bookkeeping mistakes of a careful author.** It checks
   that ids, citations, verdict keywords, snippet header paths, control classes, depth evidence and
   the bindings of the legal rows agree across the files and across the two languages. Its checks
   read text by pattern: each catches the slips it was written for, and the Limits section of the
   README lists the ones known to escape; it does not promise to catch every honest slip. It is not
   a guard against edits crafted to pass it.
2. **Lean checks the proofs.** A snippet that compiles proves its theorems from its premises. A
   rejected `proof-only` control shows that the proof depends on what the control changes: the
   premise it removes or, where the theorem has no premise (a computed fact, a countermodel), the
   opposite form it asserts; a rejected `model:` control shows a property of the model or
   countermodel it names, and may remove no premise at all (the `claim` column of
   `tools/controls.tsv` says which kind a control is). This part does not depend on the checkers in
   `tools/`.
3. **Nothing automatic checks that a row's prose says what its theorem states.** Whether a
   position is described fairly, whether a qualifier, a negation or a number in a sentence belongs
   to the claim it is attached to, and whether a premise is worded as meant are reviewed by people.
   The row and its snippet are both public so that this comparison can be made.
4. **The slips of group 1 are fixed now**, each with a unit test that fails on the slip and passes
   after the fix: a qualified name must be a contiguous suffix of the declared name; codes are
   removed before the Italian and English qualifiers are compared; the tag lines of a theorem are
   the comment lines above it or between its binders, so a premise whose comment is deleted counts
   as untagged and does not raise the depth while a comment names its theorem or another of its
   hypotheses is tagged; both ends of a numeric range in a legal row are compared across the
   languages (a lettered range end is not, see decision 7);
   `verify.sh` runs every `tools/test_*.py` and fails on any red test. A later review found more
   slips of the same group, fixed the same way: every theorem is checked on its own binders, also
   behind an attribute or a modifier (`protected theorem`) and when two namespaces declare the same
   short name; a tag on a comment line of its own between the binders counts, and the binders of the
   theorem before it close the window; each verdict of a cell needs words of its own after it
   (whether those words qualify it is not checked), and `or`/`o` join two codes in both languages
   (a code after a serial comma is dropped); the Theorems cells of the two languages hold the same names,
   spelled the same way; a legal range that ends after a subsection (`312(1)-317`), a lettered
   provision (`243B`; a letter-prefixed code such as `L2212-1` is compared only after its hyphen)
   and an Italian ordinal (`13a-20a settimana`) are read in full; a source id
   counts only when `ids.tsv` registers it.
5. **The patterns of group 2 are out of scope and recorded as deferred.** They are listed in the
   Limits section of the README as gap classes, with no release date.
6. **A later redesign is recorded with its trigger.** The redesign generates the table rows from
   structured data (one record per argument: id, verdict keywords, cited declarations, qualifiers,
   numbers) and checks a page by regenerating it and comparing, so that a row cannot say what its
   record does not hold. It is started when an honest row or citation slip reaches a published
   release despite the checks.

7. **The pattern checks are not extended further before the redesign.** A third review found that
   the fixes of the second had closed some slips and opened others: three inputs a careful author
   can write, accepted before, were then rejected (a qualified name in one Theorems cell, a
   qualifier placed before its keyword, an Italian range written in words). The checks read free
   text by pattern, and each added pattern has an edge of its own. Until the redesign of decision 6,
   a slip that the checks miss or wrongly reject is added to the known limits in the README; it is
   fixed in code only when it contradicts a published row or page.

## Consequences

- The README Limits section says what Lean checks, what `verify.sh` checks and what nobody checks
  automatically, and lists the deferred gap classes without promising a date.
- A review finding against the checkers is first classified: a slip an author can make is fixed with
  a test that fails on it when it contradicts a published row or page, and otherwise joins the known
  limits of the README (decision 7); an edit that needs knowledge of the checker is added to the
  deferred classes, unless it shows that an honest slip also passes.
- The premise-coverage count (`python3 tools/claims.py coverage`) stays a guide for review. It
  counts hypotheses whose names the pages do not mention; a page may state a premise in other
  words, so the count is not a measure of premises actually left out.
