**English** | [Italiano](0008-depth-of-recorded-facts.it.md)

# ADR 0008 - A fact recorded without a source keeps a row at depth 1

- Status: accepted
- Date: 2026-12-23
- Scope: `tools/depth.py`, the columns `depth` and `status_note` of `ids.tsv`, the status line of each topic page
- Refines: [ADR 0001](0001-verifier-contract.md), [ADR 0005](0005-sources-as-data.md)

## Context

Depth 2 says that every premise has a source or is a declared definition or moral premise. The program accepted a row as soon as
a bullet of the topic page named it, and did not look at the premises one by one. Since ADR 0005 each premise also has a record
in `tools/premises.tsv`. On seven rows the two disagreed: the page counted the row as sourced, and the record said of one of
its premises "fact without a source".

## Decision

1. **The record is read too.** Whichever way a row meets the second criterion, a premise recorded as "fact without a source" makes
   it fail. The note in `ids.tsv` gives the names.
2. **A declared condition of the case is not such a fact.** It sets what the theorem is about, and nobody claims it. The tag
   declares it: `[condition of the case]` when no text is named, `[fact, stipulated]` when an example of a text sets it.
3. **Two more groups are counted, and change nothing.** They are the rows with a premise reconstructed by us, and the rows with
   a premise whose source is not stated, both under another tag than definition or moral premise. `tools/depth.py derive`
   prints them with their ids.
4. **A repository or a topic without records** is read as before.

## Consequences

- In Tollens no depth changes. In tollens-debates seven rows go to depth 1: A0119, A0120, A0122 and A0123 (end of life) from 2,
  A0143, A0145 and A0146 (editorials) from 3. No theorem and no verdict changes.
- A lower depth says nothing against the argument: it says that our analysis of it stops earlier.
- Some of the end-of-life facts ("the patient requests it") read like conditions of a case. They are not tagged so today; the
  tag is a statement about the premise, made by a person who reads it again, not a way to raise a depth.

## Limits

- The program believes the tag. A fact tagged as a condition of the case passes; only a reader can see that it is misplaced. The
  one check is that `[condition of the case]` names no text.
- The rows of a topic that is not covered by the records (`sources` in `topics.tsv`) are judged by the page and the tags alone.
