**English** | [Italiano](0003-quotation-ledger.it.md)

# ADR 0003 - What the quotation check accepts

- Status: accepted
- Date: 2026-12-22
- Scope: `tools/quotes.py`, `tools/quotes.tsv`, rule 2.11 of the method guide

## Context

The first version of the check compared the words of a quotation with its source and read on to the end of
the sentence. A review showed three ways past it that a careful author can take by mistake: a wrong
quotation labelled "translation" or "not a quotation" was never looked at again; a quotation that starts
after "it is false that" or "if" passed; words found in a source other than the one named passed.

## Decision

1. "translation" is accepted only on an Italian page, and its reason must name the English text it renders,
   which must exist on the English page as a quotation. "Not a quotation" needs a reason that no other text of
   the page has; on an Italian page the reason may name the English text, which must carry the same label.
2. The denial or condition that stands before a quotation in its sentence is a column of the ledger, and
   needs a reason of its own.
3. The source of a line is one named beside the quotation, or the line says why not.
4. `--fetch` looks up the words of labelled texts too, and prints those it finds. It does not fail on them: a
   word such as "true" stands in most sources, and only a reader can tell a mention from a quotation.
5. The counts in the README are compared with those of the tool by a test.

## Consequences

- A new text in double quotation marks on a covered page costs one ledger line with its reason.
- The reasons are judgements. A false reason that no other text has passes the offline check.
