**English** | [Italiano](0010-source-copies.it.md)

# ADR 0010 - Which copy of a source was read

- Status: accepted
- Date: 2026-12-25
- Scope: `tools/quotes.py`, `tools/source-copies.tsv`, rule 2.11 of the method guide

## Context

The quotation ledger kept, for each quotation, a hash of its words, what the look-up found and the date. It did
not say which copy of the source was read. When a later run gave another result for the same quotation, nothing
told whether the source had changed or our reading of it had. Fabio Rovai, who maintains Open Ontologies, read the
code, [pointed out](https://github.com/fabio-rovai/open-ontologies/issues/523#issuecomment-8042189383)
that the ledger had a date but not the copy that was read, and proposed a hash of the downloaded copy. We hash the
text taken out of it, once for each address, for the reasons below.

## Decision

1. The copy is recorded once for each address, in a file of its own, `tools/source-copies.tsv`, not on every line
   of the ledger: many quotations share one source, and one source can be read again without touching them.
2. The hash is of the text taken out of the download, not of the downloaded file, whose code (scripts, styles,
   attributes) can change at every visit with the same text. What a reader of the page sees counts as text: a new menu
   entry or a new date at the foot of the page is reported as a change of the source.
3. The text depends on the code that takes it out, so the line also carries the version of that code. A test
   fails when the text taken out of its samples changes, and asks for a new version. It sees only what the samples
   contain: whoever changes that code raises the version. Offline, a line written by an older version is an error.
4. The line says where the text was read when that is not the address itself: the text file beside a scan, or an
   archived page.
5. When a quotation is no longer as recorded, `--fetch` says that the source changed, or that the change is ours, or
   that it cannot be told. It is ours only when every address of the source that the ledger names was read that day and
   is the copy recorded.
6. A changed copy is recorded only when every quotation of the ledger in it was looked up and is as recorded. Until
   then the old line stays, because it names the copy the ledger was checked against. An archived page does not take
   the place of the live one, and a live page replaces an archived one.
7. Offline, `verify.sh` fails when a source in which quotations were found has no copy recorded, the whole file
   missing included.

## Consequences

- Measured on 25 December 2026, with three readings within a quarter of an hour: the text of the 16 recorded
  addresses was the same each time, while the page of one of them
  (econlib.org) was a different file each time. How the sources behave over months is not known yet.
- No text of a source is stored: the hash tells that a text changed, not what changed in it. Offline nothing can say
  whether a hash is right; that takes another reading.
- A source can have several addresses, and the ledger does not say in which one a quotation was found. When it leaves
  one and still stands in another, only the change of the first is reported.
- The copies recorded on 25 December 2026 are the first. For the look-ups of 22 December it is not known which copy
  was read; they were run again, with the same results.
