**English** | [Italiano](0010-source-copies.it.md)

# ADR 0010 - Which copy of a source was read

- Status: accepted
- Date: 2026-12-25
- Scope: `tools/quotes.py`, `tools/source-copies.tsv`, rule 2.11 of the method guide

## Context

The quotation ledger kept, for each quotation, a hash of its words, what the look-up found and the date. It did
not say which copy of the source was read. When a later run gave another result for the same quotation, nothing
told whether the source had changed or our reading of it had. Fabio Rovai, who maintains Open Ontologies, pointed
this out after reading the code
([issue 523 of that project](https://github.com/fabio-rovai/open-ontologies/issues/523)), and proposed a hash of the
copy beside the date.

## Decision

1. The copy is recorded once for each address, in a file of its own, `tools/source-copies.tsv`, not on every line
   of the ledger: many quotations share one source, and one source can be read again without touching them.
2. The hash is of the text taken out of the download, not of the downloaded file. Menus, scripts and dates of a web
   page change at every visit while the text stays the same.
3. The text depends on the code that takes it out, so the line also carries the version of that code. A test holds
   the version: when the text taken out of two samples changes, it fails until the version goes up.
4. The line says where the text was read when that is not the address itself: the text file beside a scan, or an
   archived page.
5. When a quotation is no longer as recorded, `--fetch` says whether the source changed since the recorded copy, or
   is the same copy, in which case the change is on our side.
6. A changed copy is recorded only when every quotation found in it is still as the ledger says. Until then the old
   line stays, because it names the copy the ledger was checked against.
7. Offline, `verify.sh` fails when a source in which quotations were found has no copy recorded.

## Consequences

- MEASURED_EN
- No text of a source is stored: the hash tells that a text changed, not what changed in it.
- The copies recorded on 25 December 2026 are the first. For the look-ups of 22 December it is not known which copy
  was read; they were run again, with the same results.
