**English** | [Italiano](0005-sources-as-data.it.md)

# ADR 0005 - Sources as data: what the records of the premises may say

- Status: accepted
- Date: 2026-12-23
- Scope: `tools/sources.py`, `tools/premises.tsv`, `tools/sources.tsv`, `docs/sources.json`, `docs/SOURCES.md`
- Refines: [ADR 0002](0002-verifier-scope.md)

## Context

The document, the passage and the date behind a premise were prose: a tag and a source id in a Lean comment, a
line under "Sources" on the page. A program could not ask which premises rest on a document, or which have none.

## Decision

1. **The comment is the only place where a person writes.** `tools/premises.tsv` is made from the comments,
   with the text of each, and the check compares the two. Nobody edits it by hand.
2. **The premises are those Lean lists**, in `tools/ablation-report.tsv`. One without a comment gets a record
   too, "not stated". One that lives in the types, such as "the inquiry has a first stage", is known by its comment alone.
3. **Seven statuses, by fixed rules**, written at the top of `tools/sources.py`. "Not stated" is never a
   guess. Three rules are strict on purpose:
   - "X's premise" beside a text that X did not write is *attributed by one source to another*;
   - a premise whose sources were not read, says `ids.tsv`, is *not stated*;
   - a fact that a text asserts without giving a source is a *fact without a source*; the text is still named.
4. **A reconstructed premise does not rest on the document its comment names.** The answers list it apart. A
   premise with only a clause reconstructed keeps its status, with the mark "in part".
5. **A document is described in words the repository already has.** Author, title, date and kind must occur in
   `ids.tsv` or in the source's line on a page. What is not known stays empty and is counted. An external
   identifier (DOI, arXiv, ELI, ECLI, ISBN, cmddr) needs the day on which the record it points to was opened.
6. **The export is plain JSON, not JSON-LD.** A JSON-LD vocabulary would add claims we do not make: that a
   premise is "supported by" a document, for instance. And the standard library cannot check that a context
   expands as meant. A program that needs RDF can map the few keys itself.

## Limits

- The records say what the comments say. They cannot see a comment that misreads its source.
- The passage is what stands beside the id in its brackets. Further places named in a comment stay in its text.
- "Address" is the first address given for a source; a work in several volumes has others on its page.
- The register held 199 sources at this date, before the split of [ADR 0006](0006-two-repositories.md), many known by an address alone: author, title and date are empty there.
- The author in "X's premise" is looked for in the words of `ids.tsv` before the first comma.
- The check sees the form of an external identifier, not whether it names that document.
- Eight topics were covered at this date. The comments of the others follow no single form, or have no source ids.

## Consequences

A changed comment needs `python3 tools/sources.py --write`, and the difference is read before the commit. A new
source needs its line in `ids.tsv`; `--write` adds its record. A topic is covered by writing
`yes` in its `sources` column of `topics.tsv`.
