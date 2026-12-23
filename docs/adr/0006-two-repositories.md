**English** | [Italiano](0006-two-repositories.it.md)

# ADR 0006 - Two repositories: the engine with its examples, and the debates

- Status: accepted
- Date: 2026-12-23
- Scope: `topics.tsv`, `repo.tsv`, `ids-elsewhere.tsv`, `tools/`, `verify.sh`, `MOVED.md`
- Refines: [ADR 0002](0002-verifier-scope.md)

## Context

One repository held two things: a way of checking arguments (the Lean core, the checks, the method guide) and
161 arguments in fourteen topics. Six of the topics are contested public questions. A reader who wanted
the method had to take the debates with it, and whoever wanted to check arguments of their own had to copy
the tools, because the names of the topics were written inside them.

## Decision

1. **Tollens keeps the engine and eight topics** (98 rows): classics, social choice, vagueness, free will, is
   and ought, personal identity, knowledge, the calculation debate. They show the method on arguments of
   different kinds.
2. **The six debates are in [tollens-debates](https://github.com/marcodelpin/tollens-debates)** (63 rows): abortion, economics, end of life, court
   rulings, animal ethics, editorials. The split says nothing about the worth of a topic, and no verdict changed.
3. **The engine is one Lake dependency.** Lake checks out the whole of Tollens under
   `.lake/packages/tollens/`, so one pinned commit carries both `Proofs/Core/` and the tools. Nothing is copied.
4. **No tool names a topic.** The topics are rows of `topics.tsv`; the tools read it from the repository that is
   checked, which may be another than the one that holds them. A folder of snippets with no row fails.
5. **The second library has another name**, `Debates`. With two libraries named `Proofs`, Lake looks for the
   modules of one inside the other and the build fails. Names of theorems did not change.
6. **One numbering, two registers.** No id changed. New ids are below 5000 in Tollens and from 5000 in
   tollens-debates. Each repository reads the register of the other: `ids-elsewhere.tsv` here,
   the `ids.tsv` of the pinned engine there. An id present in both is an error.

## Rejected

- **A git submodule**: a second pin beside the one Lake needs for the import; the two can disagree.
- **A released copy of the tools**: a correction in one copy does not reach the other.
- **A shared CI action**: it works only on a server, while `verify.sh` must run on the reader's machine.
- **Folders that point to the new address**: `MOVED.md` says it once.

## Limits

- Three features of the engine have no topic here that uses them: the positions table, the page of legal systems,
  the pairs of a thesis and its published answer. Here only unit tests exercise them.
- The pin moves only when someone changes it. On every push the CI of this repository also builds and verifies
  tollens-debates with the changed engine, so a change that breaks it is seen here first.
- A third collection must choose its own block of ids: nothing prevents a clash with a repository that
  the register does not name.
- A change in the text of the generated pages makes this job fail until tollens-debates writes them again.

## Consequences

An old address of a moved file no longer opens on the main branch; `MOVED.md` gives the new one, and the tag
`single-repository` keeps the last commit with everything together. `docs/PREMISES.md` and `docs/SOURCES.md`
are generated in each repository from its own rows. The method guide has one copy, here.
