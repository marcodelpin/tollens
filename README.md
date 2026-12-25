**English** | [Italiano](README.it.md)

<p align="center"><img src="assets/tollens-512.png" alt="Tollens logo" width="160"></p>

# Tollens

Tollens checks arguments with a proof assistant. Each argument is written in Lean 4 as a set of
declared premises and a conclusion, and Lean checks whether the conclusion follows. The name comes
from modus tollens, the rule "if P then Q; not Q; therefore not P": when a conclusion is rejected, at
least one of the premises that entail it has to go, and a formal proof shows exactly which premises
those are.

This repository holds the engine (the Lean core in `Proofs/Core/`, the checks in `tools/` and
`verify.sh`), the [method guide](docs/METHOD.md) and eight topics with 98 checked arguments, from the
classics of philosophy to the socialist calculation debate. The contested public debates are in a
second repository, [tollens-debates](https://github.com/marcodelpin/tollens-debates): abortion, economics, animal ethics, court rulings, end of
life and opposing editorials, 63 arguments, checked by this same engine. The tag
[`single-repository`](https://github.com/marcodelpin/tollens/tree/single-repository) marks the last
commit with all 161 in one place; [`MOVED.md`](MOVED.md) gives the new address of each folder. To check
your own arguments with the engine, see [Your own collection](#your-own-collection).

> **Status and validation level.** Written with AI assistance. What is machine-checked: every
> theorem compiles with no `sorry`, and `verify.sh` re-checks every row (98 standalone snippets
> compile, 98 negative controls are rejected for the intended reason). What is NOT checked by a
> machine: whether a premise is true, whether a formalization is a faithful reading of its source,
> whether a quotation is exact (on four topics the words of 256 quotations were
> found in their sources; see Limits). The work has not been peer-reviewed.
> Intended use: reference and research material, open to review; report an error by naming the
> file, the row id (for example A0045) and the premise.

## Method

The process for analysing a text with Tollens (collecting, mapping, formalizing, presenting and
reviewing) is in the method guide, [`docs/METHOD.md`](docs/METHOD.md), refined over time.

- **Lean decides form, never truth.** Lean 4 (core only for every proof; no Mathlib import) checks
  that a conclusion follows from its premises, that a countermodel satisfies its premises, or that a
  set of claims is contradictory. It says nothing about whether a premise is true.
- **Premises are declared.** Every premise is a hypothesis in the statement of a theorem, with a
  one-line comment saying what it means. Nothing is hidden in a definition or an axiom: an `axiom` declaration in the library, a snippet or
  a control fails the check, and the only axioms a proof may use are Lean's standard
  `propext`, `Quot.sound` and `Classical.choice`.
- **Premises are graded.** Premises are tagged by kind in the Lean comments (`[definition]`,
  `[fact]`, `[moral premise]`; a topic may use labels of its own); a row reaches depth 2 when its
  topic page lists its premises with their sources, or when every `[fact]` premise has a source on
  its tag line (see Limits), and the status note of a row below depth 2 (`ids.tsv`) names a premise
  still untagged or unsourced; interpretive readings of a text are named in the theorem that needs
  them; legal provisions carry a verification grade on the legal-systems page of
  [tollens-debates](https://github.com/marcodelpin/tollens-debates) (read at the primary source or not).
- **A value judgement is a premise like any other.** Moral or political principles are not
  smuggled in as facts and not ruled out either: they appear as named hypotheses, so a reader who
  rejects a conclusion can name the principle they reject.
- **Every row has a negative control.** For each verdict, a control file removes a premise (or
  asserts the opposite form, or adds a premise the model violates) and must fail to compile, for a
  proof reason, not a typo. A `proof-only` control (`tools/controls.tsv`, column `claim`) shows that
  the published proof depends on what the control changes (the premise it removes, or the form it
  reverses where the theorem states a computed fact and has no premise), not that a premise is
  necessary; a `model:` control shows a property of the model or countermodel it names, and may
  remove no premise at all. Necessity is claimed only where such a declaration is named.

## Verdict types

| Verdict | Meaning | What Lean produces |
|---|---|---|
| VALID | the conclusion follows from the premises | a proof |
| INVALID | the premises can hold while the conclusion fails | a countermodel |
| INCONSISTENT | the claims held together imply False | a proof of False from them |
| CONSISTENT | the claims can all hold at once | a model of all of them |
| CONDITIONAL | the named premises imply False; no model of the whole position is given | a proof of False from the named premises |

A CONSISTENT verdict says nothing about whether the claims are true; an INCONSISTENT verdict shows
that one claim must go, not which one. The legal-systems table of tollens-debates uses finer
levels, defined there. The vocabulary is defined once as statement shapes in `Proofs/Core/Verdicts.lean`.

INVALID is said of premises and a conclusion, not of an author. [`docs/STEPS.md`](docs/STEPS.md) says whose
step it is: one that the text takes, one that the text itself says does not follow, or a form of ours.

### Depth and review

A verdict says what follows; two further measures say how far the analysis of a row goes and who
has checked it. **Depth**, on a fixed scale where each level includes the ones below: 1 the thesis
is formalized; 2 every premise has a source or is a declared definition or moral premise; 3
objections and replies are formalized, as rows or theorems; 4 the verdict is calibrated against a
published formal result. **Review**: machine-checked (Lean only), human (fidelity to the sources
reviewed by a person), peer-reviewed; no row has yet been reviewed by a person. Both are columns of
`ids.tsv`, derived from what the files state by `tools/depth.py`, never assigned by hand: a level
that cannot be established from the files counts as not reached, and the `status_note` column says
what is missing. A depth criterion counts only when the files name its evidence: a source on the
premise's own line, an objection or reply that is a row or a theorem whose doc comment says so, a
calibration that names the published formal result and states agreement; a comparison the page
calls informal is not a calibration. A review value other than machine-checked needs an evidence
row in `tools/reviews.tsv`. Each topic page opens with a status line generated from them. A third measure,
breadth (how much of a topic is covered, against a public reference map of its arguments), will
follow; until then every page says "breadth: not yet measured".

## Domains

- **Classic arguments of philosophy** - `classics/README.md` (A0028-A0086, `Proofs/Classics/`). Calibration
  against published formal verdicts (Goedel's ontological argument, Condorcet's paradox, Anselm and
  Gaunilo, and others), where Lean must reproduce the known result, plus new formal work on
  arguments with no machine-checked version found.
- **Social choice** - `social-choice/README.md` (A0100-A0109, `Proofs/SocialChoice/`). Arrow's impossibility
  theorem for 2 voters and 3 alternatives, calibrated against the published Isabelle/HOL proof
  (Nipkow), with a concrete rule for every premise except asymmetry showing that the others are
  jointly consistent (no such rule is given for asymmetry); linked to Condorcet's paradox (A0030).
- **Vagueness** - `vagueness/README.md` (A0110-A0118, `Proofs/Vagueness/`). The sorites paradox: the
  classical premise set (inconsistent) and the main responses (epistemicism, supervaluationism,
  degrees of truth, contextualism, nihilism) as alternative premise sets, calibrated against a
  published formal treatment and linked to the gradualism rows of the abortion domain (in tollens-debates).
- **Free will** - `free-will/README.md` (A0130-A0135, `Proofs/FreeWill/`). Van Inwagen's consequence argument (rules Alpha and Beta), the published countermodel to Beta (McKay and Johnson) as a Lean model, the repair with Beta 2, and two compatibilist replies (Lewis's local miracle; the conditional analysis with Lehrer's objection).
- **Is and ought** - `is-ought/README.md` (A0149-A0151, `Proofs/IsOught/`). Hume's paragraph on "is" and "ought" (Treatise 3.1.1): the step from facts alone and with its bridge premise named, Reid's reply on the first principles of morals, and the barrier theorem of Restall and Russell with the mixed sentences it does not cover.
- **Personal identity** - `personal-identity/README.md` (A0153-A0155, `Proofs/PersonalIdentity/`). Locke's criterion, the same person by the same consciousness (Essay II.xxvii), with Reid's brave officer; Grice's amendment by overlapping memories and what it no longer says; the same person and the same man in Locke. Butler's circle is given in words.
- **What we can know** - `knowledge/README.md` (A0156-A0159, `Proofs/Knowledge/`). Hume on induction: the step from observed to unobserved cases with and without uniformity, his argument that nothing proves uniformity, and Reichenbach's reply; the Cartesian circle: Arnauld's objection and Descartes's reply on present and remembered perception, with what each reading of it leaves to pay.
- **The socialist calculation debate** - `calculation/README.md` (A0160-A0163, `Proofs/Calculation/`). Mises on calculation without a market for the means of production, and the limit he sets to it; Hayek in 1945 on knowledge that cannot be given to one mind, and what it takes to carry this to a board that fixes prices; Lange's reply to Mises on the two senses of price; the trial and error of Taylor and Lange, with a right value that stays still and one that moves ([map](calculation/MAP.md)).
- **Shared foundations** - `foundations/README.md` (`Proofs/Core/`). The concepts several arguments use
  (verdicts, modal logic, deontic notions), defined once.

## Scope and direction

The domains above are worked examples, chosen to test the method on arguments of different kinds:
philosophy with published formal verdicts to calibrate against, impossibility theorems and paradoxes,
and a historical debate between economists with the replies of both sides. The contested public debates,
where the method meets empirical premises, legal texts, a court ruling and newspaper editorials, are in
[tollens-debates](https://github.com/marcodelpin/tollens-debates). Neither list is the boundary of the project, which will grow over time.
Directions under consideration:

- **More rulings and articles** - other judgments and opinion pieces, in the form the topics of
  tollens-debates already use.
- **Discussions in general** - any exchange where people give reasons for a conclusion, so that a
  disagreement can be traced to the premise where the sides part.

The method stays the same: premises declared, verdicts machine-checked, a negative control for
every row.

## Related work

Projects near Tollens (ontologies with checked certificates, philosophy in Lean, argument maps, checking
tools, law and social choice), the day we read each, and, function by function, what they do and what Tollens does:
[`docs/RELATED-WORK.md`](docs/RELATED-WORK.md).

## How to verify

Everything can be re-checked without trusting this text. For every row the repository holds, in the directory `<topic>` of its domain (`classics/`,
`social-choice/`, `vagueness/`, `free-will/`, `is-ought/`, `personal-identity/`, `knowledge/`,
`calculation/`; the list is `topics.tsv`):

- `<topic>/snippets/<id>.lean` - a standalone Lean file (core only, no imports) with the declarations the
  row cites, copied unchanged from `Proofs/` (with the `Proofs/Core/` definitions they use inlined),
  and one comment line per premise saying what it means;
- `<topic>/controls/<id>_control.lean` - the negative control described above. Before the first
  `-- CONTROL` marker each control file holds "twin" theorems with ALL their premises and the same
  generic proof: they must compile, which shows the proof method is not the reason for the failure.

```
git clone https://github.com/marcodelpin/tollens.git && cd tollens
lake build                          # the whole library (needed by the copy check of verify.sh)
bash verify.sh                      # every row: snippets, controls, axioms, copies
lake env lean $(python3 tools/lean_entry.py Ablation)   # is each premise needed, can they stand together (docs/PREMISES.md)
lake env lean $(python3 tools/lean_entry.py SameForm)   # have two premises that a map counts as one the same form (docs/adr/0007-debate-map.md)
python3 tools/sources.py on F0197    # which premises rest on this document (docs/SOURCES.md)
python3 tools/map.py states           # premises set aside: how many cases are answered, how many NOT STUDIED (docs/adr/0007-debate-map.md)
lean classics/snippets/A0045.lean   # one row
```

`verify.sh` prints one line per row, for example `A0045 snippet=OK control=REJECTED axioms=Classical.choice,propext`,
ends each of its eight tables (classic arguments, social choice, vagueness, free will, is and ought,
personal identity, what we can know, the calculation debate) with a total, and exits 0 only if every check passes. `snippet=OK`: the standalone file compiles with no error and no `sorry`,
and every `#print axioms` in it produced a report. `control=REJECTED`: the twins compile with no
`sorry`, and every control block fails to compile because of a proof failure (unsolved goals, a type
mismatch, a failed tactic, `omega` or `decide` refuting the goal); a block that fails on an unknown
identifier or field, or on a syntax error, is reported as `control=BAD-REASON` and does not count.
`axioms=`: `none`, or only the standard three. The rows `verify.sh` checks are the argument ids of
`ids.tsv` (see "Ids and how to cite" below); `tools/ids.py check` runs first, and each table's ids are
checked against `<topic>/snippets/` and `<topic>/controls/`.

Toolchain: the Lean version pinned in `lean-toolchain` (v4.37.1), installed with
[elan](https://github.com/leanprover/elan). `verify.sh` needs the `lean` binary (set
`LEAN=/path/to/lean` if it is not on the PATH), bash, coreutils, `grep`, `sed`, `awk` and `python3`
(standard library only, for the scripts in `tools/`); its copy check, which compares each snippet
with the declarations of `Proofs/`, also needs `lake` and the library built with `lake build` first
(`SKIP_COPY_CHECK=1` skips it, and the run then ends with `RESULT: PARTIAL`, exit 3). On Windows
run it from Git Bash or WSL; `tools/ids.py` uses `fcntl` where it exists and `msvcrt` on Windows. `lake build` builds the whole library and downloads
nothing but the toolchain: the library has no dependency. CI runs `lake build` (failing on any `sorry`),
the two tools that read the whole library (`tools/AxiomAudit.lean`, `tools/Ablation.lean`), `tools/SameForm.lean` and `bash verify.sh` on every push. The warnings `not explicitly referenced` printed by `lake build`
for unused hypotheses are intended: they show premises that carry no weight.

## Your own collection

You can check your own arguments with this engine, in a repository of your own. The engine comes as one
Lake dependency: Lake checks out this whole repository, tools included, in `.lake/packages/tollens/`.

1. `lakefile.toml` asks for the engine and declares your library (any name except `Proofs`, the engine's):

   ```toml
   name = "my-arguments"
   defaultTargets = ["MyArguments"]
   [[require]]
   name = "tollens"
   git = "https://github.com/marcodelpin/tollens"
   rev = "<a commit of tollens>"
   [[lean_lib]]
   name = "MyArguments"
   ```
2. `topics.tsv` has one line per topic: its folder, its library folder, its two pages, the checks it asks
   for. `repo.tsv` has the name, the address and the first id number. Fields: `tools/topics.py`.
3. `ids.tsv` and the tables of `tools/` (`controls.tsv`, `ablation.tsv`) describe your rows, as they do here.
   `repo.tsv` also needs `elsewhere` (`-` if there is no other register). Most theorem comments must open with the id
   and the verdict, as in `A0001 (VALID)`. `tools/ablation-report.tsv` is written, after `lake build`, by
   `ABLATION_OUT=. lake env lean $(python3 .lake/packages/tollens/tools/lean_entry.py Ablation)`.
4. `verify.sh` is one command: `exec bash .lake/packages/tollens/verify.sh "$@"`. Run `lake update`, `lake build`,
   `bash verify.sh`.

[tollens-debates](https://github.com/marcodelpin/tollens-debates) is a complete example; the reasons are in [ADR 0006](docs/adr/0006-two-repositories.md).

## Ids and how to cite

Every element has a project-wide id: one letter for the KIND of element followed by a progressive
number of four digits. The topic is not part of the id, so an id never changes when a row is
relabelled or appears in a second domain.

| Letter | Kind | Example |
|---|---|---|
| A | argument: a verified row (a snippet, a negative control, a verdict) | A0045 |
| F | source: a book, an article, a ruling, a statute, a formalization a row cites (registered for every topic page here) | F0014 |
| P | premise (reserved, not yet assigned) | |
| C | concept (reserved, not yet assigned) | |

The registry is `ids.tsv` at the repository root, one line per element, tab-separated:
`id kind themes path title alias`. `themes` holds the topic labels, several per element allowed
(for example `classics,classics/condorcet,social-choice` for Condorcet's paradox): the first is
the directory of the row, the others say where else it belongs. `path` is the snippet of an
argument, or the document that first cites a source. `alias` is the code a row had before the ids
(K1-K59 in classics, S1-S10 in social choice, V1-V9 in vagueness); every table shows it once per row as "(was K12)".

The two repositories share one numbering, and no id changed when the 63 rows moved. New ids are below 5000
here and from 5000 in [tollens-debates](https://github.com/marcodelpin/tollens-debates). `ids-elsewhere.tsv` lists the ids that live there, so none is
used twice and `python3 tools/ids.py resolve A0001` still answers, with the new address.

- Cite a row by its id: "Tollens A0045". The id is also the name of its files,
  `<topic>/snippets/A0045.lean` and `<topic>/controls/A0045_control.lean`.
- Resolve an old code or an id: `python3 tools/ids.py resolve K12` prints the line of `ids.tsv`.
- Add an element: `python3 tools/ids.py next A` prints the next free id and reserves it under a lock,
  so two workers of the same clone never get the same number; then add its line to `ids.tsv`. The
  lock is per clone: two separate clones can reserve the same number, so an id is final once it is
  on main (`check` rejects a duplicate there); cite only ids that are on main.
- `python3 tools/ids.py check` (run by `verify.sh`) fails on a duplicate id, a duplicate old code,
  a row file without an id or an id without its files. Lean declaration names are not ids and do
  not change.

### How to cite

Cite two things: the version of Tollens and the id of the element.

- The version: `CITATION.cff` at the repository root holds the metadata (title, author, the licence
  split in its message, repository, version); GitHub shows it as "Cite this repository". Each release
  has a DOI on Zenodo: cite the DOI of the version you used rather than the repository address.
  Version 1.1: https://doi.org/10.5281/zenodo.25031240. Version 1.0: https://doi.org/10.5281/zenodo.25011866. All versions (resolves to the latest): https://doi.org/10.5281/zenodo.25011865.
- The element: its id, for example "Tollens 1.1.0, A0045". An old code (K12, S3, ...) still
  resolves: look it up in the `alias` column of `ids.tsv` or run `python3 tools/ids.py resolve K12`.
- An exact file: when a citation must point at one file as it was (a snippet, a control, a table),
  add its SWHID from Software Heritage (https://archive.softwareheritage.org), which identifies that
  exact content independently of this repository.

## Limits

- Not peer-reviewed. The proofs are machine-checked; the choice of premises, the readings of the
  sources and the exactness and fairness of the quotations are not.
- On four topics (is-ought, personal-identity, knowledge, calculation) a program looked the quotations up in
  their sources, and `tools/quotes.tsv` keeps the result. The file has 601 quoted texts: 256 were found in a
  source, 143 are translations made by this repository, 14 were not found by the machine, 1 has a source
  that it cannot read, and 187 are not quotations (a word that is mentioned, a gloss, a title). The program
  compares words, not punctuation or meaning; the labels and the reasons in the file are judgements.
  `tools/source-copies.tsv` says which copy of each source was read ([ADR 0010](docs/adr/0010-source-copies.md)).
  `verify.sh` checks only that the pages still have the texts of that file; the look-up needs the network and
  is run by hand (`tools/quotes.py --fetch`). The quotations of the other folders are counted, not looked up.
- A theorem compiles even when a premise is badly worded: check that each premise says what is
  meant.
- A formalization is one reading of an argument. Where a text admits several readings, the
  domain file names the one used, and other readings may give other verdicts.
- Whose step it is, where a conclusion does not follow, is recorded for the rows that open with INVALID; the
  other INVALID theorems are listed in [`docs/STEPS.md`](docs/STEPS.md) as not answered yet. The answers are
  readings of ours, and `tools/steps.py` checks only their form ([ADR 0009](docs/adr/0009-whose-step.md)).
- Empirical premises are never proved, and not every one is tagged and sourced yet. A row reaches
  depth 2 in one of two ways: a bullet of the section "Premises in words and their sources" of its
  topic page names the row, and then the `[fact]` lines of its snippet are not checked one by one;
  or each `[fact]` tag line of its snippet carries a source (a URL, the prefix `doi:`, a year anywhere on
  the line, also one that is part of the fact itself, or a source id registered in `ids.tsv`: only
  the form is checked). In both ways the row stays at depth 1 when `tools/premises.tsv` records one of its premises as a fact
  without a source, unless the tag declares a condition of the case
  ([ADR 0008](docs/adr/0008-depth-of-recorded-facts.md)). For a row below depth 2, the status
  note in `ids.tsv` names a premise without a tag line or a fact without a source. A verdict that
  depends on an empirical premise is only as good as that premise.
- Lean 4 core has no real numbers: quantitative premises use whole numbers on a stated scale.
- Three layers, three scopes (see `docs/adr/0002-verifier-scope.md`):
  - **Lean** checks the proofs: every snippet compiles with no `sorry`, so its theorems follow from
    its premises, and every negative control is rejected. A rejected `proof-only` control shows that
    the proof depends on what the control changes: the premise it removes or, where the theorem has
    no premise (a computed fact, a countermodel), the opposite form it asserts; a rejected `model:`
    control shows a property of the model or countermodel it names (`tools/controls.tsv`, column
    `claim`), and may remove no premise at all.
  - **`verify.sh`** runs a fixed list of text checks on the bookkeeping, written for the honest
    mistakes of a careful author: ids, citations of theorems, verdict keywords and whether a
    qualifier follows each of them in both languages, snippet header paths, control classes, depth
    evidence, and the provisions and numbers of legal rows (today in tollens-debates). Each check reads text by pattern: it
    catches the slips it was written for, not every slip (the known limits are listed below), and it
    is not a guard against edits crafted to pass it.
  - **Nobody checks automatically** that a row's prose says what its theorem states: whether a
    position is described fairly, whether a qualifier, a negation or a number belongs to the claim
    it is attached to, whether a premise is worded as meant. That is reviewed by people; the row
    and its snippet are both public, and can be compared.
- Known limits of the checks of `verify.sh`, for slips an author can make: the Theorems cells of the
  two languages must spell each name the same way (a short code in one language and its qualified
  name in the other are reported as a difference), and a code after a serial comma (`TR1, KS3, or
  V4`) is not read; a verdict counts as qualified when any word follows its keyword, so what the
  qualifier says is not compared and words placed before a later keyword are credited to the verdict
  before it; a tag is read only on a comment line of its own, above the theorem or between its
  binders, and a theorem that no comment names and none of whose hypotheses is tagged is not checked
  for tags; a bracket that is not a listed kind (a misspelled `[fcat]`, or a label of the topic's
  own such as `[tolerance]`) is not asked for a source; in a legal row a provision with a letter
  prefix (`L2212-1`) is compared only after its hyphen, the end of a range of lettered provisions
  (`243A-243C`) is not compared, and an Italian range written in words (`dalla 13a alla 20a
  settimana`) is reported as a difference; a test file passes when at least one of its tests runs.
- Gap classes of `verify.sh`, out of its scope: a row hidden in a fenced or HTML-wrapped block, or
  indented by hand; an escaped pipe inside a cell; a reversed or sparse range of theorem codes; a
  declaration placed before a control so that its error supplies the expected failure; a control
  name that only contains the word `control`; a negative control that can pass on a failure other
  than the intended one; a `model:` entry of the control manifest, checked to exist but not to hold
  in the case it is credited for; two codes or two numbers swapped inside one cell; a ledger entry
  moved into an HTML comment.
- Premise coverage is not measured. The coverage count (`python3 tools/claims.py coverage`) finds
  223 hypotheses of cited theorems whose names do not appear in the argument pages; a page may state
  a premise in other words, so the count is not a measure of premises actually left out. A sample
  of 15, taken on an earlier count that included the rows now in tollens-debates, found 2 not stated in other words and 1
  stated in part; on the current count no sample has been measured, and the share over all
  hypotheses is not known.

## License

Code (Lean sources, `verify.sh`, build files): MIT, see `LICENSE`. Texts (the Markdown documents):
CC BY 4.0, see `LICENSE-CONTENT`. Quotations from third-party works stay under their own terms.
`CITATION.cff` has no `license` field: the Citation File Format reads that field as the licence of
the whole work (and a list of licences as alternatives), so MIT there would read as the licence of
the texts too; the split above is stated in its `message`.
