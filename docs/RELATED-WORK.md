**English** | [Italiano](RELATED-WORK.it.md)

# Related work - projects near Tollens

Tollens checks arguments with the proof assistant Lean: premises are declared, and Lean says whether
the conclusion follows. This page describes projects that do something close to it, for people who
build ontologies, study philosophy or write software.

Date of the reading: 22 December 2026. For each project we read the README and the files behind our
sentences; for the two works on Goedel, the abstract and the author's summary. We ran none of them.
If a line is wrong or out of date, please open an issue. "Our" rows are those of this repository and of
[tollens-debates](https://github.com/marcodelpin/tollens-debates), which holds the contested public debates.

## Open Ontologies

[Open Ontologies](https://github.com/fabio-rovai/open-ontologies) (F. Rovai, MIT) is an engine for
ontologies in OWL and RDFS. It derives consequences, checks data against SHACL shapes, and shows the
effects of a change before the change is applied.

Its engine does not ask to be trusted. The derivations of its rule-based reasoner can
be written to a file, a certificate, which names the rule and the premises of every step. The project
itself says which results carry no certificate, such as the unsatisfiability
answers of its tableaux reasoner. A separate checker, written in Lean, reads the
certificate and refuses it if one step is wrong.

| Question | What the project says |
|---|---|
| What does an accepted certificate guarantee? | With the built-in rules, every conclusion is true in every model of the asserted triples: it follows from them |
| Does it say that the triples are true? | No: it "certifies the inference and never the premises" |
| What if the user supplies rules? | The verdict changes from `entailed` to `entailed_under_supplied_rules`: "the rules themselves are assumed, not checked" |

Tollens draws the same line between "it follows" and "it is true". The difference is in the starting
point. Open Ontologies starts from data and rules that are already formal. Tollens starts from
arguments in ordinary language: their premises must first be reconstructed, and Lean cannot say
whether the reconstruction is faithful to the text.

Tollens took up two practices after reading this project:

- **An audit of the whole library**, in use since 22 December 2026.
  [`tools/AxiomAudit.lean`](../tools/AxiomAudit.lean) checks which axioms every proof in the library
  rests on, including the proofs that no page cites.
- **The consistency of premises**, in use since 22 December 2026. There, it is a proof that the semantics of the
  checker has models; here, it concerns the premises of each argument. Anything follows from
  premises that contradict each other. [`tools/Ablation.lean`](../tools/Ablation.lean) looks for a
  model in which all the premises of a theorem hold; [the report](PREMISES.md) counts the theorems where it
  found none, and [`tools/ablation-report.tsv`](../tools/ablation-report.tsv) lists them.

## Ontologies and arguments together

An ontology defines terms and sources, and the relations among them. An argument uses them to reach a
conclusion. What follows is an idea, not something built.

Take row A0149 of Tollens, [Hume on "is" and "ought"](../is-ought/README.md). From two facts, that a
God exists and that an act has a certain observed feature, someone concludes that the act ought to be
done. Lean shows that the facts alone do not give the conclusion. It follows once a third premise, the
bridge, is named: "if a God exists, every act with the observed feature ought to be done".

| Part of the argument | An ontology could supply | What stays a judgement |
|---|---|---|
| The source | Author, work, paragraph (Treatise 3.1.1.27), and the link to Reid's reply (A0150) | Whether the formal version is faithful to the paragraph |
| The terms | One identifier and one definition for "act", "observed feature", "ought" | Whether the author uses the word in that sense |
| The two facts | The statement that a God exists and the statement that a given act has the feature, each with its source | Whether each statement is true |
| The bridge | A label: moral premise, reconstructed, stated by no source | Whether to accept it |

The [Catholic Semantic Canon](https://github.com/CatholicOS/ontology-semantic-canon) (Apache-2.0)
shows what the middle column can look like in one field. Its README describes a formal ontology of
Scripture, Tradition and the Magisterium, which records how the sources relate "in terms of authority,
chronology, and theological weight". An argument that cites such a source could point to its
entry there, if it has one, and a reader could see which premises rest on which document. Whether a premise is true would
remain outside the proof. Tollens takes no position on religion, and this idea speaks only for us.

One part of the first row now exists. [`sources.json`](sources.json) records, for five topics here and three in tollens-debates, which document and which
passage each premise comes from ([page](SOURCES.md)). Two projects gave us the idea; we copied no code and no data:

- **Open Ontologies** showed that such statements are worth keeping as data that a program can question.
- **[CMDDR](https://github.com/CatholicOS/cmddr)** (CC BY-NC-ND 4.0) curates one identifier for each document of the
  Magisterium, and points to a passage by the document's identifier and the section or paragraph. We read its README on
  23 December 2026. It also records the authority of documents and passages; our records give no weight to a source.

## Other projects

"None published" means that we found no licence file and no licence statement in the repository.

| Project | What it does | Relation to Tollens | Licence |
|---|---|---|---|
| **Philosophy in Lean** | | | |
| [formal-logos](https://github.com/moritzbrantner/formal-logos) | Turns philosophical literature into checked arguments, on the case for Catholicism and its strongest alternatives | Also keeps source, reading and proof apart | none published |
| [Lean-PHI](https://github.com/rravvenu-bot/Lean-PHI) | Rebuilds short arguments from primary texts and looks for the first unsupported step | Same question, with attention to whose inference fails | none published |
| [Formalizing Philosophical Texts](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public) | Links passages of Spinoza, Hume and others to formulas and proofs | Shares several authors with us | none published |
| [Eternal Recurrence](https://github.com/MARKUS-LEARNING/eternal-recurrence) | Studies one argument of Nietzsche, with a model for each dropped premise | Our row A0059 treats the same argument | Apache-2.0 |
| [The Humean Pincer](https://github.com/omgagi/the-humean-pincer) | Maps the ways out of the contingency argument and what each one costs | Close to our rows A0070 and A0071 | MIT |
| [YangmingLean](https://github.com/xi-zhao/yangming-lean) | Formalizes Wang Yangming and classifies 4,096 combinations of theses as consistent or not | Same interest in which theses can stand together | Apache-2.0 |
| [Machine-Verified Ethics](https://github.com/ooMike1/etica-comprobable) | Sets out ethics from five stated premises, in plain language | Also lets readers name the premise they reject | Apache-2.0; texts CC BY 4.0 |
| **Argument maps and reconstruction** | | | |
| [Argdown](https://github.com/argdown/argdown) | A simple syntax for arguments, turned into a map while you type | Shows how arguments support and attack each other | MIT |
| [Argunauts](https://github.com/debatelab/argunauts-starter) | AI agents map a text, rebuild its arguments and check validity with the solver Z3 | Covers the path from text to premises | AGPL-3.0 |
| [Ipsissima](https://github.com/jgsw/ipsissima) | Opens Argdown maps beside the passages they come from | Shows what loses support if a claim is false | MIT; its MCP server GPL-3.0-or-later |
| **Checking tools** | | | |
| [lean-countermodel](https://github.com/exponentlabshq/lean-countermodel) | The prover Vampire finds a finite countermodel; Lean checks it | Gave us the idea of searching for countermodels by machine; ours uses no external prover | MIT |
| [Common Ground](https://github.com/ysmouhib/common-ground) | Checks arguments in first-order logic and finds where positions conflict | Same interest in where the sides part | MIT |
| [formal](https://github.com/yamafaktory/formal) | Checks properties of program code stated in Lean | Same warning: a proof concerns the formal version | MIT |
| [Lean Init IDE](https://github.com/Qedium/lean-init-ide) | Runs Lean inside the browser | Another way for readers to check a row without installing Lean | Apache-2.0 or MulanPSL-2.0 |
| **Law and social choice** | | | |
| [lean-us-law](https://github.com/lexifina/lean-us-law) | Encodes United States federal law and lists faults, marking which are proved | Our [abortion laws page](https://github.com/marcodelpin/tollens-debates/blob/HEAD/abortion/LAWS.md), in tollens-debates, compares laws with proclaimed principles | CC0-1.0 |
| [EconCSLib](https://github.com/gametheoryinlean/EconCSLib) | A library for game theory and social choice | Proves Arrow's theorem for any finite number of voters; our row A0100 has two | Apache-2.0 |
| **Goedel's ontological argument** | | | |
| [C. Benzmueller, Lean 4 port](https://arxiv.org/abs/2609.26806) | Carries the Isabelle/HOL study of Goedel's and Scott's variants to Lean 4 | Covers more than our rows A0028 and A0029, written independently | paper CC BY 4.0 |
| [B. Lindheim, map of variants](https://kodakodapa.github.io/autoresearch-findings/findings/ontological-variant-map.html) | Tests every subset of the axioms of each variant | Places results like ours in a full map | code MIT, texts CC BY 4.0 |

## What we did not find elsewhere

These are results of searches, not claims to be first. The searches of 8 December 2026 covered arXiv,
OpenAlex, GitHub and a general search engine; PhilPapers could not be read. We did not find:

- a machine-checked formalization of the public debate on abortion, with the arguments of its sides;
- a comparison of the abortion laws of many legal systems with the principles each one proclaims;
- a separate control file for every argument of a collection, which must fail to compile once a premise
  is removed or changed. Negative controls as such are not new: Open Ontologies, Common
  Ground and lean-countermodel have them.

## What other projects do and Tollens does not

- **Countermodels in the general case**: lean-countermodel uses the prover Vampire, Common Ground works in first-order
  logic. The countermodels in our snippets are written by hand. A tool of ours,
  [`tools/Ablation.lean`](../tools/Ablation.lean), looks for small ones in core Lean and drops each premise in turn; the
  idea comes from [formal-logos](https://github.com/moritzbrantner/formal-logos), lean-countermodel and YangmingLean, the code is our own.
- **Quotations checked by machine**: Eternal Recurrence has a script, run by hand, that compares its German quotations
  with the critical edition; Common Ground and Ipsissima compare quotations with the source text. The idea of
  our own check comes from them (`tools/quotes.py`, written anew): it covers four topics; in the others
  quotations are checked by reading.
- **Argument maps**: Argdown, Ipsissima, Argunauts. A tool of ours, [`tools/map.py`](../tools/map.py), draws the map of a debate
  from the checked theorems and exports it in Argdown's syntax ([ADR 0007](adr/0007-debate-map.md)). The idea of the map comes from
  Argdown. The idea of setting a premise aside to see what still follows comes from the switches of Eternal Recurrence's
  [guided page](https://markus-learning.github.io/eternal-recurrence/). We copied no code. Their switches answer on the page
  as you click; ours are tables, answered in advance.
- **Lean on the reader's own device, in the browser**: Lean Init IDE, without sending the code to a server. A single row of Tollens
  can be pasted into https://live.lean-lang.org; checking the whole library needs Lean.
- **A second formalization**: Open Ontologies has parallel formalizations in Isabelle and Rocq. Tollens has
  one, in Lean; before a release four external checkers replay its proofs
  ([how](adr/0001-verifier-contract.md)), as formal does with an independent kernel.
