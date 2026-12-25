**English** | [Italiano](RELATED-WORK.it.md)

# Related work - projects near Tollens

Tollens checks arguments with the proof assistant Lean: premises are declared, and Lean says whether
the conclusion follows. This page describes projects that do something close to it.

For each project we read the README and the files behind our sentences; for the two works on Goedel, the
abstract and the author's summary. We ran none of them. If a line is wrong or out of date, please open an
issue. "Our" rows are those of this repository and of
[tollens-debates](https://github.com/marcodelpin/tollens-debates), which holds the contested public debates.

## When we read them

[`tools/related.py`](../tools/related.py) lists what changed since.

| Date of reading | Projects |
|---|---|
| 24 December 2026 | Open Ontologies |
| 23 December 2026 | formal, Lean Init IDE, Formalizing Philosophical Texts, Machine-Verified Ethics, formal-logos, Argdown, CMDDR, LogiKEy |
| 22 December 2026 | all the others on this page |

## Open Ontologies

[Open Ontologies](https://github.com/fabio-rovai/open-ontologies) (F. Rovai, MIT) is an engine for
ontologies in OWL and RDFS. It derives consequences, checks data against SHACL shapes, and shows the
effects of a change before the change is applied.

The derivations of its rule-based reasoner can
be written to a file, a certificate, which names the rule and the premises of every step. A separate checker,
written in Lean, reads the certificate and refuses it if one step is wrong. The project itself
says what carries no certificate: the unsatisfiability answers of its OWL DL command. Its library can now certify some
of them, but [no command calls that part yet](https://github.com/fabio-rovai/open-ontologies/blob/main/docs/lean-certificates.md).

| Question | What the project says |
|---|---|
| What does an accepted certificate guarantee? | With the built-in rules, every conclusion is true in every model of the asserted triples: it follows from them |
| Does it say that the triples are true? | No: it "certifies the inference and never the premises" |
| What if the user supplies rules? | The verdict changes from `entailed` to `entailed_under_supplied_rules`: "the rules themselves are assumed, not checked" |
| Are the triples in the file those of the store? | The checker cannot tell: "it reads files, not the store and not the run". Another command, `certificate-check`, compares a digest of the two |
| Is every axiom of the ontology used? | No. The rules cover 37 of the 78 of the OWL 2 RL profile, and an axiom that no rule reads "is invisible here" |
| Is the ontology consistent? | An accepted certificate does not say it, and a run that finds no clash does not either |

The last three rows come from its [README](https://github.com/fabio-rovai/open-ontologies/blob/main/README.md) and its [documentation](https://github.com/fabio-rovai/open-ontologies/blob/main/docs/lean-certificates.md). We added them after its author
[read this page](https://github.com/fabio-rovai/open-ontologies/issues/523) and named them.

Tollens draws the same line between "it follows" and "it is true". The difference is in the starting
point. Open Ontologies starts from data and rules that are already formal. Tollens starts from
arguments in ordinary language,
whose premises must first be reconstructed.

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
| The two facts | The two statements, each with its source | Whether each statement is true |
| The bridge | A label: moral premise, reconstructed, stated by no source | Whether to accept it |

The [Catholic Semantic Canon](https://github.com/CatholicOS/ontology-semantic-canon) (Apache-2.0)
shows what the middle column can look like in one field. Its README describes a formal ontology of
Scripture, Tradition and the Magisterium, which records how the sources relate "in terms of authority,
chronology, and theological weight".
Tollens takes no position on religion, and this idea speaks only for us.

One part of the first row now exists, as data ([`sources.json`](sources.json), [page](SOURCES.md)). The idea comes from Open Ontologies and from
[CMDDR](https://github.com/CatholicOS/cmddr) (CC BY-NC-ND 4.0), which curates one identifier for each document of the Magisterium.
CMDDR also records the authority of documents and passages; our records give no weight to a source. We copied no code and no data.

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
| [lean-countermodel](https://github.com/exponentlabshq/lean-countermodel) | The prover Vampire finds a finite countermodel; Lean checks it | First tried on Spinoza, who is among our classics too | MIT |
| [Common Ground](https://github.com/ysmouhib/common-ground) | Checks arguments in first-order logic and finds where positions conflict | Same interest in where the sides part | MIT |
| [formal](https://github.com/yamafaktory/formal) | Checks properties of program code stated in Lean | Same warning: a proof concerns the formal version | MIT |
| [Lean Init IDE](https://github.com/Qedium/lean-init-ide) | Runs Lean inside the browser | Another way for readers to check a row without installing Lean | Apache-2.0 or MulanPSL-2.0 |
| **Law, norms and social choice** | | | |
| [LogiKEy](https://github.com/cbenzmueller/LogiKEy) | Embeds many logics, those of obligation among them, in Isabelle/HOL, for ethical and legal reasoning | Treats what is due as a logic; for us it is mostly a premise | none published |
| [lean-us-law](https://github.com/lexifina/lean-us-law) | Encodes United States federal law and, in part, the law of 27 states, and lists faults, marking which are proved | Our [abortion laws page](https://github.com/marcodelpin/tollens-debates/blob/HEAD/abortion/LAWS.md), in tollens-debates, compares laws with proclaimed principles | CC0-1.0 |
| [EconCSLib](https://github.com/gametheoryinlean/EconCSLib) | A library for game theory and social choice | Proves Arrow's theorem for any finite number of voters; our row A0100 has two | Apache-2.0 |
| **Goedel's ontological argument** | | | |
| [C. Benzmueller, Lean 4 port](https://arxiv.org/abs/2609.26806) | Carries the Isabelle/HOL study of Goedel's and Scott's variants to Lean 4 | Covers more than our rows A0028 and A0029, written independently | paper CC BY 4.0 |
| [B. Lindheim, map of variants](https://kodakodapa.github.io/autoresearch-findings/findings/ontological-variant-map.html) | Tests every subset of the axioms of each variant | Places results like ours in a full map | code MIT, texts CC BY 4.0 |

## What we did not find elsewhere

These are results of searches, not claims to be first. The searches of 8 December 2026 covered arXiv,
OpenAlex, GitHub and a general search engine; PhilPapers could not be read. On 23 December 2026 we repeated only the
first, in GitHub's search of Lean code, and compared the third with the projects read that day. We did not find:

- a machine-checked formalization of the public debate on abortion, with the arguments of its sides;
- a comparison of the abortion laws of many legal systems with the principles each one proclaims;
- a separate control file for every argument of a collection, which must fail to compile once a premise
  is removed or changed. Negative controls as such are not new: see the table below.

## Function by function

A project in **bold** goes further than Tollens on that function, and stands first. Where an
idea is theirs the row says so; we copied no code.
The kernel is the small part of a proof assistant that checks every proof.

| Function | Who does it, and how | Tollens | What ours does not do |
|---|---|---|---|
| Inference checked by a small kernel | All those under "Philosophy in Lean" and "Checking tools", with Lean; LogiKEy with Isabelle. Argunauts relies on the solver Z3 | yes, since 9 December 2026: `verify.sh`, [ADR 0002](adr/0002-verifier-scope.md) | Nothing here checks that the formal version is faithful to the text |
| Premises declared and tagged | **formal-logos** keeps source, passage, claim and statement as separate records. Lean-PHI records added premises apart from the author's | yes, since 9 December 2026: a tag beside each premise ([guide](METHOD.md), rule 2.2); a fact recorded without a source lowers the depth of the row ([ADR 0008](adr/0008-depth-of-recorded-facts.md)) | A premise has no record of its own shared between arguments |
| Negative control per argument | Open Ontologies (forged certificates), lean-countermodel and Common Ground have controls, not one per argument. formal changes the program to test the property | yes, since 9 December 2026: `tools/controls.tsv`, [ADR 0001](adr/0001-verifier-contract.md) | A control shows that the published proof uses a premise, not that every proof must |
| Audit of axioms | **Eternal Recurrence** also publishes the axioms of every declaration. formal, formal-logos, Common Ground and Open Ontologies audit their proofs | yes, since 22 December 2026: [`tools/AxiomAudit.lean`](../tools/AxiomAudit.lean); the idea comes from Open Ontologies | No published list |
| Consistency of premises, countermodels | **lean-countermodel** searches with the prover Vampire, **Common Ground** in first-order logic with Z3, **LogiKEy** with Nitpick; Ipsissima offers one for a formalized step | in part, since 22 December 2026: [`tools/Ablation.lean`](../tools/Ablation.lean), [ADR 0004](adr/0004-premise-ablation.md); ideas from Open Ontologies, formal-logos, lean-countermodel and YangmingLean | Models of at most three elements per type; [many premises](PREMISES.md) are out of reach; the countermodels in the snippets are written by hand |
| Premises tried one by one, combinations | **YangmingLean** decides all 4,096 combinations of its theses, **B. Lindheim** every subset of the axioms, **Common Ground** lists the minimal sets that give a conclusion, **Eternal Recurrence** proves what still follows without each premise; Argunauts and lean-countermodel test which premises are needed | in part, since 22 December 2026: same tool | Combinations only where a known proof or model settles them; the others are NOT STUDIED |
| Quotations against sources | **Ipsissima** checks a whole reconstruction word for word; **Common Ground** refuses a quotation that is not in the text. Eternal Recurrence has a script run by hand | in part, since 22 December 2026: [`tools/quotes.py`](../tools/quotes.py), [ADR 0003](adr/0003-quotation-ledger.md); the idea comes from these three. Since 25 December 2026 it also records which copy of a source was read ([ADR 0010](adr/0010-source-copies.md)), after a proposal by the author of Open Ontologies | Four topics here, none in tollens-debates; the rest is checked by reading |
| Sources as data, identifiers of documents | **CMDDR** curates the identifiers; **formal-logos** pins the exact edition and passage | in part, since 23 December 2026: [`tools/sources.py`](../tools/sources.py), [ADR 0005](adr/0005-sources-as-data.md) | Five topics here, five in tollens-debates; the text of the passage is not stored |
| Argument map | **Argdown** draws support and attack from a simple text, **Ipsissima** puts the map beside the source, **Argunauts** makes one from a text. Formalizing Philosophical Texts lists which proofs use which | yes, since 23 December 2026: [`tools/map.py`](../tools/map.py), [ADR 0007](adr/0007-debate-map.md), from the checked theorems; the idea comes from Argdown | Seven topics have a map so far, one here and six in tollens-debates; a long one is divided by question; support and attack are drawn only when they are theorems |
| Premise switches | They answer on the page: **Eternal Recurrence** ([guided page](https://markus-learning.github.io/eternal-recurrence/)), **YangmingLean** (explorer), **Ipsissima** (suppose a claim false), **Common Ground** (dispute a premise), **formal-logos** ([explorer](https://moritzbrantner.github.io/formal-logos/answers/): accept or deny propositions) | in part, since 23 December 2026: tables made in advance, same tool; the idea comes from Eternal Recurrence | Nothing to click |
| Map in Argdown's syntax | **Ipsissima** opens and edits it; Argunauts writes it | yes, since 23 December 2026: `map.argdown`, made by the same tool | Export only: an Argdown file cannot be read in |
| From text to premises, by an AI agent | **Argunauts** has a team of agents, **Common Ground** a command that calls a language model. Ipsissima and Lean-PHI equip the reader's own assistant | in part, since 10 December 2026: a [guide](METHOD.md) for a person or an agent | No program that does it |
| Permitted, forbidden, due (deontic logic) | **LogiKEy** has standard, dyadic and input/output logics, with examples from law. **formal-logos** has conditional obligation in Lean. **lean-us-law** labels each rule of the law by kind (duty, prohibition, permission and others), with its exact words | in part, since 9 December 2026: standard deontic logic in [`Proofs/Core/Deontic.lean`](../Proofs/Core/Deontic.lean) | No conditional obligation, no duty that arises from a breach; most rows take "permissible" as a plain predicate |
| Ontologies | **Open Ontologies** reasons over them, **Catholic Semantic Canon** is one | no | No ontology of the terms, no OWL or RDF |
| Editor, drawing while you type | **Argdown** (sandbox and VS Code), **Ipsissima** (map editor), **Lean Init IDE** (Lean, with the goals beside) | no | Pages and maps are files made by a program |
| Lean in the browser, without a server | **Lean Init IDE** runs it on the reader's device | no | A row can be pasted into https://live.lean-lang.org, which sends it to a server; the whole library needs Lean installed |
| Second formalization in another prover | **Open Ontologies** has its rule checker in Isabelle and Rocq too; **C. Benzmueller** carries an Isabelle study to Lean | no | Four external checkers replay our proofs at every push ([ADR 0001](adr/0001-verifier-contract.md)): that tests the kernel, not our definitions |
| Whose step fails | **Lean-PHI** looks for the first unsupported step and asks whether the author, or someone the author rejects, takes it | in part, since 24 December 2026: for each row that opens with INVALID a table gives the passage and says whether the text takes the step, points the gap out, or does not state the step in this form ([ADR 0009](adr/0009-whose-step.md), [page](STEPS.md)) | Other INVALID theorems are counted, not answered yet. A person gives the answer, and a program checks only its form |
| Engine for a collection of your own | **Open Ontologies**, **Argdown**, **Common Ground**, **Ipsissima** and **formal** are installable tools, **Argunauts** is a template repository | yes, since 23 December 2026: a Lake dependency, [ADR 0006](adr/0006-two-repositories.md) | Needs Lean and some work by hand; we know of no user but tollens-debates |
| Languages of the pages | **Machine-Verified Ethics** has its README in 15; Open Ontologies in three. Lean Init IDE, Lean-PHI and Formalizing Philosophical Texts have Chinese and English | yes, since 9 December 2026: every page in English and Italian | Comments in the Lean files are in English only |
| Review by human experts | **LogiKEy** rests on papers in scholarly journals. lean-countermodel publishes a review and says that an AI wrote it | no | Nobody yet |
