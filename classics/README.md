**English** | [Italiano](README.it.md)

# Classic arguments - calibration against published verdicts

Status of the analysis: depth 1: 59 rows (criteria met on their own, of 59 rows: every premise sourced 0, objections and replies 27, calibrated against a published result 24); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

The abortion debate, now in the repository [tollens-debates](https://github.com/marcodelpin/tollens-debates), is a case study. This domain formalizes famous,
long-established arguments whose FORMAL verdict has already been published, and checks that Lean
reproduces it: agreement is evidence that the method (embedding, verdict vocabulary, snippet plus
negative control) is sound; a disagreement would point at a defect in the method or in the source.
As everywhere in this repository, a verdict says what FOLLOWS from which premises, never whether a
premise or a conclusion is true.

A0033-A0035 (Aquinas's Prima via and Tertia via, Hume's objections) are different: no machine-checked
formalization of the First or Third Way was found, so they are NEW formal work, not calibration;
the "published verdict" column there reports the INFORMAL verdict of the literature (see the
search below the table).

A0036-A0040 are mixed. A0036 is calibration: the lying-promise maxim has a published machine-checked
verdict (Singh 2022, Isabelle/HOL), and Lean reaches the same verdict from an independent encoding that
drops one of Singh's conditions (encoding note below): the agreement is on the outcome, not on the
derivation; for A0037
and A0038 Singh's paper treats the same cases, and the comparison is reported row by row. For A0039
and A0040 (Descartes, Meditation V; Kant's objection) the search of 2026-12-07 found no
machine-checked formalization; Lean 4 files published since 15 December 2026 are compared in the
notes. The "published verdict" is the informal one of the Stanford Encyclopedia of Philosophy.

A0041-A0042 (Spinoza, Ethics I; Leibniz's objection to P5) can be compared with machine-checked
and automated work: a Coq verification of Jarrett's 1978 formalization (P1-P11), a Prover9
study of P11 (Horner 2019) and two Lean 4 formalizations of Part I (2026). They agree with
ours where they overlap: P11 needs a premise that a God is possible or conceivable, P5 needs
more than Spinoza states (see the notes below the table).

A0043-A0046 (Leibniz's best of all possible worlds; Mackie's logical problem of evil; Plantinga's
free will defense; Voltaire's and Hume's objection to Leibniz) are new formal work: no
machine-checked formalization of any of them was found, only pen-and-paper formal systems (see
the notes). The "published verdict" column reports the informal verdicts of the literature; in
the case of Mackie and Plantinga that verdict is itself about consistency, and Mackie conceded
in 1982 that the problem of evil does not show the central doctrines of theism to be logically
inconsistent (as quoted by the Internet Encyclopedia of Philosophy).

A0047-A0052 (Paley's design argument read as a deduction and as an inference to the best explanation,
with Darwin's natural selection as a rival; Hume's objections; Pascal's wager, the many-gods
objection and Hajek's mixed strategies) are new formal work: no machine-checked formalization of
either argument was found (see the notes). For A0047-A0051 the "published verdict" column reports the
informal verdicts of the literature. A0052 is closer to calibration: Hajek (2003) published a
verdict on the wager's form, "invalid" once mixed strategies count as acts, and Lean reproduces its
key step in the extended arithmetic Hajek and the SEP use.

A0053-A0056 (Descartes's cogito read as an inference; Lichtenberg's "es denkt"; Kant's first
paralogism; Hintikka's performative reading) are mixed. A0053 is close to calibration: Hintikka
(1962) published the verdict that "B(a) -> (Ex)(x = a)" is provable only because the usual logic
presupposes that every singular term denotes, and that without that presupposition "this we cannot
do"; Lean reproduces both halves. A0054-A0056 were written independently of any other formalization.
The search of 2026-12-07 found none; one of the step from a thought to a thinker already existed
(formal-logos, since 27 October 2026) and gives the same verdicts as A0054 (see the notes); the
"published verdict" column reports the informal verdicts of the texts and of the literature.

A0057-A0061 (Hegel: the empty formalism objection to Kant's moral law, contradiction; Nietzsche: the
eternal recurrence and Simmel's counterexample, the genealogy and the genetic fallacy,
perspectivism and self-refutation) need a caveat first. Most of Hegel and Nietzsche is not written
as premise-conclusion arguments. Only claims that the secondary literature itself reconstructs as
arguments are formalized, in the shape that literature gives them (the reconstruction is named in
each row); that is an interpretive choice, and other readings exist, some of which deny that the
text argues at all (they are named in the notes). A0058 reproduces a published countermodel (LP,
SEP "Paraconsistent Logic"); A0059 agrees with a machine-checked Lean 4 and Mathlib formalization
of the same two verdicts, found in the search; A0057, A0060 and A0061 are new formal work.

A0062-A0065 (foundations: Frege's Basic Law V and Russell's paradox, the typed reading and Frege's
own amendment V'; Hilbert and Brouwer on the excluded middle) are mostly calibration. The
inconsistency of Basic Law V is textbook, and its core, "no injective map from the sets on a type
to the type", is a theorem of Lean's Mathlib (`Function.cantor_injective`); Russell's paradox for
sets is `ru` in Metamath's set.mm. That V' has no model with two objects was published by Quine
(1955) and Cook (2019) (SEP "Russell's Paradox", supplement); A0063 reproduces it for two objects and
for every domain with an injective map that moves every object, not for every domain with two or
more objects. A Kripke countermodel to the excluded middle is machine-checked in Lean 3 (Bentzen,
Chen and Guo); A0065 reproduces it and extends it to double negation elimination. The verdicts say
what each set of rules derives; they do not say which logic to accept.

A0066-A0069 (divine foreknowledge and free will: Erasmus's De libero arbitrio, 1524, and Luther's De
servo arbitrio, 1525, with Boethius and Ockham; Plato's Euthyphro and the third way of Adams and
Alston) are calibration. A Lean 4 file (REL_05 of the SituationistAI "philosophy" repository)
proves that the fatalist argument is valid under a premise holding God's knowledge fixed across the
agent's alternatives, and that this premise is false when the agent can take either of two options;
A0066 and A0067 reach both verdicts from an independent encoding. Lean 4 modules of M. Brantner's
"formal-logos" prove that the dilemma's coverage needs extra premises and that goodness identical
to God's nature gives neither horn; A0068 and A0069 agree. New formal work: the scope fallacy
("necessity of the consequence" does not give "necessity of the consequent", Core) and
Socrates' own argument at Euthyphro 10a-11b. Mapping Erasmus and Luther to premises is an
interpretation, quoted from their texts. The verdicts say what follows from which premises; they
do not say who is right.

A0070-A0073 (the argument from contingency in the BBC debate of 1948, Copleston against Russell;
the Leibniz-Clarke correspondence of 1715-1716 on absolute space, and Black's two spheres of
1952) are calibration where a machine-checked counterpart was found and new formal work
elsewhere. Lean 4 modules of M. Brantner's "formal-logos" prove that coverage of the
contingent beings by a whole with an actual cause outside its parts gives a necessary cause
(A0070 agrees), that no translation-covariant selector of absolute positions exists in a
one-dimensional profile while Clarke's volitional reason is not refuted (A0072 agrees, with the
contrastive principle of sufficient reason in place of covariance), and give a "Black-style"
model in which the identity of indiscernibles fails (A0073 agrees). New formal work: Russell's
replies (A0071), the PII form of the shift argument and Clarke's model. The identity of
indiscernibles is a Core concept (`Proofs/Core/Indiscernibles.lean`). The verdicts say what
follows from which premises; they do not say who is right.

A0074-A0078 (the trolley problem, Foot 1967 against Thomson 1976, 1985 and 2008; Searle's Chinese
room of 1980 with the systems, virtual mind and robot replies; Turing's imitation game of 1950
read as a sufficient criterion, against the room) are calibration where machine-checked
counterparts were found: Lean 4 modules of formal-logos derive the common trolley verdicts from
double effect, exclude act consequentialism by the footbridge verdict and no-killing deontology by
the switch verdict, and split double effect from redirection on the loop (A0074-A0075 agree); ZTL
proves the counting and doing principles an inconsistent pair on the switch (A0075 agrees); an
automated deontic event calculus (Govindarajulu and Bringsjord 2017, not Lean) permits the switch
and forbids the push (A0074 agrees); formal-logos's Chinese room module refutes program
functionalism by the room, with the man as bearer or with internalization and inheritance, and
models the systems reply with inheritance false (A0076-A0077 agree). New formal work: Searle's
syllogism of 1984, his answer to the robot reply and the robot reply's model, Thomson's 1985 and
2008 premise sets, and all of A0078. Turing and Searle never debated (Turing died in 1954); A0078
pairs Turing's criterion with the argument written against it. "Sufficient condition" is a Core
concept (`Proofs/Core/Sufficiency.lean`). The verdicts say what follows from which premises;
they do not say who is right, or whether any machine or language model thinks.

A0079-A0086 (Wittgenstein) come with a caveat of their own: Wittgenstein rarely writes
premise-conclusion arguments, and the later work says it advances no theses. Only reconstructions
the secondary literature itself gives are formalized, each is cited, and each is an interpretive
choice. A0079-A0080: the Tractatus by its own criterion of sense (4.003, 4.06, 4.12, 6.53, 6.54) is
self-refuting if its propositions are claimed as truths (the Preface calls their truth
"unassailable and definitive"), consistent on the resolute reading of Diamond and Conant, where
they are elucidations recognized as nonsense, and on the traditional reading as long as what they
"show" is not called true in the book's own sense; the self-application pattern is the one of
Nietzsche's perspectivism (A0061) and is now a Core concept (`Proofs/Core/SelfApplication.lean`).
A0081-A0082: the 1939 lectures (students' notes, ed. Diamond 1976; Turing attended), reconstructed by
Berg Matthiasson (2020) and Vanrie (2024): classical explosion and C. I. Lewis's derivation are
VALID, and an explosive calculus with a hidden contradiction derives a falsehood about the
bridge; in Priest's LP, now in `Proofs/Core/Paraconsistent.lean` and shared with Hegel (A0058), a
contradiction holds without trivial consequences and disjunctive syllogism, the step Lewis's
derivation needs, fails. A0083-A0084: Kripke's plus and quus (1982): every finite record of past use
that fits a function fits two functions that differ beyond it (VALID, proved for every record that
fits some function; a record giving two answers to the same question fits none), and the sceptical
conclusion "no fact fixes what I mean" needs the premise that meaning reduces to that record; a
primitive meaning fact and a total disposition each give a consistent model without it. Whether
the argument is Wittgenstein's is disputed. A0085-A0086: the private language argument on the
reading the SEP calls Orthodox (a rule needs a check independent of the impression of following
it; a private diary has none) is VALID, as is its PI 202 form; the Cartesian reply (infallible
first-person access, as in the cogito, A0053) rejects the first premise and has a model. Prior
machine-checked work was found and is compared in the notes: formal-logos (Lean 4) has the
interpretation regress of PI 198-201, a correctness-criterion profile prompted by PI 258 and 265,
and a self-application schema with a verificationist instance; a Lean 4 formalization of the
Tractatus classifies 6.53-6.54 as outside its scope. No divergence; the eight rows are new formal
work.

Re-check: `bash verify.sh` (first table, "Classic arguments"). Theorems:
`Proofs/Classics/GoedelOntological.lean`, `Proofs/Classics/Condorcet.lean`,
`Proofs/Classics/Anselm.lean`, `Proofs/Classics/Aquinas.lean`, `Proofs/Classics/Kant.lean`,
`Proofs/Classics/Descartes.lean`, `Proofs/Classics/Spinoza.lean`, `Proofs/Classics/Evil.lean`,
`Proofs/Classics/Paley.lean`, `Proofs/Classics/Pascal.lean`, `Proofs/Classics/Cogito.lean`,
`Proofs/Classics/Hegel.lean`, `Proofs/Classics/Nietzsche.lean`,
`Proofs/Classics/Frege.lean`, `Proofs/Classics/Intuitionism.lean`,
`Proofs/Classics/Foreknowledge.lean`, `Proofs/Classics/Euthyphro.lean`,
`Proofs/Classics/Contingency.lean`, `Proofs/Classics/LeibnizClarke.lean`,
`Proofs/Classics/Trolley.lean`, `Proofs/Classics/ChineseRoom.lean`, `Proofs/Classics/Turing.lean`,
`Proofs/Classics/Wittgenstein.lean`.

What already exists for A0028 and A0029: C. Benzmueller published a Lean 4 port of the Isabelle/HOL
dataset of Benzmueller and Scott on Goedel's argument and Scott's variant ("Goedel's and Scott's
Variants of the Ontological Argument in Lean 4 and TPTP THF", arXiv:2609.26806, v1 14 September
2026, v3 1 October 2026, https://arxiv.org/abs/2609.26806); its abstract reports, among other
results, that Scott's necessary existence and modal collapse need only a symmetric frame (KB).
`GoedelOntological.lean` is an INDEPENDENT reproduction, written from the axioms published in
ECAI 2014 and IJCAI 2016, not from that port. A0028 and A0029 reproduce results published in 2014 and
2016 and add no new result on the argument; their countermodels are proved in Lean
(`G1_needs_symmetry`, `G3_needs_A5`). Later work goes further: C. Benzmueller, arXiv:2609.36279 (2026,
https://arxiv.org/abs/2609.36279), on what proofs made in this embedding establish; B. Lindheim, "A
certified map of variants of Goedel's ontological argument" (19 October 2026,
https://github.com/kodakodapa/autoresearch-findings), which goes through every subset of the axioms of
each variant over nine frame classes, with Lean proofs and finite countermodels; C. Muehlenbeck and C.
Benzmueller on modal collapse in the variants (Logic and Logical Philosophy, 2026,
https://doi.org/10.12775/LLP.2026.007), cited here from the reference list of arXiv:2609.36279, not read.

| id | argument | our verdict (Lean) | published verdict | agree | source |
|---|---|---|---|---|---|
| A0028 (was K1) | Goedel's ontological argument, Scott's variant (A1-A5, D1-D3 with Scott's essence) | G1 VALID in logic KB: necessarily, a God-like being exists (`G1_necessary_existence`); not valid in K (`G1_needs_symmetry`, a 2-world countermodel). G2 CONSISTENT: a model (`G2_scott_model`). G4 VALID in KB: modal collapse, every true proposition is necessary (`G4_modal_collapse`) | T3 proved, "logic KB is sufficient", "for K a countermodel is reported"; "the axioms and definitions from Fig. 1 are consistent"; modal collapse entailed (Sobel 1987) | yes | Benzmueller and Woltzenlogel Paleo, ECAI 2014, Fig. 1 and Sec. 4 findings 1, 3, 6, https://page.mi.fu-berlin.de/cbenzmueller/papers/C40.pdf (doi:10.3233/978-1-61499-419-0-93); IJCAI 2016 Sec. 2 for Sobel 1987; Sobel 2004, Logic and Theism, ch. IV sec. 6 |
| A0029 (was K2) | Goedel's ontological argument, Goedel's original definition of essence (no conjunct "phi(x)") | G3 INCONSISTENT already in logic K: A1a, A2, A5 with Goedel's essence imply False (`G3_goedel_original_inconsistent`); without A5 the rest has a model (`G3_needs_A5`) | inconsistent; verified in HOML K via the Empty Essence Lemma | yes | Benzmueller and Woltzenlogel Paleo, IJCAI 2016, Sec. 4, https://www.ijcai.org/Proceedings/16/Papers/137.pdf (first detected: ECAI 2014 finding 5, "seems inconsistent") |
| A0030 (was K3) | Condorcet's paradox: three coherent voters (A>B>C, B>C>A, C>A>B) | VALID: the pairwise majority is cyclic, A beats B, B beats C, C beats A (`condorcet_cycle`, by `decide`); no Condorcet winner | majority ordering may cycle even when every voter submits a ranking (same profile) | yes | Condorcet 1785, Essai sur l'application de l'analyse a la probabilite des decisions rendues a la pluralite des voix, as presented in Stanford Encyclopedia of Philosophy, "Voting Methods", Sec. 3.1, https://plato.stanford.edu/entries/voting-methods/ |
| A0031 (was K4) | Anselm's argument, Proslogion II, read with a definite description "that than which none greater can be conceived" in a negative free logic (Oppenheimer-Zalta) | VALID with the 1991 premises: description logic, Premise 1, Premise 2, connectedness (`anselm_valid_OZ1991`). Simplified version (Premise 2 alone): VALID only with "greater than" ATOMIC (`anselm_valid_simplified`); without it a countermodel (`anselm_simplified_needs_G_atomic`); with it Premise 2 is equivalent to the conclusion (`anselm_premise2_iff_conclusion`). Rushby's premises (P1, someone, reality_trumps, trichotomy): VALID (`anselm_valid_rushby`), P1 needed (`rushby_needs_P1`) | O&Z 1991: valid; O&Z 2011 (Prover9): valid from Premise 2 alone; Rushby 2013 (PVS): God_exists proved; Blumson 2017 (Isabelle): 1991 version verified, simplified version NOT verified (Nitpick countermodel) until "greater than" is declared atomic | yes with each, once the premise sets are aligned: O&Z 2011 and Blumson DISAGREE on the simplified version; the difference is the atomicity of "greater than", implicit in O&Z's first-order rendering, explicit in Blumson's and ours | https://mally.stanford.edu/Papers/ontological.pdf ; https://mally.stanford.edu/Papers/ontological-computational.pdf (Sec. 3.4) ; https://www.csl.sri.com/users/rushby/papers/ontological.pdf (Sec. 3-4) ; https://www.isa-afp.org/entries/AnselmGod.html (Sec. 4-5, 7) |
| A0032 (was K5) | Gaunilo's "perfect island": the same form with "island than which none greater can be conceived" | VALID form: the island follows from the parallel premises (`gaunilo_island_valid`, `gaunilo_island_simplified_valid`). The reply "greatness of islands has no maximum" (`NoMaximum`) makes Premise 1 false (`gaunilo_blocked_premise1`) and, with "greater" and "exists in reality" atomic, Premise 2 false (`gaunilo_blocked_premise2`); each premise of the reply is needed (`gaunilo_needs_no_maximum`, `gaunilo_premise2_needs_E_atomic`); the reply is consistent (`palm_trees_no_maximum`) | the parody does not fault the form; it is blocked by Premise 1 (Rushby 2013: "P1 is surely false for his interpretation"); Plantinga's reply: no intrinsic maximum for islands (SEP, Ontological Arguments, Sec. 11) | yes | https://www.csl.sri.com/users/rushby/papers/ontological.pdf (Sec. 4) ; https://plato.stanford.edu/entries/ontological-arguments/ (Sec. 11 Parodies) |
| A0033 (was K6) | Aquinas, Prima via (ST I q.2 a.3): whatever is moved is moved by another; no infinite regress of movers; something is moved; so a first mover, moved by no other | VALID with "no infinite regress" stated as well-foundedness of "moves" (`prima_via_valid`); with it, "moved by another" is not needed, it follows (`prima_via_by_another_follows`); without it a countermodel, an infinite chain n+1 moves n (`prima_via_needs_no_regress`); uniqueness NOT given: two first movers in a model (`prima_via_not_unique`) | no published machine-checked verdict found (NEW work); the text claims the conclusion from these premises; an Isabelle/HOL entry on the Second Way (AFP 2026) separates acyclicity from well-foundedness and gives premise-deletion countermodels for regress arguments of the same shape | n/a | https://www.corpusthomisticum.org/sth1002.html ; https://www.newadvent.org/summa/1002.htm ; https://www.isa-afp.org/entries/Thomistic_Causal_Arguments.html |
| A0034 (was K7) | Aquinas, Tertia via (ST I q.2 a.3): what can not-be at some time is not; so, if everything can not-be, at some time nothing was; then nothing would be now; so something necessary; no infinite regress of caused necessities; so something necessary of itself | the step "each thing at some time is not" -> "at some time nothing is" INVALID (quantifier shift; countermodel, two things and two times, `tertia_step_invalid`); VALID with three named premises, finitely many things, each with a beginning, a past in which any two moments have an earlier common one (`tertia_step_valid`), the first two each decisive (`tertia_step_needs_finitely_many`, `tertia_step_needs_began`); the whole argument VALID with these plus "nothing begins from nothing", "something exists now", "causes of necessity are necessary" and no regress (`tertia_via_valid`), the regress premise decisive (`tertia_second_half_needs_no_regress`) | the step is fallacious on the reading "each fails to exist at some time/world" (Rowe 1975, Plantinga 1967, Kenny 1969, as reported by SEP); Haldane: fallacious only on a temporal reading | yes (informal verdict); NEW formal work | https://plato.stanford.edu/entries/cosmological-argument/ (Sec. 5.2) ; https://www.corpusthomisticum.org/sth1002.html |
| A0035 (was K8) | Hume, Dialogues concerning Natural Religion, Part IX (Cleanthes): (a) an eternal succession needs no general cause; (b) the cause of the whole is explained by the causes of the parts; (c) why may not the material universe be the necessarily existent being | (a) CONSISTENT: an infinite chain, every member caused by another, no first member, not well-founded (`hume_infinite_chain_consistent`): targets `no_regress` of A0033 and A0034. (b) INVALID: "every part has a cause" does not give "the whole has a cause" (`hume_composition_invalid`): targets the support for the regress premise, not the validity of A0033/A0034. (c) CONSISTENT: a model of every premise of `tertia_via_valid` whose only necessary being is read as the material world (`hume_material_world_consistent`): targets the final identification "this everyone calls God", which needs a further premise | Hume's own claims; SEP Sec. 5.2 (Russell, Rundle: the universe or matter-energy as the necessary being) and Sec. 5.3 (Hume's twenty particles; Rowe's reply, the Hume-Edwards principle) | yes (informal verdict); NEW formal work | https://www.gutenberg.org/ebooks/4583 (Part IX) ; https://plato.stanford.edu/entries/cosmological-argument/ (Sec. 5.2, 5.3) |
| A0036 (was K9) | Kant, Groundwork 4:421-422: Formula of Universal Law, practical contradiction reading (a maxim is prohibited if, universalized, it defeats its own purpose); the lying-promise maxim | VALID: with the Formula of Universal Law as a premise about "prohibited", "trust collapses" (where everyone in need promises falsely, no such promise is believed) and "the loan needs belief", the maxim is prohibited (`lying_promise_prohibited`); each premise decisive (`lying_promise_needs_ful`, `lying_promise_needs_trust_collapse`, `lying_promise_needs_loan_needs_belief`); the premises are consistent and the test separates the lying from the honest promise (`ful_model_lying_vs_honest`) | Singh 2022 (Isabelle/HOL, dyadic deontic logic, Korsgaard's practical contradiction reading): lying prohibited, from the "convention of trust" assumption and a goal that requires belief (Sec. 4.2, Fig. 1). Kant: the maxim "could never hold as a universal law of nature". Lindner and Bentzen 2018 reach "impermissible" for the false promise under the SECOND formulation (Formula of Humanity), in causal agency models checked by a Python model checker | outcome only (Singh): same verdict, but Lean assumes "self-defeating, hence prohibited" for every maxim without Singh's well-formedness condition (Definition 5), which guards exactly that direction and without which Singh's system is inconsistent; same verdict, different formula (Lindner-Bentzen) | https://arxiv.org/abs/2207.10152 (Sec. 4.1-4.2) ; https://arxiv.org/abs/1801.03160 (Sec. 5.3) ; https://www.gutenberg.org/ebooks/5682 (4:421-422) |
| A0037 (was K10) | Constant (1797) against Kant: the murderer at the door asks where our friend is; "never lie" as a perfect duty and "protect the innocent" as a duty | INCONSISTENT: "never lie", "protect" and the case premise "the truth betrays" (any answer that is not a lie leaves the friend unsafe) imply False (`murderer_case_inconsistent`); each premise decisive, three CONSISTENT models: Kant 1797 keeps "never lie" and gives up "protect" (`kant_1797_model`), Constant restricts the duty of truth to those who have a right to it and lies (`constant_model`), Kant 8:427 questions the case premise, the friend may have left (`kant_uncertainty_model`) | Constant: the duty of truth binds only toward one who has a right to the truth; Kant 1797: truthfulness in unavoidable statements is a formal duty toward everyone, whatever the harm. Singh 2022 (Sec. 4.2, Fig. 3), following Korsgaard: lying to the murderer, described as lying to a liar, is PERMISSIBLE under the Formula of Universal Law | yes for the inconsistency and the trade-off, with each source on its own premises; for Singh, outcome only: Singh derives that the lie is PERMISSIBLE under the Formula of Universal Law; Lean derives no permissibility (its formula is used only in the direction "self-defeating, hence prohibited"): `constant_model` only shows that a lie is consistent with "protect" once "never lie" is dropped for this case | https://korpora.org/kant/aa08/425.html (8:425-427) ; https://arxiv.org/abs/2207.10152 (Sec. 4.2) |
| A0038 (was K11) | The maxim-description problem: the verdict of the universalization test depends on how the maxim is described | CONSISTENT, shown by a model (`maxim_description_changes_verdict`): the Formula of Universal Law holds, the two premises of the lying-promise row hold for the broad maxim, and John Doe's false promise falls under "when in need, promise falsely" and under "when in need and my name is John Doe, promise falsely"; the first is self-defeating, the second is not; the test is satisfied by the narrow description | Singh 2022, Sec. 4.1, note 3 ("tailoring objection", citing Kitcher 2003 and Wood 1999): "When my name is John Doe, I will lie to get some easy money" passes the test; declared a limitation | yes, informal only: Singh's note gives the John Doe maxim in prose, as an illustration of a limitation of the formalization, and states no formal result for this instance | https://arxiv.org/abs/2207.10152 (Sec. 4.1, note 3) |
| A0039 (was K12) | Descartes, Meditation V: existence cannot be separated from the essence of a supremely perfect being; so it exists | VALID with existence a predicate of objects of thought (which need not exist): "idea" (a supremely perfect being among the objects of thought) and "necessary existence is a perfection" give a necessarily existing supremely perfect being (`descartes_valid`); each premise decisive (`descartes_needs_idea`, `descartes_needs_ne_perfection`); premises consistent (`descartes_premises_consistent`) | "God has every perfection; independent existence is a perfection; (so) God exists": "the argument is valid" (SEP, Sec. 5); the premise is denied by those who deny that God exists, unless non-existent beings can have properties (Meinong) | yes (informal verdict); NEW formal work | https://www.gutenberg.org/ebooks/23306 (Meditatio V) ; https://plato.stanford.edu/entries/ontological-arguments/ (Sec. 5) |
| A0040 (was K13) | Kant, Critique of Pure Reason A592-602/B620-630: "being is evidently not a real predicate" | with existence as the quantifier (things of a world = things that exist there, no existence predicate), the definitional premise "the concept contains necessary existence" gives only the conditional "if a supremely perfect being exists, it exists necessarily" (`kant_conditional`, VALID); the unconditional conclusion INVALID (`kant_unconditional_invalid`, one world, one thing, nothing under the concept); K12's decisive premise restated here IS the conclusion (`kant_idea_is_the_conclusion`); an existence predicate adds nothing to a concept (`existence_adds_nothing`) | "By definition, God has every perfection; independent existence is a perfection; (so) God exists": "clearly invalid", the most that follows is "(by definition) God has independent existence" (SEP, Sec. 5); Kant: "if the existence of a Deity is posited", its predicates cannot be denied | yes (informal verdict); NEW formal work | https://www.gutenberg.org/ebooks/4280 (A592-602/B620-630) ; https://plato.stanford.edu/entries/ontological-arguments/ (Sec. 5) |
| A0041 (was K14) | Spinoza, Ethics I: P7 "existence belongs to the nature of substances", P11 (first proof) "God ... necessarily exists", P14 "besides God no substance can be granted or conceived" | VALID from named premises, with three premises not among Definitions 1-8 and Axioms 1-7: P7 (`spinoza_p7`) from Def. 3, Ax. 4, Def. 1 and `psr` "every thing has a cause, in itself or in another" (stated by Spinoza only later, 1P8 second scholium, item 3; P11 second proof); P11 (`spinoza_p11`) from P7's premises and `god_conceivable` "there is a God among the things conceived" (Ax. 7, cited by Spinoza, reported unused by Lean: it follows from the reading of Def. 1, `axiom7_follows`); P14 (`spinoza_p14`) from P5 and `has_attribute` "every substance has an attribute", without P7 (only that a God is conceived, not that it exists necessarily). P5 (`spinoza_p5`) needs `by_attributes` (with modes set aside, substances are told apart by attributes) and `whole_essence` (sharing one attribute is sharing all). Countermodels: `p7_needs_psr`, `p11_needs_god_conceivable`, `p14_needs_has_attribute`, `p14_needs_by_attributes`; premises consistent (`spinoza_premises_consistent`) | Jarrett 1978, verified in Coq (2015): P11 proved as "necessarily a God exists" with suppressed premises, among them "possibly a God exists"; Horner 2019 (Prover9): "God exists" cannot be derived from the definitions and axioms of Part I, it needs auxiliary assumptions; Leibniz 1678: the proof "supposes ... that God is a possible substance" | yes (P11 needs an existence or possibility premise); NEW formal work for P7 and P14 | https://www.gutenberg.org/ebooks/3800 (Part I) ; https://github.com/skbaek/Ethics (Coq, Jarrett's formalization) ; https://doi.org/10.1515/opphil-2019-0012 (Horner, abstract) ; https://archive.org/details/11320592bsb (Leibniz, pp. 142-145) |
| A0042 (was K15) | Leibniz on Ethics I P5: "two substances can be distinguished by their attributes and still have some attribute in common" (attributes c, d and d, e) | CONSISTENT: Leibniz's example is a model (`leibniz_model`): two substances told apart by their attributes, each with an attribute, sharing d; P5 fails. Variant: a God with every attribute and a substance with d only, P14 fails (`leibniz_p14_fails`). The premise that blocks both is `whole_essence`, "each attribute expresses the whole essence" (`whole_essence_blocks_leibniz`) | Bennett 1984 (as reported by Nakamura 2026): the proof of P5 "cannot yield more than the conclusion that two substances could not have all their attributes in common"; Nakamura 2026 (Lean 4): a four-element countermodel to P5 under a PSR-based reconstruction ("the Leibniz-Bennett objection") | yes; independent model | https://archive.org/details/11320592bsb (Gerhardt I, pp. 142-143) ; https://arxiv.org/abs/2605.02331 ; https://plato.stanford.edu/entries/spinoza/ (Sec. 2.1) |
| A0043 (was K16) | Leibniz, Theodicy (1710) par. 7-10 and Monadology par. 53-55: God, omnipotent, omniscient and wholly good, chooses the best of all possible worlds; the actual world is that world, evils included | VALID: from `god` (the three attributes), `creates_best` (such a being creates every best world), `one_actual` (only one world is actual, the one God creates) and `best_exists`, the actual world is a best world (`leibniz_actual_is_best`) and contains its evils (`leibniz_evils_in_best`); `best_exists` decisive: a countermodel with no maximum, n+1 better than n (`leibniz_needs_best_exists`); uniqueness of the best follows from the other premises (`leibniz_best_unique`); premises consistent (`leibniz_premises_consistent`). With Leibniz's stronger premise `not_worse` ("God does not create a world when a better one is possible", Theodicy 8) the existence of this world gives a best world (`leibniz_world_proves_best`) and "no best world" is INCONSISTENT with creation (`leibniz_no_best_inconsistent`) | the argument "assumes there is a best possible world, rather than an infinite series of ever better worlds (see Adams 1972)"; Leibniz: "if there were not the best (optimum) among all possible worlds, God would not have produced any" (SEP, Leibniz on the Problem of Evil, Sec. 3.1) | yes (informal verdict); NEW formal work | https://www.gutenberg.org/ebooks/17147 (Part I, par. 7-10) ; https://archive.org/details/monadologyotherp00gott (par. 53-55) ; https://plato.stanford.edu/entries/leibniz-evil/ (Sec. 3.1) |
| A0044 (was K17) | Mackie, "Evil and Omnipotence" (1955): "God is omnipotent; God is wholly good; and yet evil exists", with "a good thing always eliminates evil as far as it can" and "there are no limits to what an omnipotent thing can do" | INCONSISTENT: the triad (God made the actual world, which contains evil), `eliminates`, `no_limits` and `evil_free_possible` (a world without evil is possible, asserted by Mackie p. 209) imply False (`mackie_inconsistent`); each of the last three decisive, one model each (`mackie_needs_no_limits`, `mackie_needs_eliminates`, `mackie_needs_evil_free_possible`) | Mackie: "From these it follows that a good omnipotent thing eliminates evil completely, and then the propositions that a good omnipotent thing exists, and that evil exists, are incompatible"; Plantinga (1974, p. 17): to show the set implicitly contradictory the two additional premises must be necessary truths; he argues that (19) is not true as stated (pp. 18-22) | yes on the derivation; the premises are what is contested (A0045) | https://doi.org/10.1093/mind/LXIV.254.200 (pp. 200-201, 209-210) ; https://iep.utm.edu/evil-log/ (Sec. 2-4) |
| A0045 (was K18) | Plantinga, God, Freedom, and Evil (1974): the free will defense; "(35) it was not within God's power to create a world containing moral good but no moral evil", "(36) God created a world containing moral good" | CONSISTENT: a model with three worlds (no creatures; free creatures who sometimes go wrong; free creatures who always go right, possible but requiring God to cause free choices), God omnipotent in the restricted sense, wholly good (creates a best world among those He can create), evil existing (`plantinga_model`). It falsifies Mackie's `no_limits` read as "God can create every possible world" (`plantinga_falsifies_no_limits`) and Mackie's `eliminates` as stated (`plantinga_falsifies_eliminates`, the world without creatures has no evil); `eliminates` restricted to worlds with moral good holds (`plantinga_keeps_eliminates_with_moral_good`). Restricting `no_limits` alone leaves the set INCONSISTENT (`restricted_omnipotence_not_enough`) | Plantinga: (1) and (3) are consistent, shown by a possible state of affairs (pp. 24-26, 54-55); IEP: "As an attempt to rebut the logical problem of evil, it is strikingly successful"; Mackie 1982: the defense shows that the central doctrines of theism are not "logically inconsistent with one another" (as quoted by IEP) | yes (informal verdict); NEW formal work | https://archive.org/details/godfreedomevil0000unse (pp. 16-30, 48-55) ; https://iep.utm.edu/evil-log/ (Sec. 4-6) |
| A0046 (was K19) | Voltaire, Poem on the Lisbon Disaster (1756) and Candide (1759); Hume, Dialogues X-XI (Epicurus's questions): so much evil, so this is not the best possible world | INVALID: "the actual world contains evil" does not give "a better world is possible": countermodel, the only world without the evil is worse, as Leibniz claims in Theodicy 10 (`voltaire_step_invalid`). VALID with `comparison` (a possible world has less evil and the same other goods) and `less_evil_better` (such a world is better) (`voltaire_valid_with_comparison`), each decisive (`voltaire_needs_comparison`, `voltaire_needs_less_evil_better`). `comparison` and `less_evil_better` together with Leibniz's premises of A0043 are INCONSISTENT (`leibniz_voltaire_inconsistent`). The evidential (probabilistic) argument from evil (Rowe 1979) is outside the verdict vocabulary and not formalized | Leibniz denies the comparison: worlds without sin and suffering "would be very inferior to ours in goodness" (Theodicy 10); Voltaire asks "Think ye this universe had been the worse / Without this hellish gulf in Portugal?"; Hume's Philo allows that "pain or misery in man is compatible with infinite power and goodness in the Deity", "a mere possible compatibility is not sufficient" (Part X); SEP: incompatibility versus evidential formulations | yes (informal verdict); NEW formal work | https://archive.org/details/tolerationothere00volt (pp. 255-263) ; https://www.gutenberg.org/ebooks/19942 (ch. 1, 6) ; https://www.gutenberg.org/ebooks/4583 (Parts X-XI) ; https://plato.stanford.edu/entries/evil/ (Sec. 1.2, 3) |
| A0047 (was K20) | Paley, Natural Theology (1802) ch. 1-3: the watch "must have had a maker"; "contrivance must have had a contriver"; "every indication of contrivance ... which existed in the watch, exists in the works of nature", read as a deduction | VALID: `design_principle` (whatever shows adaptation of parts to an end has a designer) and `nature_adapted` give "nature has a designer" (`paley_deductive_valid`); both decisive: the watch alone does not carry the conclusion to nature, a countermodel with the watch designed and the adapted eye not (`paley_needs_design_principle`), and `paley_needs_nature_adapted` | Paley's argument "contains an informal statement" of a deductive schema whose second premise is "any phenomenon exhibiting such Rs must be a product of intentional design"; Darwinian accounts make that premise "look to simply be false" (SEP, Teleological Arguments, Sec. 2.2, 3) | yes (informal verdict); NEW formal work | https://archive.org/details/naturaltheologyo1802pale (ch. 1-3) ; https://plato.stanford.edu/entries/teleological-arguments/ (Sec. 2.2, 3) |
| A0048 (was K21) | Paley read as an inference to the best explanation (SEP Schema 3), with Darwin's natural selection (Origin of Species, 1859, ch. 4 and 6) as a rival explanation of adaptation | VALID with `design_beats_all` (design explains adaptation better than every other candidate) (`paley_ibe_valid`); with natural selection as a candidate that explains it at least as well, INVALID: countermodel, the rule and both "explains" premises hold, design is not accepted (`paley_ibe_darwin_countermodel`); with the rule read as "only if", such a rival blocks the acceptance of design (`darwin_undercuts_ibe`, VALID); the premises have a model before a rival is listed (`paley_ibe_premises_consistent`) | natural selection "could account for the existence of many (perhaps all) of the Rs which we find in biology", so design arguments resting on biological gaps "would be weakened--perhaps fatally"; but "undercutting and explaining away are not necessarily the same thing" (SEP, Sec. 3); Darwin: "if it could be demonstrated that any complex organ existed, which could not possibly have been formed by numerous, successive, slight modifications, my theory would absolutely break down" (ch. 6) | yes (informal verdict); NEW formal work | https://www.gutenberg.org/ebooks/1228 (ch. 4, 6) ; https://plato.stanford.edu/entries/teleological-arguments/ (Sec. 2.3, 3) |
| A0049 (was K22) | Hume, Dialogues concerning Natural Religion, Parts IV-V (Philo): "why may not several deities combine"; "the first rude essay of some infant deity"; "a mental world ... requires a cause as much, as does a material world" | CONSISTENT: the premises of A0047 with two distinct designers of nature (`hume_many_designers`) and with an imperfect designer (`hume_imperfect_designer`): uniqueness and perfection need further premises. With `mind_adapted` (the designer's mind shows adaptation, "a mind like the human") and `no_regress` (no infinite regress of designers, Core well-foundedness) the premises are INCONSISTENT (`hume_designer_regress_inconsistent`); without `no_regress` an infinite chain of designers is a model (`hume_designer_regress_model`) | Hume argued that "natural evils or apparently suboptimal designs might suggest e.g., an amateur designer or a committee of designers", that the evidence gives only "finite (although perhaps enormous) power and wisdom", and that "the designing agent would itself demand explanation" (SEP, Sec. 2.1.1) | yes (informal verdict); NEW formal work | https://www.gutenberg.org/ebooks/4583 (Parts IV-V) ; https://plato.stanford.edu/entries/teleological-arguments/ (Sec. 2.1.1) |
| A0050 (was K23) | Pascal, Pensees 233 (Brunschvicg) / 418 (Lafuma), "Infini rien": "there is here an infinity of an infinitely happy life to gain, a chance of gain against a finite number of chances of loss, and what you stake is finite" | VALID under the stated decision rule: with values in a type with an infinite top (`XVal`), `salvation` (infinite reward for wagering for an existing God), `finite_rest`, `positive` (any positive probability of God) and `meu_rule` (the act of strictly maximum expected value is required), wagering for God is required (`pascal_wager_valid`); its expected value is infinite whatever the other entries (`pascal_ev_for_infinite`); `positive` and `salvation` decisive, countermodels with probability 0 (`pascal_needs_positive_probability`) and with a finite reward (`pascal_needs_infinite_reward`) | "A number of authors who have been otherwise critical of the Wager have explicitly conceded that the Wager is valid" (Mackie 1982, Rescher 1985, Hacking 1972); Duff 1986 and Hajek 2003 argue it is invalid once mixed strategies are acts (SEP, Pascal's Wager, Sec. 4, 5.4) | yes with the first group, for the two pure acts; the second verdict is A0052 | https://www.gutenberg.org/ebooks/18269 (no. 233) ; https://www.penseesdepascal.fr/General/Infini.php (Laf. 418) ; https://plato.stanford.edu/entries/pascal-wager/ (Sec. 4, 5.4) |
| A0051 (was K24) | The many-gods objection: Diderot, "Un iman en peut dire tout autant que Pascal"; two incompatible religions, each promising an infinite reward to its believers | with positive probability for both, both bets have infinite expected value (`many_gods_both_infinite`), no bet is strictly best (`many_gods_no_strict_best`), and the decision rule, as the only ground of a requirement, requires nothing (`many_gods_rule_selects_nothing`): the wager no longer selects a unique bet. A tie-breaking premise (bet on the more probable god) gives a unique answer (`many_gods_tiebreak_valid`, VALID with it) | "by parallel reasoning we can 'show' that rationality requires believing in various incompatible theistic hypotheses"; "there may be ties among the expected utilities--all infinite"; Schlesinger's tie-breaking principle "is not found in the Wager itself" (SEP, Sec. 5.1) | yes (informal verdict); NEW formal work | https://fr.wikisource.org/wiki/Pens%C3%A9es_philosophiques/Addition_aux_Pens%C3%A9es_philosophiques (LIX) ; https://plato.stanford.edu/entries/pascal-wager/ (Sec. 5.1) |
| A0052 (was K25) | Hajek, "Waging War on Pascal's Wager" (2003): mixed strategies, "you toss a fair coin, and wager for God if the coin lands heads" | VALID in the encoding: a strategy that wagers for God with any positive probability has infinite expected value (`hajek_mixed_infinite`), so wholehearted wagering is not strictly better than every mixed strategy (`hajek_wholehearted_not_favoured`); the decisive premises are the positive chance and the absorbing infinity of the arithmetic | Hajek: the coin-toss strategy's expectation "is infinite"; "Nothing in his argument favors wagering for God over all of these alternative strategies"; "the Wager is simply invalid" (Sec. 1, 3.1); SEP Sec. 5.4 | yes (published verdict, from an independent encoding) | https://doi.org/10.1215/00318108-112-1-27 (Sec. 3.1; open copy http://hdl.handle.net/1885/55737) ; https://plato.stanford.edu/entries/pascal-wager/ (Sec. 5.4) |
| A0053 (was K26) | Descartes, Discourse IV, "je pense, donc je suis"; Principles I.7 and I.10 ("in order to think it is necessary to be"), read as an inference | VALID in classical logic (`cogito_classical`), where "I exist" needs no premise at all (`cogito_classical_needs_no_thought`): the logic presupposes that the name "I" denotes. INVALID in a free logic: a non-denoting name of which "thinks" holds (`cogito_free_invalid`). VALID there with `whatever_thinks_exists` (Principles I.10) (`cogito_free_valid`); in the negative free logic of Core that premise is "thinks is atomic" (`cogito_negative_free`) | Hintikka 1962, Sec. 4: the provability of "B(a) -> (Ex)(x = a)" "does not depend on the attribute B at all" (Gassendi's "ambulo, ergo sum"); the usual logics rest on "existential presuppositions"; in a logic without them "this we cannot do" ("Hamlet did think a great many things; does it follow that he existed?") | yes (published verdict, from an independent encoding) | https://www.gutenberg.org/ebooks/13846 (IV) ; https://www.gutenberg.org/ebooks/4391 (I.7, I.10) ; https://doi.org/10.2307/2183678 (Sec. 4; reprint Doney, W. (ed.) (1967), Descartes: A Collection of Critical Essays, Anchor Books) |
| A0054 (was K27) | Lichtenberg: "Es denkt, sollte man sagen, so wie man sagt: es blitzt. Zu sagen cogito, ist schon zu viel, so bald man es durch Ich denke uebersetzt" | INVALID: from "thinking occurs" to "there is a thinker", countermodel with one thought and no subject (`lichtenberg_invalid`); VALID with `every_thought_has_thinker` (`lichtenberg_valid_with_thinker`); even with it, one subject of ALL thoughts does not follow: quantifier shift, Core (`lichtenberg_no_single_subject`) | "cogito" is already too much once translated as "I think" (Lichtenberg); Russell, echoing this objection to Descartes: "the word 'I' is really illegitimate" (1945, in SEP "Descartes' Epistemology", Sec. 4.1); on the one subject, which Lichtenberg's note does not mention, Russell 1912, ch. 2: the seeing of a colour "does not of itself involve that more or less permanent person whom we call 'I'" | yes (informal verdict); written independently, a Lean 4 file in formal-logos gives the same verdicts (see the notes) | https://archive.org/details/vermischteschrif02lichuoft (vol. 2, p. 96) ; https://plato.stanford.edu/entries/descartes-epistemology/ (Sec. 4.1) ; https://www.gutenberg.org/ebooks/5827 (ch. 2) |
| A0055 (was K28) | Kant, Critique of Pure Reason B410-411, the first paralogism (substantiality): "That which cannot be cogitated otherwise than as subject ... is therefore substance. A thinking being ... cannot be cogitated otherwise than as subject. Therefore it exists also as such, that is, as substance" | VALID if "subject" has one sense in both premises (`paralogism_univocal_valid`); INVALID with the real subject in the major and the logical subject of thought in the minor, countermodel (`paralogism_equivocation_invalid`); the two-sense FORM refuted by Core's `equivocation_invalid` (`paralogism_form_invalid`), the same theorem as N5; VALID only with the bridge "a logical subject is a real subject" (`paralogism_bridge_valid`) | "the conclusion is here arrived at by a Sophisma figurae dictionis"; "Thought is taken in the two premisses in two totally different senses" (Kant, B411 and note); through the "I" "nothing further is represented than a transcendental subject of the thoughts = X" (A346=B404, quoted in SEP, Sec. 4.4) | yes (Kant's own verdict, informal); NEW formal work | https://www.gutenberg.org/ebooks/4280 (B410-411) ; https://plato.stanford.edu/entries/kant-mind/ (Sec. 4.4) |
| A0056 (was K29) | Hintikka 1962, the performative reading: "I do not exist" is "existentially inconsistent" for its utterer; Meditation II, "ego sum, ego existo, quoties a me profertur ... necessario esse verum" | VALID: with `utterer_exists` (whoever utters in a context exists in it) "I do not exist" is false in every context in which it is uttered (`hintikka_self_defeating`); CONSISTENT: a context where nobody utters it and it is true (`hintikka_not_logically_false`), and a model with an actual utterance (`hintikka_premises_consistent`); INVALID from the performance to "the utterer is a substance", countermodel (`hintikka_not_substance`, see A0055) | the sentences "Descartes does not exist" and the like are "not inconsistent"; "None of them is false for logical reasons alone"; the inconsistency is "of performatory (performative) character" (Hintikka, Sec. 6); SEP: "the statement that 'I do not exist' is not logically incoherent" (Sec. 4.1) | yes (published informal verdict); NEW formal work | https://doi.org/10.2307/2183678 (Sec. 6) ; https://www.gutenberg.org/ebooks/23306 (Meditatio II) ; https://plato.stanford.edu/entries/descartes-epistemology/ (Sec. 4.1) |
| A0057 (was K30) | Hegel, Philosophy of Right par. 135 remark, the empty formalism objection: "The rule that there should be no private property contains of itself no contradiction ... Only if it is really fixed and assumed that private property and human life should exist and be respected, is it a contradiction to commit theft or murder"; reconstruction: Freyenhagen 2011, claim 3 ("false positives") | CONSISTENT: on the encoding of A0036, the maxim "act so that there is no private property" (`no_property_passes`) and theft described without the institution (`theft_passes_test`) are not self-defeating, so the test alone does not exclude them; VALID with the content premises `owning_needs_property` and `universal_theft_abolishes`, by K9's proof (`theft_prohibited_with_property`); model: the same act described with and without the institution gets two verdicts, as in A0038 (`theft_description_changes_verdict`) | "immoral acts could successfully pass the test"; "without the premise that property is a morally permissible institution and theft morally problematic", nothing contradicts the maxim (Freyenhagen 2011, Sec. I and II); Kantian reply reported there: the agent who uses an institution already accepts it | yes (published informal verdict); NEW formal work; interpretive caveat | https://archive.org/details/cu31924014578979 (par. 135, pp. 128-129) ; https://doi.org/10.1017/S0263523200000215 |
| A0058 (was K31) | Hegel, Science of Logic, Doctrine of Essence, Remark 3 on contradiction: "Alle Dinge sind an sich selbst widersprechend"; motion "der daseyende Widerspruch selbst"; Popper's objection from explosion and Priest's dialetheic reading | VALID: classical explosion, p and not p entail any q (`explosion_classical`, Core `inconsistent_entails`); in two values no contradiction is true (`bivalent_no_contradiction`); CONSISTENT: in LP, p = b and q = f make p and not p designated and q not (`lp_contradiction_without_explosion`), "p and not p" itself designated (`lp_contradiction_designated`); VALID: without the value b explosion returns (`lp_explodes_without_gluts`) | SEP "Paraconsistent Logic", Sec. 3.6: "In LP, ECQ is invalid. To see this, we assign b to p and f to q"; Priest: explosion follows "only if we presuppose that the law of non-contradiction is correct, which is just what Hegel denies" (SEP "Hegel's Dialectics", Sec. 4) | yes (published countermodel reproduced); dialetheic reading of Hegel contested (Wandschneider, Inoue, Duesing) | https://www.gutenberg.org/ebooks/6729 (Book II, ch. 2, C, Anm. 3) ; https://plato.stanford.edu/entries/logic-paraconsistent/ (Sec. 3.6) ; https://plato.stanford.edu/entries/hegel-dialectics/ (Sec. 4) |
| A0059 (was K32) | Nietzsche, the eternal recurrence as a cosmological argument (notes, The Will to Power par. 1066: "a calculable number of combinations ... every possible combination must once have been realised ... an infinite number of times"); Simmel's counterexample (1907): three wheels, the third at 1/pi of the first's speed | VALID: finitely many states, infinite time and a deterministic law give a recurring state (`recurrence`, by `pigeonhole`) and a series that repeats for ever (`recurrence_forever`); INVALID without finitely many states, an injective law on the natural numbers (`infinite_states_no_recurrence`); INVALID with finitely many ELEMENTS: Simmel's three wheels never return to the aligned configuration (`simmel_three_wheels`); INVALID that the present state returns, constant law on two states (`present_need_not_return`) | Simmel: "die Lage der drei Punkte ... kann in alle Ewigkeit nicht wiederkehren"; Kaufmann: "a very elegant refutation of Nietzsche's attempted proof"; Arrowood's Lean 4 formalization (Mathlib): `eventually_periodic` on a finite type, `infinite_needed` (`Nat.succ`), `reversible_needed` | yes (published informal verdict and a machine-checked formalization, from an independent encoding); interpretive caveat | https://www.gutenberg.org/ebooks/52915 (par. 1066) ; https://archive.org/details/schopenhauerundn00simm (pp. 250-251) ; https://github.com/drewarrowood/nietzsche-lean-eternal-return |
| A0060 (was K33) | Nietzsche, Genealogy of Morals, preface par. 6 ("a critique of moral values ... for this purpose a knowledge is necessary of the conditions and circumstances out of which these values grew"), and the objection to the step from the origin of a value to its invalidity, which is Nietzsche's own, against earlier historians of morality (Gay Science 345) | INVALID: from "originated from motive M" to "not valid", countermodel (`genealogy_invalid`); VALID with `origin_defeats_validity` (`genealogy_valid_with_bridge`), or with Leiter's two premises, origin as evidence of harmful effects and harm defeating value (`genealogy_valid_via_effects`); VALID to "unjustified" with a truth-tracking premise, Kail's reading (`genealogy_epistemic`); INVALID from "unjustified" to "not valid" (`debunked_may_be_valid`) | Nietzsche, of "the more subtle" of those historians: "they think that just by so doing they have criticised the morality itself"; "A morality could even have grown out of an error: but with this knowledge the problem of its worth would not even be touched" (Gay Science 345); for beliefs, the genetic fallacy is "to falsely suppose that there is a general entailment from a belief's origin to its truth-value" (Srinivasan 2019, Sec. 1, on Xenophanes' account of the Greek gods, not on the Genealogy) | yes (published informal verdict); NEW formal work; interpretive caveat | https://www.gutenberg.org/ebooks/52319 (preface 6) ; https://www.gutenberg.org/ebooks/52881 (par. 345) ; https://doi.org/10.1093/arisoc/aoz009 (https://ora.ox.ac.uk/objects/uuid:9c45952e-b00f-4da7-8059-3893116bf999) |
| A0061 (was K34) | Nietzsche, notes of 1886-87 (The Will to Power par. 481): "facts are precisely what is lacking, all that exists consists of interpretations"; the self-refutation objection | INCONSISTENT: every claim an interpretation, no interpretation true, and the thesis claimed true (`strong_perspectivism_inconsistent`); CONSISTENT without the claim to truth (`strong_without_truth_claim`); CONSISTENT: the weaker "no claim is true independently of a perspective", applied to itself, with the thesis true from a perspective (`weak_perspectivism_consistent`); INCONSISTENT if the weaker thesis is claimed true from every perspective (`weak_claimed_absolutely_inconsistent`) | "If it is supposed to be true that there is no truth, then there is apparently a truth after all" (Clark 1990, p. 3, the problem of self-reference); "Perspectivism is, of course, a perspectival truth, but this does not imply that any competing claim is also true" (Clark 1990, p. 158) | yes (published informal verdicts of both readings); NEW formal work; interpretive caveat | https://www.gutenberg.org/ebooks/52915 (par. 481) ; https://www.gutenberg.org/ebooks/4363 (par. 22) ; https://doi.org/10.1017/CBO9780511624728 (pp. 3, 151-158) |
| A0062 (was K35) | Frege, Grundgesetze I, Basic Law V for concepts: the extension of F is the extension of G if and only if the same objects fall under both; Russell's letter of 16 June 1902: "Let w be the predicate of being a predicate that cannot be predicated of itself ... there is no class (as a whole) of those classes which, as wholes, are not members of themselves" | INCONSISTENT: Basic Law V with extensions as objects of the same domain (`basic_law_V_inconsistent`, Frege's first derivation, Core `no_extension_map`); the half Vb alone (`law_Vb_inconsistent`); Russell's class from Vb by the Law of Extensions (`law_of_extensions`, `russell_class`); the predicate version with unrestricted comprehension (`russell_predicate`, Core `no_surjection`); CONSISTENT: Va alone, one object (`law_Va_alone_consistent`) | Frege's two derivations in the Appendix (SEP "Frege's Theorem", Sec. 2.5-2.6); Mathlib `Function.cantor_injective`: no injective `f : Set a -> a`; Metamath `ru` | yes (published verdict and machine-checked versions of its core, from an independent encoding) | https://plato.stanford.edu/entries/russell-paradox/ (Sec. 2.4) ; https://plato.stanford.edu/entries/frege-theorem/ (Sec. 2.4-2.6) ; Geach, P. and Black, M. (eds.) (1952), Translations from the Philosophical Writings of Gottlob Frege, Blackwell (pp. 234-244) |
| A0063 (was K36) | The repairs: a typed reading (extensions one level up, Russell 1903, Appendix B, and the theory of types) and Frege's way out, Appendix to Grundgesetze II: "The extension of one concept coincides with that of another when every object that falls under the first concept, except the extension of the first concept, falls under the second concept likewise" (V') | CONSISTENT: Basic Law V both ways with extensions in the type `A -> Prop` (`typed_law_V_consistent`); INCONSISTENT: any injective map back from concepts to objects (`collapse_types_inconsistent`, Core); VALID: after V' no object is a member of itself (`way_out_no_self_membership`); CONSISTENT: V' with one object (`way_out_one_object`); INCONSISTENT: the left-to-right half of V' with an injective map moving every object (`way_out_inconsistent_with_derangement`), hence with exactly two objects (`way_out_two_objects`) | (V') "is not satisfiable in a domain containing more than two elements", "satisfied in a domain of only one element", in Frege's system "satisfiable only by at most one element" (Cook 2019, as reported in SEP "Russell's Paradox", supplement); Quine 1955; Geach 1956 | yes for one and for two objects; the general case (every domain with two or more objects) not reproduced | https://plato.stanford.edu/entries/russell-paradox/supplement.html ; Geach, P. and Black, M. (eds.) (1952), Translations from the Philosophical Writings of Gottlob Frege, Blackwell (p. 243) |
| A0064 (was K37) | Hilbert, Die Grundlagen der Mathematik (1928): "Dieses Tertium non datur dem Mathematiker zu nehmen, waere etwa, wie wenn man dem Astronomen das Fernrohr oder dem Boxer den Gebrauch der Faeuste untersagen wollte" | VALID with the excluded middle: in Lean `lem_lean`, `dne_lean`, `exists_by_cases_lean` (axiom `Classical.choice`); in the object calculus NK the excluded middle is a rule (`nk_lem`) and double negation elimination is derivable (`nk_dne`); CONSISTENT: NK does not derive falsum, sound for the values zero and one (`nk_sound_bool`, `nk_consistent`) | intuitionistic logic is "classical logic without the Aristotelian law of excluded middle ... or the classical law of double negation elimination" (SEP "Intuitionistic Logic", Sec. 1) | yes (published informal verdict); NEW formal work for the calculus | https://archive.org/details/hilbert-1928-die-grundlagen-der-mathematik ; https://plato.stanford.edu/entries/logic-intuitionistic/ (Sec. 1) |
| A0065 (was K38) | Brouwer, "De onbetrouwbaarheid der logische principes" (1908), p. 157: "in oneindige systemen het principium tertii exclusi vooralsnog niet betrouwbaar is" ("in infinite systems the principium tertii exclusi is as yet not reliable", tr. van Atten and Sundholm); still, "one can never, in unjustified application, be blocked by a contradiction" | INVALID in NJ (intuitionistic natural deduction): the excluded middle (`nj_not_lem`), double negation elimination (`nj_not_dne`), the proof by cases of A0064 (`nj_not_by_cases`); countermodel: the three-element Heyting chain, the atom at half, NJ sound for it (`nj_sound`); VALID in NJ and in Lean with no axiom: "not not (p or not p)" (`nj_not_not_lem`, `not_not_em_lean`), existence by cases once Q is decided (`exists_of_decided_lean`) | "the Kripke model with K = {k, k', k''} ... with P true only at k', shows that both P or not P and not P or not not P are unprovable" (SEP "Intuitionistic Logic", Sec. 5.2); that the principle is "not valid" but not false, with the formula "not not (A or not A)", is van Atten's wording of Brouwer 1908 (SEP "The Development of Intuitionistic Logic", Sec. 2.4); Lean 3 `no_lem` (Bentzen, Chen, Guo) | yes (published verdict and a machine-checked countermodel, from an independent encoding) | https://arxiv.org/abs/1511.01113 ; https://plato.stanford.edu/entries/intuitionistic-logic-development/ (Sec. 2.4) ; https://plato.stanford.edu/entries/logic-intuitionistic/ (Sec. 5.2) ; https://github.com/bbentzen/ipl |
| A0066 (was K39) | The argument from divine foreknowledge: "God foreknows that I will do A; what God knows is necessarily true; so I necessarily do A; so I am not free"; Luther, De servo arbitrio (1525): "if God foreknew that Judas would be a traitor, Judas necessarily became a traitor" | INVALID with infallibility as the necessity of the consequence, Box (knew -> does): countermodel in S5 (`consequence_reading_invalid`, Core `consequence_not_consequent`); VALID with the necessity of the consequent (`consequent_reading_valid`), with God's knowledge immutable (`immutability_valid`, Luther) or with the Principle of the Necessity of the Past (`fixity_valid`), by the Transfer of Necessity (axiom K); VALID: with the Principle of Alternate Possibilities, not free (`theological_fatalism_valid`) | "there is a consensus that this argument or something close to it is valid" (SEP "Foreknowledge and Free Will", Sec. 1, Basic Argument, premises 1-10); Lean 4 REL_05 Proposition 3.1 (`fatalism_valid`) | yes (published informal verdict and a machine-checked version, from an independent encoding); the scope fallacy is new formal work | https://plato.stanford.edu/entries/free-will-foreknowledge/ (Sec. 1) ; https://archive.org/details/martinlutheronth00luthuoft (Part I Sect. X-XI, pp. 32-35; Part IV Sect. XVIII, pp. 283-284) ; https://github.com/SituationistAI/philosophy/blob/main/lean/Philosophy/REL/REL_05.lean |
| A0067 (was K40) | The replies: Erasmus, De libero arbitrio (1524): the scholastics "recipiunt necessitatem consequentiae, consequentis necessitatem rejiciunt", and "Quid si mutasset? Non fuisset falsa Dei praescientia"; Boethius, Consolation V, prose 6: "two necessities - one simple ... the other conditioned"; Ockham: the necessity of the past does not cover God's past beliefs | INVALID: conditioned necessity does not give simple necessity (`boethius_conditioned_not_simple`); CONSISTENT: foreknowledge, infallibility, omniscience and the ability to do otherwise (`foreknowledge_and_alternatives_consistent`), and there God's foreknowledge is not necessary (`foreknowledge_not_necessary_in_model`); INCONSISTENT: fixity, infallible foreknowledge and the ability to do otherwise (`fixity_inconsistent_with_alternatives`) | Ockham "rejected premise (2)" (SEP, Sec. 1 and 3.1); Lean 4 REL_05 Corollary 3.3 (`fatalist_premise_false`) and Proposition 3.5 (`consistent`) | yes (published informal verdicts and a machine-checked version, from an independent encoding) | https://www.gutenberg.org/ebooks/14328 (Book V, prose 6) ; https://archive.org/details/roterodamvs-erasmus-opera-omnia-1-10 (vol. IX, col. 1232) ; https://plato.stanford.edu/entries/free-will-foreknowledge/ (Sec. 1, 2.3, 3.1) |
| A0068 (was K41) | Plato, Euthyphro 10a: "whether the pious or holy is beloved by the gods because it is holy, or holy because it is beloved of the gods"; Socrates' argument 10a-11b; the modern dilemma: arbitrary foundations or a standard independent of God | INCONSISTENT: loved because holy, the god-loved not loved because god-loved, holy IDENTICAL to god-loved (`socrates_identity_inconsistent`); CONSISTENT with the two only coextensive (`socrates_coextension_consistent`); VALID: the dilemma given exhaustiveness (`euthyphro_dilemma_valid`); VALID: the will horn gives arbitrariness if the will could have chosen otherwise (`will_horn_arbitrary`) | "morality either rests on arbitrary foundations, or God is not the source of ethics and is subject to an external moral law" (IEP "Divine Command Theory", Sec. 3); formal-logos `hornsCoverFromDistinctness`: coverage needs extra premises | yes for the dilemma (published informal verdict and a machine-checked version); Socrates' argument is new formal work | https://www.gutenberg.org/ebooks/1642 ; https://iep.utm.edu/divine-command-theory/ (Sec. 3, 4.a) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Ethics/EuthyphroDilemma.lean |
| A0069 (was K42) | The third way: goodness grounded in God's nature, not in his will nor in an independent standard; God "acts according to his necessarily good character" (Alston 1990; Adams 1987, as reported in IEP, Sec. 4.c); the objection that arbitrariness returns for the nature | VALID: with goodness following the nature and the nature necessary, an act against the nature is good in no world (`nature_not_arbitrary`); CONSISTENT: the third way, exhaustiveness false, neither cost (`third_way_consistent`); VALID: if the nature could have been otherwise, arbitrariness returns (`relocated_arbitrariness`) | Alston: "it is no more arbitrary to invoke God as the supreme moral standard than it is to invoke some supreme moral principle" (IEP, Sec. 4.c); formal-logos `neitherHornFromIdentity` and the `contingentNature` model | yes (published informal verdicts and a machine-checked version, from an independent and coarser encoding) | https://iep.utm.edu/divine-command-theory/ (Sec. 4.c) ; https://plato.stanford.edu/entries/voluntarism-theological/ (Sec. 3.2) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Results/Ethics/Euthyphro/Solution.lean |
| A0070 (was K43) | Copleston, BBC debate with Russell (1948), "Leibniz's argument from 'Contingency'": "this reason, the totality of objects, must have a reason external to itself ... we must come to a being which contains within itself the reason for its own existence, that is to say, which cannot not-exist" | VALID, totality reading: `something_contingent`, `psr_whole` (if there are contingent beings, one being is the reason of all of them) and `no_self_reason` (no contingent being is its own reason) give a non-contingent being that is the reason of every contingent being (`copleston_valid`); VALID, chain reading: every being has a reason and no infinite regress of reasons by another (Core well-foundedness) give a being that is its own reason (`copleston_regress_valid`); INVALID without no regress, the chain n + 1 (`regress_without_end`); `psr_whole` decisive, a model in A0071 | SEP: steps 1-7 "attempt to establish the existence of a necessary (non-contingent) being", premise 2 "invokes a moderate version of the Principle of Sufficient Reason"; formal-logos (Lean 4) `necessaryCause`: coverage of the contingents and an actual cause outside the whole's parts give a necessary cause, "no whole-level cause is inferred from member-level causal laws" | yes (machine-checked, from an independent and coarser encoding) | https://archive.org/details/dli.ernet.53996 (pp. 133-141) ; https://plato.stanford.edu/entries/cosmological-argument/ (Sec. 5.1) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Results/Causality/ContingentTotalityCause/Solution.lean |
| A0071 (was K44) | Russell's replies: (a) "I should say that the universe is just there, and that's all"; "Every man who exists has a mother ... therefore the human race must have a mother, but obviously the human race hasn't a mother"; (b) "The word 'necessary' I should maintain, can only be applied significantly to propositions. And, in fact, only to such as are analytic" | (a) CONSISTENT: every contingent being has a reason in another, the totality has none, no being is non-contingent (`russell_just_there`): the reply rejects `psr_whole`; INVALID: the mother step, the quantifier shift of Core (`russell_mother_invalid`); INVALID: Copleston's rejoinder "it can't be necessary since each member is contingent", the step of the Tertia via, A0034 (`copleston_whole_contingent_invalid`). (b) VALID: if every combination of existing things is a possible world, every being is contingent (`russell_no_necessary_being`); INCONSISTENT: that space of worlds with the premises of A0070 (`russell_reading_inconsistent`); CONSISTENT: K43's premises with factual necessity (`copleston_factual_necessity`) | SEP: Russell "denies that the universe needs an explanation (premise 2)"; the move from the contingency of the parts to that of the universe "commits the Fallacy of Composition" (Russell), "an informal fallacy of content, not a formal fallacy"; Rowe 1975: every possible world could contain some contingent being; Smart 1955: "necessary" applies primarily to propositions; reply: "factual necessity" | yes (informal verdicts); NEW formal work | https://archive.org/details/dli.ernet.53996 (pp. 134-140) ; https://plato.stanford.edu/entries/cosmological-argument/ (Sec. 5.2, 5.5) |
| A0072 (was K45) | Leibniz, Third Paper sec. 5, Fourth Paper sec. 6 (1715-1716): with absolute space, "why every thing was not placed the quite contrary way, for instance, by changing East into West" would have no reason, the two states being "absolutely indiscernible"; Clarke, Second Reply sec. 1, Third Reply sec. 2 ("mere will, without any thing external to influence it, is alone that sufficient reason"), Fourth Reply secs. 5-6 ("Two things, by being exactly alike, do not cease to be two") | INCONSISTENT: `shift_preserves`, `absolute_space`, `created` and the contrastive `psr` (`shift_psr_inconsistent`); INCONSISTENT: `shift_preserves`, `absolute_space` and `pii` (`shift_pii_inconsistent`, Core `pii_fixes_preserving_map`): absolute space, the PSR and the PII together are inconsistent, by two independent proofs; CONSISTENT: Clarke's model, absolute space and choice by mere will, the contrastive PSR and the PII false (`clarke_model`); CONSISTENT: relational space with the PSR and the PII (`relational_model`), so `absolute_space` is decisive | SEP: "the supposition of absolute space thus leads to a violation of the PSR" and "leads to a violation of the PII"; formal-logos (Lean 4): no deterministic selector of absolute configurations from relative data is covariant under all translations, a theorem that "does not refute Clarke or prove relationalism from PSR alone" | yes (published informal verdict; machine-checked analogue with covariance in place of the PSR, from an independent encoding); the PII form and Clarke's model are NEW formal work | https://archive.org/details/acollectionpape00leibgoog (pp. 37-39, 57-59, 73) ; https://plato.stanford.edu/entries/leibniz-physics/ (Sec. 5.1) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Results/Space/TranslationBoundary/Solution.lean |
| A0073 (was K46) | Black, "The Identity of Indiscernibles" (Mind, 1952): "a universe where there are only two iron spheres, at a certain distance from each other, having the same diameter as each other, the same colour as each other, the same temperature as each other" (SEP's summary) | CONSISTENT: two distinct spheres sharing every quality of the family, the relational "at that distance from a sphere" included, so the PII for those qualities fails (`black_spheres`, Core `twins_refute_pii`); CONSISTENT: the spheres are weakly discernible (`black_weakly_discernible`); VALID: with "being identical to x" counted as a quality the PII holds for logical reasons alone (`black_with_identity_qualities`, Core `pii_with_identity_trivial`) | SEP: "Black's spheres constitute a counterexample to both (PIIa) and (PIIb)", "the most influential argument against the Identity of Indiscernibles"; critics deny that such a world is possible (Hacking 1975); formal-logos (Lean 4): a "Black-style" finite model in which identity of real indiscernibles fails | yes (published verdict, machine-checked model, from an independent encoding) | https://plato.stanford.edu/entries/identity-indiscernible/ (Sec. 1, 3) ; https://doi.org/10.1093/mind/LXI.242.153 ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Causality/PureIndiscernibility.lean |
| A0074 (was K47) | Foot, "The Problem of Abortion and the Doctrine of the Double Effect" (Oxford Review 5, 1967): the driver of a runaway trolley may turn it from five onto one, the surgeon may not kill one for five; Foot's explanation: "the negative duty to refrain from causing injury is stricter than the positive duty to provide aid", Thomson's thesis "(I) Killing one is worse than letting five die" (Thomson 1985, p. 1396); with Thomson's switch and footbridge cases | VALID: `dde_means` and `dde_side` (double effect) give switch permissible, footbridge forbidden (`dde_common_verdicts`); VALID: `negative_duty` and `fewer_harm` give driver permissible, transplant forbidden (`foot_driver_and_transplant`); INCONSISTENT: `numbers` with the footbridge verdict (`numbers_footbridge_inconsistent`); INCONSISTENT: `dde_means` with `numbers` on the footbridge facts (`dde_numbers_inconsistent`); CONSISTENT: double effect, the tie-break and the four verdicts (`common_verdicts_model`) | SEP: "the difference in permissibility might seem to depend on whether the death of that person is a means to saving the five or a side effect"; formal-logos (Lean 4): double effect governs the common triad, the footbridge verdict excludes act consequentialism; Govindarajulu and Bringsjord 2017 (automated): switch yes, push no | yes (machine-checked, from independent encodings) | https://openyls.law.yale.edu/handle/20.500.13051/16338 (pp. 1395-1396) ; https://plato.stanford.edu/entries/double-effect/ (Sec. 2, 4.5) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Ethics/Trolley.lean |
| A0075 (was K48) | Thomson, "Killing, Letting Die, and the Trolley Problem" (Monist 59, 1976), "The Trolley Problem" (Yale Law Journal 94, 1985): the bystander at the switch "kills one" or "lets five die", yet "may intervene", so "there is serious trouble for Mrs. Foot's thesis (I)" (p. 1397); the loop variant, where the agent "needs the one" and "may proceed" (pp. 1402-1403); Fat Man (p. 1409); "Turning the Trolley" (Philosophy and Public Affairs 36, 2008): the bystander may not turn the trolley | INCONSISTENT: `negative_duty` with `switch_permissible` (`bystander_refutes_thesis_one`); INCONSISTENT: `negative_duty` with `numbers` (`doing_numbers_inconsistent`); INCONSISTENT: `dde_means` with `loop_permissible` (`loop_refutes_means_ban`); VALID: `redirect` and `no_infringing` give switch and loop permissible, footbridge forbidden (`thomson_1985_verdicts`); VALID: `no_imposing` forbids switch and push (`thomson_2008_switch_forbidden`); CONSISTENT: the 2008 premise set with switch forbidden (`thomson_2008_model`) | SEP (doing and allowing): the bystander "undermines Foot's claim that the difference between doing and allowing explains our intuitions"; Thomson 2008 "changed her mind"; SEP (double effect): McIntyre 2001 rejects that double effect explains the switch; formal-logos: no-killing excluded by the switch verdict, on the loop double effect (causal reading) forbids and redirection permits; ZTL: `bridges_refuted_pair` | yes (machine-checked, from independent encodings); the 2008 premise set is NEW formal work | https://openyls.law.yale.edu/handle/20.500.13051/16338 (pp. 1397-1409) ; https://plato.stanford.edu/entries/doing-allowing/ (Sec. 3) ; https://doi.org/10.1111/j.1088-4963.2008.00144.x ; https://pmc.ncbi.nlm.nih.gov/articles/PMC9232450/ |
| A0076 (was K49) | Searle, "Minds, brains, and programs" (Behavioral and Brain Sciences 3, 1980, pp. 417-457): "I have inputs and outputs that are indistinguishable from those of the native Chinese speaker ... but I still understand nothing" (p. 418); the syllogism of Minds, Brains and Science (1984, ch. 2): "Syntax is not sufficient for semantics", programs "entirely defined by their formal, or syntactical, structure", "Minds have mental contents", so "No computer program by itself is sufficient to give a system a mind"; answers to the systems reply (p. 419) and the robot reply (p. 420) | VALID: `programs_formal`, `minds_semantic`, `syntax_not_semantics` give "running the program is not sufficient for a mind" (`searle_syllogism`, Core `sufficient_trans`); INCONSISTENT: `strong_ai`, `room_runs`, `room_verdict` (`strong_ai_room_inconsistent`); INCONSISTENT: strong AI with the internalized system and `inherit` (`searle_internalized_inconsistent`); VALID: the robot room refutes the program with a robot body as sufficient, and so the program alone (`searle_robot_room`, Core `insufficient_weaken`) | SEP: the narrow argument as a reductio, "Therefore Strong AI is false"; the three-premise argument of 1984; formal-logos (Lean 4): the room refutes program functionalism with bearer identification, or with internalization and inheritance | yes (machine-checked for the room and internalization, from an independent encoding); the syllogism and the robot room are NEW formal work | https://doi.org/10.1017/S0140525X00005756 (pp. 417-420) ; Searle, J. (1984), Minds, Brains and Science, Harvard University Press (ch. 2) ; https://plato.stanford.edu/entries/chinese-room/ (Sec. 3, 5.1) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Alternatives/ChineseRoom.lean |
| A0077 (was K50) | The replies: the systems reply ("understanding is not being ascribed to the mere individual; rather it is being ascribed to this whole system", Searle 1980, p. 419), Dennett ("Searle has confused different levels of explanation (and attribution). I understand English; my brain doesn't", BBS 3, 1980, p. 429), Hofstadter (BBS 3, p. 433); the virtual mind reply (Cole 1991, SEP); the robot reply (p. 420; Dennett, Boden, Fodor, Harnad, SEP) | CONSISTENT: strong AI and the room verdict with the man not the subject that runs the program; `syntax_not_semantics` fails there (`systems_reply_model`); CONSISTENT: strong AI, internalization and the room verdict with `inherit` false (`virtual_mind_model`); CONSISTENT: all three premises of the syllogism and its conclusion, the room verdict, and the program with causal grounding sufficient; only `robot_verdict` fails (`robot_reply_model`) | SEP: the systems reply holds that "while the man running the program does not understand Chinese, the system as a whole does"; the robot reply "can agree with Searle that syntax and internal connections in isolation from the world are insufficient for semantics"; formal-logos: a joint model of the systems reply with internalization true and inheritance and bearer identification false | yes (machine-checked for the systems reply, from an independent encoding); the robot reply's model is NEW formal work | https://doi.org/10.1017/S0140525X00005756 (pp. 419-420, 428-430, 433-434) ; https://plato.stanford.edu/entries/chinese-room/ (Sec. 4.1, 4.1.1, 4.2) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Results/Alternatives/ChineseRoom/Solution.lean |
| A0078 (was K51) | Turing, "Computing Machinery and Intelligence" (Mind 59, 1950): "Can machines think?" replaced by whether a machine "can be made to play satisfactorily the part of A in the imitation game" (p. 442); replies to Jefferson's argument from consciousness ("It is in fact the solipsist point of view", p. 446) and to Lady Lovelace's objection ("the growth of the seed planted in him by teaching", p. 450); Searle 1980 against "the adequacy of the Turing test" (p. 419); not a historical exchange | INCONSISTENT: `criterion` (passing sufficient for thinking), `thinking_needs_understanding`, `room_passes`, `room_verdict` (`turing_room_inconsistent`); CONSISTENT: Turing's side, the room understands (`turing_model`); CONSISTENT: Searle's side, the criterion fails (`searle_model`); CONSISTENT: the criterion on the nomic reading with the room (`nomic_reading_model`); VALID: Jefferson's standard leads to solipsism (`jefferson_solipsism`); VALID: Lovelace's premise applies to people taught (`lovelace_parity`) | SEP (Turing test): the room is an objection to the test only on the reading that it gives "logically sufficient conditions", since "it may be that it is not nomically possible to provide any 'hand simulation' of intelligence"; no machine-checked formalization found | yes (published informal verdict); NEW formal work | https://doi.org/10.1093/mind/LIX.236.433 (pp. 442, 446, 450) ; https://doi.org/10.1093/mind/LIX.236.433 ; https://plato.stanford.edu/entries/turing-test/ (Sec. 4.2, 6) ; https://doi.org/10.1017/S0140525X00005756 (p. 419) |
| A0079 (was K52) | Wittgenstein, Tractatus Logico-Philosophicus (1921): "Most propositions and questions, that have been written about philosophical matters, are not false, but senseless" (4.003); "Propositions can be true or false only by being pictures of the reality" (4.06); propositions "cannot represent ... the logical form" (4.12); "My propositions are elucidatory in this way: he who understands me finally recognizes them as senseless" (6.54); Preface: "the truth of the thoughts communicated here seems to me unassailable and definitive" | VALID: `criterion` and `book_not_pictures` give every proposition of the book nonsensical (`book_nonsensical`); INCONSISTENT: with `truth_needs_sense`, `crit_in_book` and `crit_true` (`doctrinal_reading_inconsistent`, Core `self_application`, the pattern of A0061) | SEP: on the more recent readings the Tractatus "does not point at ineffable truths", taking "seriously Wittgenstein's words in 6.54"; statements within and about the text "give rise to interpretative conundrums"; a Lean 4 formalization of the Tractatus (ckitidle) classifies 4.003, 6.53 and 6.54 as elucidations outside its scope | yes (published informal verdict); NEW formal work | https://people.umass.edu/klement/tlp/tlp.html (Preface, 4.003, 4.06, 4.12, 6.53, 6.54) ; https://plato.stanford.edu/entries/wittgenstein/ (Sec. 2.4) ; https://github.com/ckitidle/lean-tractatus-logico-philosophicus |
| A0080 (was K53) | The ladder (6.54): the resolute reading (Diamond, "Throwing Away the Ladder", Philosophy 63, 1988; Conant): the propositions are elucidations "to be taken to be real nonsense", keeping something "we gesture at" is "chickening out"; the traditional reading: nonsense that shows "the inexpressible" (6.522), "What can be shown cannot be said" (4.1212) | CONSISTENT: the resolute reading, criterion, book not picturing, truth needing sense, the criterion an elucidation and not true (`resolute_model`); CONSISTENT: the traditional reading with showing kept apart from truth (`traditional_model`); INCONSISTENT: something shown and true in the sense of 4.06, with 4.06 and 4.1212 (`ineffable_truth_inconsistent`) | Bronzo's three commitments of resolute readings, among them "The propositions of the book that the reader is asked to recognize as nonsensical do not convey ineffable insights"; Diamond: "chickening out" (both as quoted by Boongaling 2020) | yes (published informal verdicts); NEW formal work | https://doi.org/10.1017/S0031819100043102 ; https://doi.org/10.5007/1808-1711.2020v24n3p603 ; https://plato.stanford.edu/entries/wittgenstein/ (Sec. 2.4) |
| A0081 (was K54) | Turing in Wittgenstein's Lectures on the Foundations of Mathematics, Cambridge 1939 (ed. Diamond, 1976): "The real harm will not come in unless there is an application, in which case a bridge may fall down or something of that sort" (LFM 211); "You cannot be confident about applying your calculus until you know that there is no hidden contradiction in it" (LFM 217); even without the ex falso rule an arbitrary statement can be derived from a contradiction (LFM 220, as reported) | VALID: classical explosion, "the bridge stands" from p and not p (`turing_explosion`, Core `inconsistent_entails`); VALID: `or_intro` and `ds` give explosion (`lewis_explosion`); VALID: `explosive`, `hidden` and a false sentence give a derivable falsehood (`hidden_contradiction_unsound`) | Berg Matthiasson 2020: Turing's two objections are "(a) even if we abandon the ex falso-rule, it is still possible to derive an arbitrary statement from a contradiction (LFM XXIII, 220) and (b) a contradiction might give us trouble in practice ... (LFM XXII, 211)"; Chihara sides with Turing (as reported there) | yes (published informal verdicts); NEW formal work | https://doi.org/10.1080/09608788.2020.1815646 ; https://doi.org/10.1111/phin.12417 ; https://research-repository.st-andrews.ac.uk/bitstream/10023/25131/1/Matthi_asson_Wittgenstein_Turing.pdf |
| A0082 (was K55) | Wittgenstein, LFM 209: "One may say, 'From a contradiction everything would follow.' The reply to that is: Well then, don't draw any conclusions from a contradiction; make that a rule"; LFM 217: "does it do any harm while it is - as you might say - hidden?"; read with Priest's LP | CONSISTENT: in LP p := b, q := f, a contradiction designated and the false bridge sentence not, so `explosive` fails (`contradiction_without_triviality`, Core `glut_without_explosion`); CONSISTENT: disjunction introduction holds and disjunctive syllogism fails (`lewis_route_blocked`, Core `disj_intro`, `disjunctive_syllogism_fails`); VALID: without the value b, no sentence is designated with its negation (`classical_where_consistent`) | Berg Matthiasson 2020: "The standard response is to point to the possibility of paraconsistent logics that are well-behaved in this respect"; SEP Paraconsistent Logic: the LP tables (Sec. 3.6) and "paraconsistently, the inference of disjunctive syllogism is not generally valid"; Vanrie 2024: Wittgenstein scrutinizes what Turing's claim means rather than denying that bridges would fall | yes (published informal verdicts; LP countermodel as in the SEP); NEW formal work | https://doi.org/10.1080/09608788.2020.1815646 ; https://biblio.ugent.be/publication/01HVGXYPB1HZ8YCVPVYA7DD3BJ/file/01J9V7856HK4JN53MJPK3F6ND2.pdf ; https://plato.stanford.edu/entries/logic-paraconsistent/ (Sec. 3.6) |
| A0083 (was K56) | Kripke, Wittgenstein on Rules and Private Language (1982), on PI 185 and 201 ("no course of action could be determined by a rule, because every course of action can be brought into accord with the rule"): quus, "x quus y = x + y, if x, y < 57; = 5 otherwise" (p. 9); "In the past I gave myself only a finite number of examples" (p. 8); "There can be no fact as to what I mean by 'plus'" (p. 21) | VALID: plus and quus agree below 57 (`plus_quus_agree`) and differ on 68 + 57 (`plus_quus_differ`); VALID: every finite record that fits a function fits two functions that differ beyond it (`finite_record_underdetermines`); VALID: `fidelity`, `reduction` and `uniqueness` give "no function is meant" (`sceptical_conclusion`) | SEP (Wittgenstein, Sec. 3.5): the sceptical reading of Fogelin 1976 and Kripke 1982, "challenged" by Baker and Hacker, McGinn and others; Kripke p. 11: an answer must say "what fact ... constitutes my meaning plus, not quus"; formal-logos (Lean 4): the interpretation regress of PI 198-201, a different reconstruction | yes (published informal verdicts); NEW formal work | Kripke, S. (1982), Wittgenstein on Rules and Private Language, Harvard University Press (no online copy linked: in copyright) (pp. 8-21) ; https://plato.stanford.edu/entries/wittgenstein/ (Sec. 3.5) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Results/Wittgenstein/InterpretationRegress/Solution.lean |
| A0084 (was K57) | Replies Kripke considers: meaning as a primitive state, "a state even more sui generis", which "seems desperate" (p. 51); the dispositional reply, answered with "not only my actual performance, but also the totality of my dispositions, is finite" (p. 26) | CONSISTENT: `fidelity`, `uniqueness`, plus meant, quus fitting the record and not meant; `reduction` fails (`primitive_meaning_model`); CONSISTENT: reduction to a total disposition with plus meant (`dispositional_model`) | Kripke rejects both replies (pp. 22-37, 51); the verdict shows only that the sceptical conclusion needs the reduction to a FINITE base | yes (consistent with Kripke's own diagnosis); NEW formal work | Kripke, S. (1982), Wittgenstein on Rules and Private Language, Harvard University Press (no online copy linked: in copyright) (pp. 22-26, 51) |
| A0085 (was K58) | The private language argument (PI 243-315): "The words of this language are to refer to what only the speaker can know - to his immediate private sensations" (243); "I have no criterion of correctness. One would like to say: whatever is going to seem correct to me is correct. And that only means that here we can't talk about 'correct'" (258); "justification consists in appealing to an independent authority" (265); "to think one is following a rule is not to follow a rule" (202) | VALID: `needs_check` and `diary` give no private rule (`private_language_argument`, Core `Sufficient`); VALID: `distinction` and `whatever_seems` give the same (`pi202_no_private_rule`) | SEP Private Language, Sec. 3.3, the Orthodox reading as summed up by Kenny: "where correction is impossible, talk of correctness is out of place"; the entry's authors reject this reading; formal-logos (Lean 4): an exact correctness criterion exists exactly when equal data never differ in correctness, "not a formalization attributed to Wittgenstein" | yes (published informal verdict on the Orthodox reading); NEW formal work | Wittgenstein, L. (1953), Philosophical Investigations, trans. G.E.M. Anscombe, Blackwell (PI 202, 243, 258, 265) ; https://plato.stanford.edu/entries/private-language/ (Sec. 3.2-3.4) ; https://github.com/moritzbrantner/formal-logos/blob/main/TruthCore/Logic/CorrectionCriterion.lean |
| A0086 (was K59) | The Cartesian reply: "while I may make mistakes about the external world, I can infallibly avoid error if I confine my judgments to my immediate sensations" (SEP's statement of the Cartesian view, citing Descartes, Principles I, 9); critics "denied that truth demands corrigibility, or have sought to show that checking is possible in the private case too" (Kenny, quoted by the SEP) | CONSISTENT: a private rule, no independent check, seeming to follow is following; `diary` and `whatever_seems` hold, `needs_check` and `distinction` fail (`cartesian_model`); CONSISTENT: a private rule with a private check; `diary` fails (`private_check_model`) | SEP Sec. 3.3: the two critics' routes; PI 265 answers the second ("As if someone were to buy several copies of today's morning paper") | yes (published informal verdicts); NEW formal work | https://plato.stanford.edu/entries/private-language/ (Sec. 2, 3.3) ; Wittgenstein, L. (1953), Philosophical Investigations, trans. G.E.M. Anscombe, Blackwell (PI 265) |

Notes on scope:
- Embedding: a shallow embedding of higher-order modal logic in core Lean (worlds, accessibility,
  propositions `W -> Prop`, one constant domain of individuals, quantifiers over individuals and
  over properties). Property quantifiers range over ALL Lean properties (standard semantics).
  The embedding of the papers is stated to be faithful for models whose propositional domains are those
  of a Henkin model (arXiv:2609.36279), a wider class. The consistency model (G2) satisfies the axioms even over
  all properties, and the proofs (G1, G3, G4) only instantiate properties definable by a lambda
  term (God-likeness, NE, the negation of a property, the empty property, "being such that p").
- The frame condition is an explicit hypothesis (`symm`, logic KB), never built in.
- Sobel 1987 (On Being and Saying, MIT Press, pp. 241-261) was not obtained (a lending copy only):
  the modal collapse derivation is read in its later form, Sobel 2004 (Logic and Theism, Cambridge
  UP, ch. IV sec. 6), which also transcribes Goedel's 1970 notes and Scott's notes (Appendices A
  and B). ECAI 2014 finding 6 cites Sobel 2004; IJCAI 2016 Sec. 2 cites Sobel 1987.
- Goedel's 1970 text (Collected Works III, 1995, p. 403) states Definition 2 without the conjunct
  "phi(x)". R. M. Adams' introductory note there (1995) observes that this makes necessary
  existence true of nothing, and that an undated earlier sheet (Appendix B) defines essence with
  the conjunct. That is a defect of the definition; that the axioms are inconsistent was, by the
  account of the IJCAI 2016 paper, "unnoticed until 2013", when the prover Leo-II detected it.
- A0029 uses only the ingredients the IJCAI 2016 paper names (Goedel's essence, NE, A1a, A2, A5);
  any larger set containing them (Goedel's full list) is inconsistent a fortiori.
- A0031 encoding: Blumson's embedding of O&Z's negative free logic: a null individual for
  "denotes nothing", free quantifiers over the others, `atomic` a predicate of predicates, the
  three logical axioms (negativity, atomic identity, Russell's description schema for atomic
  predicates) gathered in `FreeDescLogic` and taken as an explicit hypothesis. Which predicates
  are atomic is a premise of each theorem, never built in.
- A0031 divergence: O&Z 2011 state the simplified argument with Premise 2 as its single
  non-logical premise. In their Prover9 input every non-logical predicate is atomic by
  construction (Blumson, Sec. 7), so the atomicity of "greater than" is a hidden premise there;
  Blumson makes it explicit and Nitpick refutes the argument without it; our countermodel
  (two individuals, "greater than" true of everything including the null individual) shows
  the same. All three agree once the premise is named. The same countermodel shows that the
  1991 version needs Premise 1.
- A0031 Rushby: PVS has total terms and a definite description `the(greatest)` with a typecheck
  obligation (singleton); we state "the greatest" as a unique witness. His Premise 2
  replacement (`someone` + `reality_trumps`) implies O&Z's Premise 2 (his Sec. 4).
- A0032: "the standard reply" is encoded as a premise (`NoMaximum`), not as a fact about islands.
  For the simplified form the reply needs "exists in reality" atomic as well: without it a
  model satisfies Premise 2 because the description denotes nothing and "exists" is true of
  the null individual. Siegwart 2014 and Garbacz 2012 (cited by SEP and by Rushby/Blumson)
  were not read directly.
- A0033-A0035, prior formalizations (searched 2026-12-07): web searches for formalizations of the
  Five Ways, the Prima via and the Tertia via in Isabelle, Coq, Lean, PVS and Prover9, and the
  Archive of Formal Proofs topic "Logic/Philosophical aspects". Found: Ramos, Hulak, de
  Queiroz, "Foundations and Limits of Essentially Ordered Causal Regress Arguments", Archive
  of Formal Proofs, August 2026 (Isabelle/HOL, the SECOND Way; the First and Third Ways are
  declared outside its scope); Salamucha 1934, "The proof ex motu for the existence of God",
  a pen-and-paper logical analysis of the First Way, not machine-checked and not read here.
  No machine-checked First or Third Way was found, hence "new work".
- A0033 encoding: "no infinite regress" is the well-foundedness of "y moves x" (every non-empty
  collection has a member that nothing in it moves). This also excludes cycles, so it
  implies "moved by another"; a weaker reading (no infinite chain of DISTINCT movers) would
  leave room for cycles and would give "moved by another" a role. Aquinas's justification
  of the regress premise (secondary movers move only as moved by the first) is not
  formalized: the premise is taken as given.
- A0034 encoding: "possible not to be" is read with Aquinas's own gloss, "at some time is not";
  the modal reading (some possible world) discussed by Rowe and Plantinga has the same
  quantifier-shift shape and is not formalized separately. "Contingent things have a
  beginning" (`began`) reads "found to be generated and to corrupt". The repair premises are
  one reading among those in the literature, not a claim about Aquinas's intent.
- A0035: Hume writes against Demea's Clarke-style argument, not against Aquinas by name; the
  mapping of each item to a premise of A0033/A0034 is ours. Each item is a model: it shows that
  logic alone does not force the contested premise, not that the premise is false.
- A0036 encoding: a maxim is a triple (circumstances, act, goal) over agents and worlds, as in
  Singh's Definition 1; "self-defeating" is Singh's "not universalizable" without the
  well-formedness condition of Singh's Definition 5. That condition guards exactly the direction
  "not universalizable, hence prohibited", and Singh explains that removing it makes his system
  inconsistent. Lean instead assumes the unguarded direction for arbitrary maxims, as the premise
  `FUL` of the theorem; the premises are shown consistent in a model (`ful_model_lying_vs_honest`),
  but the calibration against Singh holds for the outcome only, not for the derivation. "Trust
  collapses" (`trust_collapses`) is Kant's own intermediate step (4:422), taken as a premise and not
  derived from what a promise is. "Prohibited" is a primitive and the Formula of Universal Law a
  premise about it, never built in. No deontic logic: the dyadic connectives of Singh's base logic
  are not reproduced. The contradiction-in-conception reading (in the universalized world there
  would be no promises: SEP, Kant's Moral Philosophy, Sec. 5) is not formalized.
- A0036, other formalizations found (not used as calibration): T. Olson, "Formalizing Kantian
  Ethics: Formula of the Universal Law Logic (FULL)", arXiv:2604.14254 (April 2026), a
  quantified modal logic with a pen-and-paper derivation that false promising is
  impermissible, from premises of the same shape as ours (no proof assistant mentioned);
  Kroy 1976 and Stephenson, Sergot, Evans 2019, cited by Singh and found by search, not read.
- A0037 encoding: duties are read as conditions on the one answer given, in a case where some
  answer cannot be avoided (Kant 8:426). The models show which premise each position gives
  up; they do not show that the premise is false. Korsgaard 1986 (cited by Singh) was not
  read directly.
- A0038: the model has two agents and four worlds; trust in promises fails only where false
  promising is general. Kitcher 2003 and Wood 1999 were not read directly.
- A0039-A0040, prior formalizations (searched 2026-12-07): arXiv search (Descartes, ontological;
  existence, predicate, Kant), the Archive of Formal Proofs topic "Logic/Philosophical
  aspects" (16 entries: Goedel, Scott, Fitting, Anderson, Lowe, Anselm, Gewirth, the Second
  Way, none on Descartes or on Kant's objection), OpenAlex. Found only pen-and-paper work,
  known from abstracts and not read: R. S. Silvestre, "A Brief Critical Introduction to the
  Ontological Argument and its Formalization: Anselm, Gaunilo, Descartes, Leibniz and Kant",
  and G. Mion, "On Kant's Hidden Ambivalence Toward Existential Generalization in his
  Critique of the Ontological Argument", both in the 2018 special issue "Formal Approaches to
  the Ontological Argument" of the Journal of Applied Logics. No machine-checked version of
  Meditation V or of Kant's objection was found at that date, hence "new work".
- A0039-A0040, addition of 2026-12-22 (two GitHub repositories read, Lean 4, not built here).
  rravvenu-bot/Lean-PHI, `LeanPhi/Descartes/Essence.lean`
  (https://github.com/rravvenu-bot/Lean-PHI, 17 December 2026): "if there is an instance somewhere,
  there is one everywhere" does not give an instance (`thoughtContrast`), the verdict of
  `kant_unconditional_invalid`; existence follows if what belongs to the nature is true of the
  thing (`assertsExistence`). superpeterlinkai-png/formalization-of-philosophical-arguments-public
  (https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public),
  `corpus/chapters/Descartes.lean` (20 December 2026): `necessaryExistence` is valid with a separate
  premise that whatever has existence in its essence is there, and `withoutExistentialForce` is a
  countermodel without it. Both agree with A0039, where that step is inside `SupremelyPerfect` (next
  note). The second repository also has, on A592-599, the same concept with and without an instance
  (`existenceBeyondMarks` in `corpus/PhilosophyLean/KantCritiques.lean`, 15 December 2026), a
  different statement from those of A0040.
- A0039/A0040 encoding: the only difference is what the quantifier ranges over. In A0039 it ranges
  over objects of thought and existence is a predicate `E`; in A0040 the things of a world are
  the things that exist there (a type `D w` per world) and "necessary existence" can only be
  read as a property of the concept, instantiation in every world. In A0039 the step from "belongs
  to the idea" to "is true of the thing" is a premise that sits in the definition
  `SupremelyPerfect` (every perfection is true of x); Descartes states it, Lean does not prove it.
  Descartes's own reply to the "conditional" reading (the mountain and the valley, Meditation V) is
  reported on the page, not formalized.
- A0041-A0042, prior formalizations (searched 2026-12-07): OpenAlex ("Spinoza Ethics" with
  automated theorem prover, Prover9, formalization, Isabelle, proof assistant), arXiv, the
  GitHub repository search ("spinoza ethics"), Crossref for Jarrett. Found: C. Jarrett, "The
  logical structure of Spinoza's Ethics, Part I", Synthese 37 (1978) 15-65,
  doi:10.1007/BF00869440 (confirmed; not open access, not read; reviewed by J. Bennett and P.
  van Inwagen, Journal of Symbolic Logic 49 (1984)); the repository github.com/skbaek/Ethics
  (2015), a Coq verification of P1-P11 "using Charles Jarrett's formalization", in a bimodal
  logic, with "Axioms 8-13, 18 ... suppressed premises from Jarrett's formalization", among
  them `M (exists x, Gd x)` (possibly a God exists), used by its proof of P11; J. K. Horner,
  "A Computationally Assisted Reconstruction of an Ontological Argument in Spinoza's The
  Ethics", Open Philosophy 2 (2019), doi:10.1515/opphil-2019-0012 (Prover9; known from the
  abstract: "God exists" cannot be derived from the definitions and axioms of Part I, and is
  derived after adding auxiliary assumptions); Y. Nakamura, "Bennett's Conjecture in Lean 4",
  arXiv:2605.02331 (May 2026; read: P5 in its all-attributes form derives from a PSR axiom, the
  any-attribute form does not, four-element countermodel; an analogous result for an axiom of
  P14); github.com/pauljv07/Ethics-spinoza-in-lean (Lean 4, August 2026; README read: "P11 God
  exists: + PSR + conceivability of God", P7 "+ PSR"); M. Janowicz et al., "Application of
  Automated Theorem-Proving to Philosophical Thought: Spinoza's Ethics" (2017,
  doi:10.1007/978-981-10-4154-9_59, not read); J. Strzelecki 2021 (Prolog model, not read). Our
  encoding was written from the text, not from any of these; its findings agree with them where
  they overlap (P7 and P11 need a PSR premise and a conceivability or possibility premise; P5
  needs more than Spinoza states).
- A0041 encoding: the domain is the things that can be conceived (as in A0039), existence a
  predicate at worlds; Def. 1 "essence involves existence" is "exists in every world", which
  makes Ax. 7 a consequence; the step from "its nature is only conceivable as existent" to "it
  exists" is thus a premise that sits in the definition, not something Lean proves. "Infinite
  attributes" (Def. 6) is read "every attribute", as in the proof of P14. Def. 3 is used only as "a
  substance is conceived through nothing but itself"; Ax. 4 as "an effect is conceived through its
  cause". P6's corollary is proved in Spinoza's second, short form (Ax. 4 and Def. 3), not through
  P2, P3 and P5. The step from P4 and P1 to `by_attributes` (setting the modes aside) is taken as a
  premise, not derived.
- A0042: Bayle's objection (Dictionnaire, "Spinoza", remark N: extension, an attribute not
  really distinct from its substance, has parts outside one another, so each part would be a
  substance) attacks the unity of substance from another side, the divisibility of extension;
  it is reported on the page, not formalized. Garrett 1990 and Della Rocca 2008 (replies to the
  objection) are known through Nakamura 2026 and the SEP, not read.
- A0043-A0046, prior formalizations (searched 2026-12-07): arXiv (abstracts: "problem of evil",
  "free will defense", "free will defence", "best of all possible worlds", theodicy, "transworld
  depravity"), OpenAlex (problem of evil with automated theorem prover, Isabelle, proof assistant,
  Prover9; free will defense formalization; Leibniz best possible world formalization; transworld
  depravity formal), the GitHub repository search (problem of evil with Lean, Isabelle, Coq;
  "free will defense"; "logical problem of evil"; theodicy formal), the Archive of Formal Proofs
  topic "Logic/Philosophical aspects" (16 entries, none on evil or on the best possible world),
  PhilArchive (blocked to automated access; its records found through OpenAlex). Found only
  pen-and-paper formal work: G. B. da Silva and F. M. Bertato, "Formal Theodicy: Religious
  Determinism and the Logical Problem of Evil", Edukacja Filozoficzna (2021),
  doi:10.14394/edufil.2020.0018, a first-order modal system N3 after E. Nieznanski's two systems
  (abstract read); the same authors, "Can God be All-Good, All-Knowing, and All-Controlling? A New
  Solution to the Logical Problem of Evil", Logica Universalis (2026),
  doi:10.1007/s11787-026-00415-8, a first-order theory with a set-theoretical model (abstract
  read); F. M. Bertato and I. M. L. D'Ottaviano, "The Logical Problem of Evil from a
  Paraconsistent Perspective", TheoLogica (2026), doi:10.14428/4qr69138 (read: a first-order
  classical system with a hand-proved consistency result, then a paraconsistent alternative); Y.
  Dag, "Revisiting the Logical Problem of Evil via Modal Tension", PhilArchive DARTLZ (a modal
  argument against the free will defense from immutability and the principle of sufficient
  reason; abstract read). None is machine-checked; our encoding was written from the texts.
- A0043 encoding: worlds are complete ("the whole succession and the whole agglomeration of all
  existent things", Theodicy 8); "best" means "no world is better", not "better than every other
  world", so ties and incomparable worlds are allowed by the definition and excluded by the
  premises (`leibniz_best_unique`). The attributes are propositions whose content is only what
  `creates_best` (or `not_worse`) says; Leibniz's distinction between moral and metaphysical
  necessity (God "can do everything, He wills to do the best", Latta's note to Monadology 53) is
  not formalized. Adams 1972 ("Must God Create the Best?") is known through the SEP, not read.
- A0044 encoding: Mackie's premises are read on worlds ("eliminates evil as far as it can" = if God
  can create a world without evil, the world God creates has none). On this reading the
  derivation needs a third additional premise, that a world without evil is possible; Mackie
  asserts it (p. 209) for free creatures who always choose the good. Omniscience is not among
  Mackie's three propositions and is not needed. The paradox of omnipotence (pp. 210-212) is
  reported on the page, not formalized.
- A0045 encoding: the model follows Plantinga's own method (a possible state of affairs in which
  the propositions are true, pp. 24-26) and his scenario (35)-(36); the counterfactuals of
  freedom that make the saintly world impossible for God to create are encoded as a fact of the
  model (`pNeedsCausingChoices`), not derived. Natural evil (Plantinga, part I, section 10, from
  p. 57) is not formalized. The model shows consistency, not truth: Mackie (1982) and the IEP discuss whether
  consistency is the whole problem.
- A0046 encoding: "less evil" and "the same other goods" are primitive relations; no measure of
  value is assumed. The evidential argument (Rowe 1979, "The Problem of Evil and Some Varieties
  of Atheism"; SEP Sec. 3) concludes that God's existence is improbable, not impossible: it is
  neither VALID nor INVALID in the sense used here, so this repository gives it no verdict.
  Voltaire's question "Set you this limit to the power supreme?" (Lisbon) targets the same
  premise as Mackie's "no limits" (A0044, A0045).
- A0047-A0052, prior formalizations (searched 2026-12-07): the arXiv API (all fields or abstracts:
  "pascal's wager", "pascal wager", "design argument" with God, "teleological argument", "argument
  from design", Paley with watch), OpenAlex (Pascal's wager with formalization, proof assistant,
  Isabelle, automated theorem; design argument with formalization, Isabelle, proof assistant;
  teleological argument with automated theorem prover; Paley watchmaker formal logic), the GitHub
  repository search (pascal wager with lean, isabelle, coq: none; "pascals-wager" and "pascal
  wager": web pages, games and essays, no proof; teleological argument, paley design argument: none;
  watchmaker argument: one Matlab simulation of evolving clocks), and the Archive of Formal Proofs
  topic "Logic/Philosophical aspects" (16 entries, none on design or on the wager). Found, not
  machine-checked: E. K. Chen and D. Rubio, "Surreal Decisions", Philosophy and Phenomenological
  Research 100 (2020) 54-74, arXiv:2111.00862 (abstract read: with surreal utilities and
  probabilities "the pure Pascalian strategy beats all mixed strategies"). Our encoding was
  written from the texts.
- A0047 encoding: `Adapted` and `HasDesigner` are primitive predicates; Paley's eight replies of ch. 1
  (the watch that goes wrong, parts of unknown use, "a principle of order", "the laws of metallic
  nature") are reported on the page. Ch. 2 (a watch that produces another watch: "contrivance must
  have had a contriver" however long the series) has the shape of A0033 and is not formalized
  separately.
- A0048 encoding: "explains" and "explains better" are primitive; no measure of explanatory virtue
  is assumed (SEP, Sec. 2.3: "the assessment of 'best' is ... notoriously tricky"). The rule of
  inference is a premise in two readings ("if" for `paley_ibe_valid`, "only if" for
  `darwin_undercuts_ibe`). The likelihood and Bayesian readings (SEP, Sec. 2.3.1) give
  probabilities, not verdicts in the sense used here, and are not formalized. Philo's rival
  hypotheses (the world as an animal or a vegetable, Parts VI-VII; the Epicurean hypothesis, Part
  VIII) are earlier candidates of the same kind and are reported on the page.
- A0049 encoding: designers are things of the same type as their works, so the universal premise
  of A0047 can apply to them; `mind_adapted` is the premise that does it. Whether a mind shows
  "adaptation of parts to an end" in Paley's sense is exactly what the defender can deny.
- A0050 encoding: values are integers or `inf` (only finiteness matters); probabilities are natural
  weights, and every expected value is multiplied by the same positive total weight, which leaves
  all comparisons unchanged; 0 times infinity is 0. "Maximum expected utility (when there is one)"
  is read as a STRICT maximum. The objection that belief is not at will (SEP, Sec. 7: Pascal
  replies "by acting as if they believed, taking the holy water") concerns what the act of
  wagering is, not the inference, and is reported on the page, not formalized. The
  superdominance and expectation arguments that precede the wager in the text (SEP, Sec. 2-3) are
  not formalized.
- A0051 encoding: the bets are exclusive by construction (an act is one bet). Schlesinger 1994,
  Jordan 1994 and Lycan and Schlesinger 1989 are known through the SEP, not read.
- A0052 encoding: a chance device with D equally likely outcomes; the verdict depends on the
  arithmetic, in which infinity absorbs every positive multiple (`XVal.scale_pos_inf`): with
  surreal utilities (Chen and Rubio 2020) the pure strategy beats the mixed ones. Duff 1986 and
  Jeffrey 1983 (cited by Hajek) were not read; Hajek's extension to every act ("isn't anything that
  an agent might choose to do really a mixed strategy") and Monton's 2011 reply are reported on
  the page, not formalized.
- A0053-A0056, prior formalizations (searched 2026-12-07): the arXiv API (all fields: cogito, 11
  results; "cogito ergo sum", 2; paralogism, 49, all in biology or computing; Descartes with "free
  logic", 0; Lichtenberg with thinks, 0; "existential inconsistency", 0), the GitHub repository
  search (cogito with language Lean, Isabelle or Coq: 0; "paralogism kant": 0; "cogito descartes":
  7, web pages, games and programs, no proof), the Archive of Formal Proofs (topic page and site
  search: no entry on Descartes, the cogito or the paralogisms) and OpenAlex (cogito with
  formalization, with free logic, with proof assistant; first paralogism with substance). Found,
  not machine-checked and not read: "From middle to minor: ambiguity and validity in Kant's
  Paralogisms" (2018), "Kant's First Paralogism" (Philosophical Review 2010,
  doi:10.1215/00318108-2010-011), "Hintikka on Descartes's Cogito" (2009,
  doi:10.33112/nm.4.1.6). Our encoding was written from the texts.
- A0053-A0056, addition of 2026-12-22 (three GitHub repositories read, Lean 4, not built here):
  moritzbrantner/formal-logos, `TruthCore/Logic/CogitoSubject.lean`
  (https://github.com/moritzbrantner/formal-logos, in the repository since 27 October 2026, missed
  by the search above): "a thought occurs" gives "some subject bears a thought" with the premise
  that every occurring thought has a subject, and not without it. The statements were compared
  with A0054: the same two verdicts. Its model with two bearers of ONE thought is a different
  statement from `lichtenberg_no_single_subject` (no one subject of ALL thoughts); the file names
  neither Descartes nor Lichtenberg as the source of a claim. rravvenu-bot/Lean-PHI,
  `LeanPhi/Descartes/Cogito.lean` (https://github.com/rravvenu-bot/Lean-PHI, 17 December 2026), and
  superpeterlinkai-png/formalization-of-philosophical-arguments-public
  (https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public),
  `thinkingNow` in `corpus/chapters/Descartes.lean` (20 December 2026) and `paralogism` in
  `corpus/PhilosophyLean/KantCritiques.lean` (15 December 2026), treat Meditation II and Kant's
  paralogism with other statements; no agreement with A0053, A0055 or A0056 is claimed.
- A0053 encoding: the free logic is the one of `Proofs/Core/Descriptions.lean` (a null individual
  for "denotes nothing", the free quantifier `FEx`). The countermodel lets "thinks" hold of the
  null individual: that is a POSITIVE free logic, the reading of Hintikka's Hamlet example. In the
  NEGATIVE free logic of Core (atomic predicates false of what does not denote) the cogito is
  valid as soon as "thinks" is atomic, so Principles I.10 can be read either as a premise or as the
  choice of a negative free logic with "thinks" atomic. Hintikka's own definition of existential
  inconsistency, "p and a exists" inconsistent, is formalized in A0056, not here.
- A0054 encoding: thoughts and subjects are two types; "thinking occurs" is that the type of thoughts
  is inhabited. The aphorism is read in the 1800 edition (Vermischte Schriften, vol. 2, p. 96);
  its number in the notebook K (K 76 in the modern editions) was not checked against those
  editions. That the note denies the step to a thinker is the reading of the SEP ("Descartes'
  Epistemology", Sec. 4.1), which has Russell (1945) echo it. The step to ONE subject of all thoughts
  is not in the note; the text for it is Russell 1912, ch. 2 (read on 2026-12-24), who grants that a
  seeing involves something that sees; its form as a quantifier shift is ours.
- A0055 encoding: the two senses are two predicates (`RealSubject`, `LogicalSubject`), as in
  `Proofs/Core/Equivocation.lean`; "cannot be thought otherwise than as subject" is primitive in
  each sense. The text read is the second edition (B410-411, Meiklejohn's translation); the first
  edition's version (A348-351) was not read directly. The other three paralogisms (simplicity,
  personality, ideality) are not formalized.
- A0056 encoding: contexts of utterance with a speaker and an existence predicate `E` (existence is
  a predicate here, as in A0039); `utterer_exists` is a premise, not a theorem: it is what
  Meditation II asserts and what Hintikka calls the performance. Hintikka's further thesis that
  the cogito is a performance rather than an inference is an interpretation of Descartes and is
  not something a verdict can decide; the formalization shows only that both readings have the
  shape stated.
- A0057-A0061, prior formalizations (searched 2026-12-07): the arXiv API (all fields: hegel, 27
  results; nietzsche, 10; "eternal recurrence", 5; "empty formalism", 1; perspectivism, 83;
  "genetic fallacy", 0; dialetheism, 2; "logic of paradox", 13: none a formalization of these
  arguments; two papers relate the recurrence to cyclic cosmologies), the GitHub repository search
  (nietzsche with language Lean: 2, one relevant; hegel with language Lean: 3, all software
  libraries named Hegel; nietzsche with language Isabelle, hegel with language Coq,
  "empty formalism", perspectivism with nietzsche: 0; "eternal recurrence": 13, games and texts;
  paraconsistent with language Lean: 4, none on LP and Hegel) and OpenAlex (empty formalism with
  Hegel and Kant; genetic fallacy with Nietzsche and genealogy; Priest dialectic and dialetheic).
  Found and read: D. Arrowood, "nietzsche-lean-eternal-return" (Lean 4.34.1 with Mathlib; commits
  of 5-6 December 2026; README and `NietzscheLean/EternalReturn.lean` read): eventual periodicity
  on a finite type, periodicity with a bijective law, and the countermodels `Nat.succ` and the
  constant map on Bool. A0059 agrees on both verdicts; the encoding here was written independently
  and proves the pigeonhole step in core Lean.
- Interpretive caveat, A0057-A0061: the formalized claims are those the cited secondary literature
  itself reconstructs as arguments. Other readings: for A0057, Kantian replies (the reply that the agent who
  uses an institution already accepts it, Freyenhagen 2011, Sec. II; the logical and practical
  contradiction readings, his note 26, citing Korsgaard 1996); for A0058, the readings on which Hegel's contradictions are not
  logical contradictions (Wandschneider 2010, Inoue 2014, Duesing 2010, as reported in SEP
  "Hegel's Dialectics", Sec. 4) and d'Agostini 2021 (SEP "Dialetheism", Sec. 2.1); for A0059, the
  practical reading of Gay Science 341 since Nehamas 1985 (SEP "Friedrich Nietzsche", Sec. 6.3);
  for A0060, Geuss 1994 and Srinivasan 2019, on which the Genealogy does not argue from origin to
  invalidity; for A0061, Clark 1990 (Nietzsche gave up the denial of truth), Hales and Welshon 2000
  (some claims fall outside the thesis), Nehamas (perspectivism as "any view might be false").
- A0057 encoding: K9's vocabulary (maxim, practical contradiction, `FUL`) is reused unchanged; in
  every model `prohibited` is "self-defeating", the least relation satisfying `FUL`. The models
  do not say that theft is wrong or right; they say that the test alone does not decide it. Only
  Freyenhagen's third claim (false positives) and its repair are formalized; his first two claims
  (no immanent doctrine of duties, no criterion) are not statements a verdict can check. The
  translation read is Dyde's (1896); Hegel's own text was not compared.
- A0058 encoding: LP with values t, b, f, designated t and b, negation swapping t and f, conjunction
  the minimum; only the propositional fragment needed for explosion is encoded (no conditional, so
  the failure of modus ponens in LP is not shown). Priest 1989 was not read directly; his position
  is reported from SEP "Hegel's Dialectics", Sec. 4.
- A0059 encoding: "finitely many states" is an injective code into {0, ..., n - 1}; time is the
  natural numbers and the law a function, so infinite time and determinism are built into
  `orbit`. Time starts at 0, so `recurrence_forever` shows FUTURE repetition only, not the note's
  "has already repeated itself an infinite number of times". That the present state returns
  (`present_need_not_return`) can be repaired by a reversible law or by an infinite past, which
  Nietzsche states (WP 1066: the universe "never began to develop"); neither is formalized here,
  the second is in MARKUS-LEARNING/eternal-recurrence
  (https://github.com/MARKUS-LEARNING/eternal-recurrence, Lean 4 with Mathlib, first commit of 12
  December 2026, `loop_of_finite_range`; read on 2026-12-22, not built here). Simmel's wheels are
  observed at the whole turns of the first wheel; the third wheel's position after k turns is
  represented by the index k, which encodes, without proving it, that k / pi is never a whole
  number. Simmel's second objection (that a recurrence identical in every respect adds nothing
  ethically) is not formalized. The text of WP 1066 is a note, not a published argument; Kaufmann:
  "it is only in his notes that we encounter these attempts".
- A0060 encoding: `from_M`, `valid`, `harmful`, `tracks`, `justified` are primitive predicates of
  values. Leiter (2002) is read through the quotation in Metzger (2010, p. 15); Kail (2011) and
  Geuss (1994) through Srinivasan (2019, Sec. 5); none of the three was read directly. Srinivasan was
  read on 2026-12-24 in the accepted manuscript of the Oxford repository; the section numbers are its
  own, and the published pages were not compared. No text read here says that the Genealogy infers
  invalidity from origin: Srinivasan states the fallacy on Xenophanes, and Nietzsche gives the step to
  the historians of morality he criticises.
- A0061 encoding: the strong reading uses an unqualified truth predicate; the weaker reading a
  relation "true from perspective q". No truth schema is assumed for the weaker thesis: it is
  consistent for it to hold of every claim, itself included, while being true from one
  perspective only. Hales and Welshon (2000) and Danto (1965) were not read directly; Danto's
  question is quoted by Clark (1990, p. 151).
- A0062-A0065, prior formalizations (searched 2026-12-07): the GitHub repository search ("russell
  paradox": 6, one Agda file on Russell's paradox in type theory; "russell paradox" with language
  Lean, Coq or Isabelle: 0; "basic law V": 25, none relevant; "frege way out": 0; frege with
  language Lean: 4, one on the Begriffsschrift's propositional fragment, none on Basic Law V;
  "intuitionistic logic" with language Lean: 7; "kripke intuitionistic": 6; "excluded middle" with
  language Lean: 3), the GitHub code search ("russell paradox" in Lean files: 87; in Isabelle
  files: 9, among them TAO_99_Paradox.thy of the AFP entry PLM, not read; the names point to
  set theory or object theory, not to Frege's law), the arXiv
  API (all fields: "basic law V", 6, on abstraction principles and their strength, none a
  machine-checked derivation; "Frege's way out", 0; "russell's paradox" with formalization, 10,
  none a formalization of Frege's law; "excluded middle" with lean, 4, none on this question).
  Found and read: Mathlib `Function.cantor_injective` and `cantor_surjective`
  (Mathlib/Logic/Function/Basic.lean); Metamath set.mm `ru` (https://us.metamath.org/mpeuni/ru.html);
  the Logical Verification course file LoVe12_Russell.lean (Russell's paradox in a type theory
  without universes, after Coquand); B. Bentzen, D. Chen, H. Guo, "ipl" (Lean 3 with mathlib,
  https://github.com/bbentzen/ipl, file src/completeness/nolem.lean: two worlds, the atom true
  only at the upper one, lemma `no_lem`). No machine-checked formalization of Frege's V' was found.
- A0062 encoding: a concept is a Lean predicate on the type of objects, so comprehension is built in;
  `ext` is any function from concepts to objects. Va and Vb are the two directions of Basic Law V;
  only Vb is used in every derivation. Frege's own Law V is about value-ranges of functions, of
  which extensions of concepts are a special case (SEP "Frege's Theorem", Sec. 2.4); only the
  special case is encoded. Van Heijenoort's edition of Russell's letter was not read directly; the
  letter is quoted from SEP "Russell's Paradox", Sec. 2.4.
- A0063 encoding: the typed reading puts extensions in the type `A -> Prop`, with the extension of F
  being F; Russell's theory of types (ramified, with reducibility) is not encoded. V' is encoded as
  printed in the SEP supplement. The published result covers every domain with more than one
  object; A0063 proves it for two objects and for every domain with an injective map that moves every
  object (every finite domain with two or more objects has one, a cycle; so has every infinite
  domain, by a choice argument), not for an arbitrary domain with two distinct objects. Quine 1955,
  Geach 1956 and Cook 2019 were not read directly; their results are reported from the SEP
  supplement. Hume's Principle and Frege's Theorem (the neo-logicist repair) are not formalized.
- A0064-A0065 encoding: two levels. In Lean itself, a theorem uses the excluded middle when
  `#print axioms` lists `Classical.choice` (`Classical.em` is derived from it). Lean cannot state
  that something is not provable in Lean, so non-derivability is shown for a small object calculus:
  propositional formulas, natural deduction with (NK) and without (NJ) the rule of excluded
  middle, and soundness against a three-element Heyting chain (NJ) or the two classical values
  (NK). The values zero, half, one are the up-sets of the two-node Kripke frame of the SEP and of
  `no_lem`. The `propext` printed for the soundness proofs comes from the finite case checks
  (`decide`); it is not the excluded middle. The classic example "some irrational a, b have a^b
  rational" is not formalized (core Lean has no reals); its shape, existence by cases on an
  undecided proposition, is `exists_by_cases_lean`. Brouwer 1908 was read on 2026-12-24
  in the Dutch text and the translation of van Atten and Sundholm (arXiv:1511.01113). It calls the
  excluded middle "as yet not reliable" in infinite systems, reliable in finite ones, and leaves
  uncertain whether it is "unconditionally valid". It has no formula and no calculus: the formula "not
  not (A or not A)" and the words "not valid" come from the SEP, and so does the absence of double
  negation elimination, which the paper does not state as a law (its note 9 says only that indirect
  proof does not depend on the principle of contradiction alone); the proof by cases is a formula of
  ours, from A0064. Hilbert's 1927 lecture in van Heijenoort's translation was not read directly;
  Hilbert is quoted from the German text of 1928.
- A0066-A0069, prior formalizations (searched 2026-12-07): the GitHub repository search ("theological
  fatalism": 0; "foreknowledge": 10, none a formalization; "foreknowledge free will": 1, not one;
  "euthyphro": 9, texts and essays, none a formalization; "divine command": 31, none relevant;
  "euthyphro" with language Lean: 0; "fatalism" with language Lean: 0); the GitHub code search
  ("foreknowledge" in Lean files: 21, two relevant, REL_05.lean of SituationistAI/philosophy and
  ForeknowledgeDiscrimination.lean of moritzbrantner/formal-logos, the second a diagnostic on
  knowledge frames, not the fatalist argument; in Isabelle files: 0; in Coq files: 0; "euthyphro"
  in Lean files: 7, all in moritzbrantner/formal-logos; in Isabelle and Coq files: 0; "fatalism"
  in Isabelle files: 1, an exercise in B. Blumson's Isabelle introduction, on the propositional
  fatalist argument, not on foreknowledge); the arXiv API ("theological fatalism": 0; foreknowledge
  and "free will": 3, none a formalization, one on foreknowledge in relativistic physics,
  arXiv:2609.00075; "euthyphro": 0; "divine command": 1, not a formalization); OpenAlex
  ("theological fatalism formalization", "euthyphro dilemma formal logic", "foreknowledge free
  will modal logic proof assistant": no machine-checked work among the top results). Read:
  REL_05.lean (Lean 4, World, Choice, Knows declared as `axiom`s; Proposition 3.1, Theorem 3.2,
  Corollaries 3.3-3.4, Proposition 3.5) and formal-logos EuthyphroDilemma.lean and
  Results/Ethics/Euthyphro/Solution.lean (Lean 4, `DependenceFrame` with a primitive
  constitutive-dependence relation, finite models).
- A0066-A0067, comparison with REL_05: REL_05's fatalist premise ("God's knowledge in every open
  alternative is as it is at the actual world") plays the role of `fixity` plus `infallible`,
  and its open alternatives the role of the worlds accessible by `R`; its Proposition 3.1 is
  `fixity_valid` and its Corollary 3.3 is `fixity_inconsistent_with_alternatives`. Two differences:
  REL_05 declares its framework with `axiom`, so its consistency claim is a separate finite model
  (Proposition 3.5), while here every premise is a hypothesis and `#print axioms` prints none;
  and REL_05 does not separate the necessity of the consequence from that of the consequent,
  which is the step Erasmus and Luther dispute. No divergence in the verdicts.
- A0066-A0067 encoding: necessity is truth at every accessible world (Core `Box`), with the frame left
  open except in the countermodels, which use the universal frame (S5): the scope fallacy is not
  an artifact of a weak modal logic. "Now-necessity" and the necessity of the past are not given
  a temporal semantics: `fixity` is the single premise "if God foreknew, it is necessary that God
  foreknew", which is what the SEP's premise 2 contributes to step 3. Luther's immutability is the
  stronger premise that God's knowledge is necessary outright. Boethius's own main reply, that God
  is not in time (SEP, Sec. 2.3), denies that God's belief is a past fact; it is not formalized
  beyond the remark in `fixity_inconsistent_with_alternatives`. Ockham's Predestination, God's
  Foreknowledge and Future Contingents was not read directly; his position is reported from the
  SEP. Erasmus is quoted from the Latin of the Leiden Opera omnia (1706), vol. IX, col. 1232
  (sections B-C; column and words checked on the page image of the scan on 2026-12-24); the
  English renderings in the comments are ours. Luther is quoted from H. Cole's translation (1823).
  The "necessity of immutability, not of compulsion" (Luther, Part I) keeps willing action and
  gives up the ability to do otherwise: in the vocabulary of A0066 it denies `pap`'s use as a
  condition of the freedom Luther cares about, which is not a further formal premise here.
- A0068 encoding: Socrates' argument uses a predicate `loved_because` on PROPERTIES, so that "because"
  is not closed under coextension; Euthyphro's definition read as identity (`holy = god_loved`) is
  what makes it close; with mere coextension the three claims have a model. The modern dilemma uses three labels
  for the ground of goodness (`Ground`); its costs are premises, except the first, which is derived
  from "goodness is whatever is willed, in every world" and "the will could have chosen c". The
  dilemma is stated for God's will; Plato's text speaks of piety and of the gods' love.
- A0069 encoding: the nature is a predicate of acts per world, necessary when it is the same in every
  world. formal-logos distinguishes a literal reading of the horns ("approved because good")
  from a consequence reading ("goodness an independent standard"); on the literal reading the
  identity reply accepts the first horn and denies its alleged consequence, on the consequence
  reading it denies coverage. K42's labels encode the consequence reading only: `Ground.external`
  is "a standard independent of God", so the reply denies exhaustiveness. With the literal
  horn "willed because good" the same model has will and goodness coinciding in every world (the
  extensional trace of that horn, `third_way_consistent`) and the cost (independence) false;
  that is the same verdict on a different premise. "Because" itself is not encoded in A0069. Adams
  (1987, 1999) and Alston (1990) were not read directly; they are reported from the IEP and the SEP.
- A0070-A0073, prior formalizations (searched 2026-12-07): the GitHub repository search ("sufficient
  reason": 14, one a PDF of a natural-deduction argument against the PSR, none machine-checked;
  "principle of sufficient reason": 3; "cosmological argument": 0; "argument from contingency": 0;
  "identity of indiscernibles": 1, not a formalization; "leibniz clarke": 2, a text and an NLP
  notebook; copleston: 3, none relevant; "sufficient reason", "cosmological argument" and
  indiscernibles with language Lean or Isabelle: 0); the GitHub code search ("sufficient reason" in
  Lean files: 24, of which moritzbrantner/formal-logos has the relevant ones, and
  Duncan-Haywood/oss-monorepo a one-line `contingency` theorem by modus ponens; in Isabelle files: 5,
  none relevant; in Coq files: 38, not inspected one by one; indiscernibles in Lean files: 62, mostly
  mathematics (metric spaces, model-theoretic indiscernibles), with mdnestor/MiscLean
  identity_of_indiscernibles.lean and formal-logos PureIndiscernibility.lean relevant; in Isabelle
  files: 11, metric spaces and the AFP entry PLM; copleston in Lean files: 0; "leibniz clarke" in
  Lean files: 4, all in formal-logos; cosmological in Isabelle files: 9, among them
  Leibniz-Cosmological/*.thy of the GoedelGod repository, which formalizes Leibniz's argument from
  MOTION with a "Whole" postulate, not the argument from contingency); the arXiv API ("sufficient
  reason": 88, mostly machine-learning explanations; "cosmological argument": 27, one formal
  first-order analysis of Aquinas and the Kalam, arXiv:1202.3635, no proof assistant named in the
  abstract; "identity of indiscernibles": 18, physics and philosophy, none a formalization; "leibniz
  clarke": 1; copleston: 0; "argument from contingency": 0); OpenAlex ("copleston russell contingency
  formalization", "leibniz clarke shift argument formal", "identity of indiscernibles proof
  assistant", "principle of sufficient reason formalization isabelle": no machine-checked work among
  the top results). Read: formal-logos TruthCore/Causality/ContingentTotalityCause.lean and its
  Solution.lean (`necessaryCause`, `necessaryBeing`), TruthCore/Space/TranslationBoundary.lean and its
  Solution.lean (`controls`), the corpus note spatial-reason-sufficiency.json, and
  TruthCore/Causality/PureIndiscernibility.lean; MiscLean identity_of_indiscernibles.lean; GoedelGod
  Leibniz.thy.
- A0070, comparison with formal-logos: `necessaryCause` takes as premises that every actual
  contingent concretum is a part of a selected whole (`ContingentsCovered`) and that an actual cause
  of the whole lies outside its parts (`ExternalWholeCause`), and concludes that the cause is
  necessary; `copleston_valid` takes `psr_whole` (one being is the reason of every contingent being)
  and `no_self_reason`, and concludes that the reason is not contingent. Externality is a premise
  there and derived here from `no_self_reason`; there is no mereology here. No divergence in the
  verdicts.
- A0070-A0071 encoding: contingency is modal (a world at which the being does not exist); "cannot
  not-exist" is its negation, so the conclusion is "at no world does it fail to exist", which
  classically is "it exists at every world". The debate's "reason" is a primitive relation;
  Copleston's distinction between a cause and a sufficient reason (p. 138) is not encoded.
  That every contingent being has a reason in the model of `russell_just_there` is a choice of the
  model, not a concession of Russell's: he accepts asking for the cause of a particular object (p.
  139) and denies that the scientist assumes "that everything has a cause" (p. 142).
  `copleston_regress_valid` uses `Classical.choice` (from `wf_min` and from deciding whether a
  reason is the thing itself); `copleston_valid` uses no axiom. The mother step is the quantifier
  shift: the SEP calls the charge a fallacy of composition and notes that some part-whole inferences
  hold because of what the parts are (the brick wall); the verdict concerns the form only. Russell's
  (b) is encoded as a space of worlds containing every combination of existing things; that
  "necessary" applies only to analytic propositions is not further formalized, nor is the question,
  pressed in the debate, whether "necessary being" is meaningful. The quotations are from the 1957
  reprint in Why I Am Not a Christian (pp. 133-142); the SEP cites the 1964 reprint in Hick (ed.),
  p. 175, for "just there".
- A0072 encoding: worlds carry a family of qualities, the shift is a map that preserves them all, and
  "absolute space" is the single premise that the shifted actual world is another world. The PSR is
  Leibniz's contrastive reading: a choice of w over a distinct v needs a quality of w lacking in v.
  Clarke professes the PSR in words ("Undoubtedly nothing is, without a sufficient reason", Third
  Reply, sec. 2), and Leibniz says that he "grants it only in words, and in reality denies it"
  (Third Paper, sec. 2); the model encodes Clarke's volitional reason (whatever God chooses, he
  wills) and shows that the contrastive principle fails there. Dropping the PSR alone does not
  restore consistency: `shift_pii_inconsistent` needs no PSR, and Clarke also rejects the PII
  (Fourth Reply, secs. 5-6). The 1717 edition is quoted from the Internet Archive scan (English on
  the odd pages); Alexander's 1956 edition was not read directly; the SEP gives Alexander's pages.
  The temporal version (why the world was not created earlier) is not formalized. formal-logos's
  covariance theorem uses Mathlib and real coordinates; A0072 is core Lean with an abstract shift.
- A0073 encoding: the family has one intrinsic quality (iron sphere of that diameter, colour and
  temperature) and one relational quality (at that distance from another sphere). Black 1952 was
  not read directly; the scenario and the replies are reported from the SEP. Whether Black's world
  is possible, and which properties are "non-trivializing", is outside the verdicts.
- A0074-A0078, prior formalizations (searched 2026-12-07): the GitHub repository search ("trolley
  problem": 207, games, simulators and LLM benchmarks; "double effect": 355, none an ethics
  formalization; "chinese room": 175, simulations and stories; "searle chinese room": 6;
  "turing test formal": 10; "imitation game turing": 19; with language Lean, Isabelle or Coq:
  "trolley" 1 in Lean, a retrieval benchmark, 0 in Isabelle and Coq; "double effect", searle,
  "chinese room", "turing test" 0); the GitHub code search (trolley in Lean files: 152, among them
  moritzbrantner/formal-logos TruthCore/Ethics/Trolley.lean and TrolleyRowe.lean with their
  Solution.lean, inventor1975/ZTL lean/Trolley.lean, imbue-bit/phiLean philib/Problems/Trolley.lean
  and SituationistAI/philosophy ETH_03.lean; "double effect" in Lean files: 7, formal-logos and our own
  A0020 (now in tollens-debates), the rest unrelated; in Isabelle files and Coq files: 0; trolley in Isabelle
  files: 1, a thesis introduction; footbridge in Lean files: 10, the same trolley modules; "chinese
  room" in Lean files: 6, of which formal-logos TruthCore/Alternatives/ChineseRoom.lean and its
  Solution.lean are formalizations, SituationistAI MND_26.lean takes its results as axioms, the rest
  are mentions; in Isabelle files: 0; "turing test" in Lean files: 6, none a formalization of
  Turing's criterion; "imitation game" in Lean files: 3, unrelated); the arXiv API ("doctrine of
  double effect": 3, among them Govindarajulu and Bringsjord, arXiv:1703.08922, an automated
  deontic cognitive event calculus that permits the switch and forbids the push; "trolley problem"
  and logic: 4; "chinese room": 20, one with formal: 2, none machine-checked; "turing test" and
  "chinese room": 7; "imitation game" and formalization: 2, unrelated); OpenAlex ("doctrine of double
  effect automated reasoning": the same automation work at the top, nothing machine-checked;
  "chinese room argument formal logic reconstruction", "searle chinese room modal reductio",
  "turing test sufficient condition formalization": no machine-checked work among the top
  results). The SEP mentions Damper 2006, the Chinese room "reconstructed as a modal 5 step
  reductio" (not machine-checked, not read). Read: formal-logos Trolley.lean and its Solution.lean,
  ChineseRoom.lean and its Solution.lean; ZTL Trolley.lean; phiLean Trolley.lean (a utilitarian
  model in which pulling the lever is obligatory); SituationistAI ETH_03.lean (every rule meeting
  three adequacy conditions agrees with a "doctrine of the redirected threat") and MND_26.lean.
- A0074-A0075, comparison: formal-logos describes four scenarios as causal graphs and lets each
  principle govern a permissibility assignment; A0074-A0075 take the case facts (`kills`, `alt_kills`,
  `means`, `fewer`, `deflects`, `infringes`) as stipulated predicates of five acts, with Foot's
  driver added and the transplant kept. Shared verdicts agree: double effect gives switch yes,
  footbridge no (formal-logos `doubleEffectTriad`, here `dde_common_verdicts`); the footbridge
  verdict excludes the numbers principle (`footbridgeVerdictExcludesAC`, here
  `numbers_footbridge_inconsistent`); the switch verdict excludes a ban on killing
  (`switchVerdictExcludesCausalNoKilling`, here `bystander_refutes_thesis_one`, with Foot's
  narrower thesis (I) that killing one is worse than letting five die); on the loop the causal
  reading of double effect forbids and redirection permits (`doubleEffectLoop`, here
  `loop_refutes_means_ban` and `thomson_1985_verdicts`). formal-logos also has an intention
  reading of double effect that permits the loop; here `means` is Thomson's counterfactual test
  ("the agent needs the one"), so the loop counts as a means and the intention reading is not
  encoded. ZTL `bridges_refuted_pair` is `doing_numbers_inconsistent` with Foot's thesis in place of
  "no killing"; phiLean's utilitarian obligation to pull is the switch half of `numbers`. No
  divergence. New here: Foot's own two cases (`foot_driver_and_transplant`), Thomson's 1985 rights
  principle as stated on p. 1409, and the 2008 premise set.
- A0074-A0075 encoding: Foot 1967 was not read directly; her cases and her thesis are quoted from
  Thomson 1985 (Yale Law School open repository, read in full) and the SEP. Thomson 1976 and 2008
  were not read directly: 1976 is reported from the SEP and from Thomson 1985, which restates its
  argument; 2008 from the SEP ("Doing vs. Allowing Harm", Sec. 3) and from Rechnitzer, "Turning the
  trolley with reflective equilibrium" (Synthese 200, 2022, open access), which quotes its
  principles with pages. The SEP entry "Doctrine of Double Effect" gives Thomson 2008 as pp. 201-12;
  Crossref and the SEP entry "Doing vs. Allowing Harm" give 36(4), pp. 359-374, used here. Double
  effect is encoded by two clauses: a death intended as a means is forbidden, a death foreseen as a
  side effect is permitted when the act ends in fewer deaths (proportionality); its condition on
  the act itself is assumed met in every case. Who has which duty (the driver's special
  responsibility, Thomson 1985, p. 1397) is not encoded, nor is Kamm's "five on each track" case.
  The abortion files of tollens-debates use the same distinctions: killing versus letting die (`Debates/Abortion/Phase2Thomson.lean`,
  KL1-KL3) and double effect on craniotomy (`Debates/Abortion/Phase2Additional.lean`, DE1).
- A0076-A0077 encoding: systems are a type, `runs`, `formal`, `semantics`, `mind` predicates, and each
  claim of the form "X is (not) sufficient for Y" is the Core `Sufficient`. Searle's premise that
  programs are "entirely defined by their formal structure" is encoded as "whatever has the formal
  structure runs the program": the direction the syllogism needs. The 1984 premise "Brains cause
  minds" is used only for the second conclusion, which is not formalized. Searle's answer to the
  systems reply is encoded with an inheritance premise from part to whole, as in formal-logos
  (`UnderstandingInherits`); the virtual mind model makes it fail. Dennett's commentary (BBS 1980,
  pp. 428-430) and Hofstadter's (p. 433) were read in the BBS issue; Consciousness Explained (1991)
  and The Mind's I (1981), which reprints Searle's article with Hofstadter's reflections, were not
  read directly (lending copies only). The SEP lists Dennett among those who pressed the systems
  reply and among those who endorsed versions of the robot reply.
- A0078 encoding: Turing does not write "if a machine passes, it thinks"; he replaces the question
  and predicts usage (p. 442). The SEP lists four readings of the test (necessary and sufficient,
  logically sufficient, defeasible criteria, probabilistic support); A0078 takes the logically
  sufficient one for the inconsistency and shows that the nomic reading is consistent with the
  room. Jefferson's argument is encoded through Turing's own paraphrase ("the only way by which one
  could be sure that a machine thinks is to be the machine"), not through Jefferson's 1949 lecture,
  which was not read. Lovelace's "originate" is encoded as "does something not ordered or taught";
  Turing's further reply, that machines surprise him, is not formalized. Turing 1950 is quoted from
  the Internet Archive scan of Mind (pp. 433-460).
- A0079-A0086, prior formalizations (searched 2026-12-07): the GitHub repository search ("tractatus
  lean": 2, ckitidle/lean-tractatus-logico-philosophicus and safix-afk/lean-wittgenstein; "tractatus
  isabelle" and "tractatus coq": 0; "wittgenstein formalization": the same 2; "kripkenstein": 0;
  "quus": 28, none about Kripke's argument; "private language argument": 12, among them
  lawrenceteo/CF-Entry-0001, a Mathlib statement about projections onto subspaces that its README
  calls a refutation of the argument, not a formalization of its premises; "rule following
  wittgenstein": 1, a machine learning paper's code; "wittgenstein turing contradiction": 0;
  "paraconsistent lean": 3, none about the 1939 exchange); the GitHub code search was not available
  without an account (not run); the file tree of moritzbrantner/formal-logos (Lean 4), searched for
  Wittgenstein, rule, private, criterion, self-application, explosion; the arXiv API (tractatus and
  formalization: 1, unrelated; kripkenstein: 0; quus: 0; "private language" and wittgenstein: 0;
  wittgenstein, turing and contradiction: 0; "rule following" and wittgenstein: 5, none
  machine-checked; wittgenstein and lean: 0); OpenAlex (Kripke quus formal; private language
  argument formal logic; Wittgenstein paraconsistent contradiction Turing; self-refutation
  Tractatus 6.54: nothing machine-checked among the top results; the two papers on the 1939
  exchange used here). Read: ckitidle's README, its classification table (526 propositions; 4.003,
  6.53 and 6.54 classed "elucid" and outside the formalization; 4.06 formalized as a theorem that an
  elementary proposition is true just when the state of affairs it depicts obtains) and its notes on the ladder ("the
  formalization treats them as meaningful propositions", and records this as a premise of the
  whole project); safix-afk's single Lean file (a placeholder, no formalization); formal-logos
  TruthCore/German/Wittgenstein/RuleFollowing.lean with
  TruthCore/Results/Wittgenstein/InterpretationRegress/Solution.lean,
  TruthCore/Logic/CorrectionCriterion.lean with its research note
  docs/notes/wittgenstein-criterion-and-correctness.md, TruthCore/Logic/SelfApplication.lean and
  TruthCore/Results/Logic/Verificationism/SelfApplication/Solution.lean; formal-logos's reading
  record of the Tractatus says that 6.53-6.54 were left to a later item and that no Lean module
  was built for them.
- A0079-A0086, comparison. A0079: formal-logos's self-application schema (`Norm.selfApplication`,
  `not_holds_and_acceptable`: a norm whose own formulation is in its scope and fails its standard
  is not both holding and acceptable) is the same theorem as Core `self_application`, with
  "acceptable" for the status claimed; its verificationist instance has the shape A0079 gives the
  Tractatus. No divergence; the Tractatus instance, the readings of A0080 and the Nietzsche link are
  new. A0083: formal-logos formalizes a different reconstruction of PI 201, the interpretation
  regress (no item is determined if each is determined only through a determined interpretation
  and interpretations do not go on without end); A0083 is Kripke's finite-record argument, which
  that module does not contain. The two agree on the shape of the way out: formal-logos's
  diagnostic reading drops "determined only through an interpretation", K57's primitive meaning
  model drops "reduction to the record". A0085: formal-logos's correctness criterion (an exact
  criterion on given data exists exactly when states with the same data agree on correctness) is
  an analytical profile, not the argument; with "the impression of following" as the data it
  gives K58's PI 202 form: if seeming and following can come apart on the same impression, no
  criterion on impressions alone is exact. No divergence. A0081-A0082: nothing machine-checked found
  on the 1939 exchange; the LP semantics is the one of A0058.
- A0079-A0080 encoding: "has sense" and "pictures a possible state of affairs" are two predicates
  with the criterion as a premise, so the theorem does not depend on any account of picturing.
  `book_not_pictures` is the premise that the book's propositions are about logical form and the
  world as a whole (4.12, 6.45), not elementary or empirical propositions; the doctrinal premise
  is taken for the criterion itself (`crit_true`), the minimal case. The traditional reading is
  not attributed to a single author: the SEP describes it as the readings that accepted "the
  existence of that which is unsayable"; Hacker's "Was he trying to whistle it?" (2000) was not
  read. Diamond 1988 was not read directly: it is quoted from its reprint in The Realistic Spirit
  (1991, p. 181) as given by Boongaling (Principia 24, 2020, open access), with Bronzo's three
  commitments (2012). The Tractatus is quoted in the Ogden translation from Klement's side-by-side
  edition.
- A0081-A0082 encoding: the Lectures on the Foundations of Mathematics (1976) were not read directly
  (lending copies only); the quotations of LFM 209, 211, 212, 217, 218 and 220 are taken from
  Berg Matthiasson 2020 and Vanrie 2024, both read in full in their open access versions. The
  notes are students' notes (Bosanquet, Malcolm, Rhees, Smythies), not text written by
  Wittgenstein or Turing. `holds` is a valuation of the sentences of the calculus in the world it
  is applied to; Wittgenstein's dilemma of LFM 212 (a wrong natural law, or a mistake in
  calculation) and Chihara's third possibility (an unsound calculus) are reported, not formalized.
  Vanrie's reading (Wittgenstein scrutinizes what Turing's claim means, rather than denying it)
  is reported on the page; the verdicts do not decide between it and Berg Matthiasson's.
- A0083-A0084 encoding: a function is `Nat -> Nat -> Nat`; a record of past use is a finite list of
  computations (x, y, answer); `Fits` says a function gives every recorded answer. The deviant
  function of `finite_record_underdetermines` is quus generalized: equal to the given function on
  every pair below a bound that exceeds every recorded argument, different from it on the pair
  (bound, bound). `uniqueness` is stated pointwise (two meant functions agree on every
  argument), which avoids function extensionality. Kripke's replies are quoted from the 1982
  Harvard edition (Internet Archive scan), pages as printed. Whether the argument is
  Wittgenstein's, and Kripke's sceptical solution (assertibility conditions and the community),
  are not formalized.
- A0085-A0086 encoding: `check r` is a primitive predicate ("there is a check of r independent of the
  impression of following it"); the PI 202 form replaces it with occasions on which seeming and
  following can come apart. The SEP authors read 258 as being about the meaning of the sign, not
  about memory or checking, and reject the Orthodox reading; the verdicts hold for the Orthodox
  premises only. PI is quoted from the revised fourth edition (Anscombe, Hacker and Schulte,
  2009, Internet Archive scan). Ayer 1954 and Kenny 1973 were not read directly: Kenny is quoted
  from the SEP. The link with the cogito (A0053) is that both rest on first-person access the
  speaker cannot be wrong about; K26's theorems are not used.

## Lean files

- `Proofs/Classics/GoedelOntological.lean` - A0028, A0029: Goedel's ontological argument, Scott's variant
  (valid in logic KB, consistent, modal collapse; a countermodel in K) and Goedel's original
  definition of essence (inconsistent in K). An independent reproduction from the published axioms;
  a Lean 4 port of the Isabelle/HOL study also exists (Benzmueller, arXiv:2609.26806), see `classics/README.md`.
- `Proofs/Classics/Condorcet.lean` - A0030: Condorcet's paradox (computed).
- `Proofs/Classics/Anselm.lean` - A0031: Anselm's argument (Proslogion II) in the Oppenheimer-Zalta
  reading, the Prover9 simplification (valid only with "greater than" atomic: a countermodel
  without it, as Blumson found) and Rushby's PVS premises; A0032: Gaunilo's island, same valid form,
  blocked by the no-maximum premise.
- `Proofs/Classics/Aquinas.lean` - A0033: the Prima via (valid with the regress premise as
  well-foundedness; an infinite chain without it; no uniqueness); A0034: the Tertia via (the step
  to "at some time nothing existed" invalid, a quantifier shift; valid with finitely many
  things, beginnings and an infinite past; the regress of caused necessities decisive); A0035:
  Hume, Dialogues Part IX (an infinite chain is consistent, the whole need not have a cause
  when every part has one, the material universe as the necessary being is consistent with
  the Tertia via's premises). New work, not calibration: see `classics/README.md`.
- `Proofs/Classics/Kant.lean` - A0036: the Formula of Universal Law, practical contradiction
  reading: the lying-promise maxim prohibited (valid; each premise decisive; the premises
  have a model where the honest promise passes), the same verdict as Singh's Isabelle
  formalization; A0037: Constant's murderer at the door, "never lie", "protect the innocent"
  and "the truth betrays" inconsistent, with three consistent models (Kant 1797 keeps "never
  lie", Constant drops it, Kant's second line questions the case); A0038: the same act under
  two descriptions gets two verdicts (a model).
- `Proofs/Classics/Descartes.lean` - A0039: Meditation V, valid when existence is a predicate of
  objects of thought; A0040: with existence as the quantifier (Kant), the definitional premise
  gives only "if a supremely perfect being exists, it exists necessarily"; the unconditional
  conclusion has a countermodel.
- `Proofs/Classics/Spinoza.lean` - A0041: Ethics I, P5, P7, P11 (first proof) and P14 valid from
  named premises; each of P7, P11, P14 needs one premise not among Spinoza's definitions and
  axioms (every thing has a cause; a God is among the things conceived; every substance has an
  attribute), P5 needs two readings of attribute; Axiom 7 unused; countermodels for
  these three premises and for the two readings of attribute (one of them in A0042), none for the
  readings of Def. 1, Def. 3 and Ax. 4. A0042: Leibniz's objection to P5 (attributes c, d and d, e)
  is a consistent model, blocked only by "each attribute expresses the whole essence".
- `Proofs/Classics/Evil.lean` - A0043: Leibniz's best of all possible worlds, valid, with "a best
  world exists" decisive (a countermodel with no maximum) and, in Leibniz's stronger reading,
  "no best world" inconsistent with creation; A0044: Mackie's triad with his two additional
  premises (and "a world without evil is possible") inconsistent; A0045: Plantinga's free will
  defense, a consistent model that falsifies "no limits" and the unqualified elimination
  premise (restricting "no limits" alone is not enough); A0046: "much evil, so not the best"
  invalid, valid with a comparison premise that contradicts A0043. The evidential problem of evil
  is outside the verdict vocabulary.
- `Proofs/Classics/Paley.lean` - A0047: Paley's watch as a deduction, valid, the universal premise
  "whatever shows adaptation has a designer" decisive (the watch alone does not reach nature);
  A0048: as an inference to the best explanation, valid only if design beats every rival, invalid
  with Darwin's natural selection as a candidate that explains adaptation as well; A0049: Hume, the
  premises consistent with many designers and with an imperfect one, and, if the designer's mind
  is itself adapted, inconsistent with "no infinite regress".
- `Proofs/Classics/Pascal.lean` - values with an infinite top; A0050: the wager valid under the rule
  "do the act of strictly maximum expected value" for any positive probability, the infinite
  reward and the positive probability decisive; A0051: two gods promising infinite rewards, no bet
  strictly best, the rule selects nothing without a tie-breaking premise; A0052: Hajek's mixed
  strategies, any positive chance of wagering gives infinite expected value, so wholehearted
  wagering is not favoured.
- `Proofs/Classics/Cogito.lean` - A0053: "I think, therefore I am" valid in classical logic, where
  it needs no premise at all because the name "I" is presupposed to denote; invalid in a free
  logic (a non-denoting name of which "thinks" holds); valid there with Principles I.10 "in order
  to think one must exist", which in the negative free logic of Core is "thinks is atomic"; A0054:
  Lichtenberg, "thinking occurs" does not give "there is a thinker" (thoughts and no subject)
  without "every thought has a thinker", and even with it not one subject of all thoughts
  (quantifier shift); A0055: Kant's first paralogism, valid if "subject" has one sense, invalid
  with the real subject in the major and the logical subject of thought in the minor
  (equivocation, Core), valid only with a bridge premise; A0056: Hintikka, "I do not exist" is
  false whenever uttered, given "whoever utters exists", not false for logic alone, and it shows
  that the utterer exists, not that it is a substance.
- `Proofs/Classics/Hegel.lean` - A0057: the empty formalism objection (Philosophy of Right, par. 135
  remark, as reconstructed by Freyenhagen 2011): on the encoding of A0036, "there should be no
  private property" and theft described without the institution pass the universalization test;
  theft is prohibited only with the content premises "owning presupposes property" and "universal
  theft abolishes property" (the proof is K9's), and the same act under two descriptions gets two
  verdicts (as in A0038); A0058: explosion is valid in classical logic, and in Priest's LP (three
  values) a contradiction holds without everything holding, the countermodel published in the SEP;
  reading Hegel as a dialetheist is Priest's interpretation, contested by others.
- `Proofs/Classics/Nietzsche.lean` - A0059: the eternal recurrence of the notes (WP 1066), finitely
  many states, infinite time and a deterministic law give a recurring state and a series that
  repeats for ever (pigeonhole, proved in core Lean); invalid without finitely many states (Simmel
  1907: three wheels, finitely many elements, the aligned configuration never returns), and the
  present state need not return; a Mathlib formalization of the same two verdicts exists and
  agrees; A0060: from "originated from motive M" to "not valid" invalid (Gay Science 345), valid
  with a bridge premise (Leiter's reading through effects), the epistemic reading (Kail) gives
  only "unjustified"; A0061: "every claim is an interpretation and none is true", claimed true, is
  inconsistent; the weaker "no claim is true independently of a perspective" is consistent
  applied to itself.
- `Proofs/Classics/Frege.lean` - A0062: Basic Law V, with extensions as objects of the same
  domain, is inconsistent (Frege's first derivation, the diagonal concept of Core), already its
  half Vb, and Russell's class follows from the Law of Extensions; Va alone has a model; the
  predicate version of Russell's letter is inconsistent with unrestricted comprehension; A0063: with
  extensions one type up Basic Law V has a model, and mapping concepts back injectively restores
  the paradox; Frege's amendment V' blocks self-membership, has a model with one object and none
  with two (the published verdict of Quine and Cook, reproduced for two objects and for every
  domain with an injective map moving every object).
- `Proofs/Classics/Intuitionism.lean` - A0064: with the excluded middle, double negation
  elimination and existence by cases are valid (in Lean they use `Classical.choice`), and natural
  deduction with the excluded middle (NK) does not derive falsum; A0065: without it (NJ) the excluded
  middle, double negation elimination and the proof by cases are not derivable (countermodel: the
  three-element Heyting chain), while "not not (p or not p)" is derivable with no axiom.
- `Proofs/Classics/Foreknowledge.lean` - A0066: "God foreknows that I will do A, so I necessarily do
  A": invalid with infallibility as the necessity of the consequence (countermodel in S5, Core),
  valid with the necessity of the consequent, with God's knowledge immutable (Luther) or with the
  necessity of the past, by axiom K; with alternate possibilities, not free; A0067: Boethius's
  conditioned necessity does not give simple necessity; foreknowledge, infallibility and the
  ability to do otherwise are consistent (Erasmus: had Judas changed, God would have foreknown
  that), with God's foreknowledge not necessary; fixity with the ability to do otherwise is
  inconsistent (Ockham denies fixity). Mapping the authors to premises is an interpretation.
- `Proofs/Classics/Euthyphro.lean` - A0068: Socrates' argument (10a-11b) inconsistent with "holy" and
  "god-loved" the same property, consistent with them only coextensive; the dilemma "arbitrary
  or independent of God" valid given exhaustiveness, the will horn arbitrary if the will could have
  chosen otherwise; A0069: the third way (goodness grounded in God's nature) consistent, denying
  exhaustiveness; with the nature necessary no act against it is good in any world; if the nature
  could have been otherwise, arbitrariness returns.
- `Proofs/Classics/Contingency.lean` - A0070: Copleston's argument from contingency, valid with the
  principle of sufficient reason applied to the totality of contingent beings and "no contingent
  being is its own reason" (a non-contingent being is the reason of all of them), and valid in the
  chain reading with no infinite regress (Core), invalid without it; A0071: Russell's replies, "the
  universe is just there" a consistent model that rejects the principle for the totality, the
  mother step a quantifier shift (Core), Copleston's rejoinder the step of the Tertia via (A0034);
  with every combination of existing things a possible world no being is necessary, inconsistent
  with Copleston's premises, which have a model with factual necessity.
- `Proofs/Classics/LeibnizClarke.lean` - A0072: Leibniz's shift argument, absolute space inconsistent
  with the contrastive principle of sufficient reason and God's choice, and separately with the
  identity of indiscernibles (Core); Clarke's reply (choice by mere will; two things exactly alike
  are still two) a consistent model; relational space consistent with both principles; A0073: Black's
  two spheres, a model against the identity of indiscernibles, weakly discernible; with "being
  identical to x" as a quality the principle holds trivially.
- `Proofs/Classics/Trolley.lean` - A0074: Foot's cases (the driver, the transplant) and the switch and
  footbridge; double effect gives the common verdicts, the numbers principle is inconsistent with
  the footbridge verdict, double effect together with the numbers principle is inconsistent; the
  common verdicts have a model. A0075: Thomson's bystander refutes Foot's thesis that killing is
  worse than letting die, the loop refutes a ban on using as a means, Thomson's 1985 principle of
  redirection gives the 1985 verdicts, her 2008 premise set forbids the switch as well.
- `Proofs/Classics/ChineseRoom.lean` - A0076: Searle's syllogism (programs are formal, minds have
  semantics, syntax does not suffice for semantics, so running a program does not suffice for a
  mind) is VALID; Strong AI with the room is inconsistent; Searle's internalized room with
  inheritance from part to whole. A0077: the systems reply, the virtual mind reply and the robot
  reply as consistent models, each rejecting a named Searle premise.
- `Proofs/Classics/Turing.lean` - A0078: Turing's criterion as a logically sufficient condition plus
  Searle's room premises is inconsistent; Turing's side and Searle's side each have a model; the
  nomic reading of the criterion is consistent with the room; Turing's replies to Jefferson
  (solipsism) and Lovelace (parity with what is taught).
- `Proofs/Classics/Wittgenstein.lean` - A0079: by the Tractatus' criterion of sense its own
  propositions are nonsensical (6.54), and with the criterion claimed as a truth the book is
  self-refuting (Core self-application, as in A0061); A0080: the resolute reading (elucidations, no
  truth claimed) and the traditional reading (nonsense that shows, showing kept apart from truth)
  are consistent, what is shown counted as true is not; A0081: Turing in 1939, classical explosion,
  Lewis's derivation through disjunctive syllogism, an explosive calculus with a hidden
  contradiction derives a falsehood about the bridge; A0082: in LP a contradiction holds without
  trivial consequences and disjunctive syllogism fails; A0083: Kripke's quus, every finite record of
  past use that fits a function fits two functions, and "no fact fixes what I mean" follows only with the premise that
  meaning reduces to that record; A0084: meaning as a primitive fact and the dispositional reply as
  consistent models; A0085: the private language argument on the Orthodox reading, and its PI 202
  form, VALID; A0086: the Cartesian reply (infallible first-person access) and a private check, each
  a consistent model rejecting a named premise.
