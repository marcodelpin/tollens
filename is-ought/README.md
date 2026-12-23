**English** | [Italiano](README.it.md)

# Is and ought - Hume's paragraph, Reid's reply and a barrier theorem

Status of the analysis: depth 3: 3 rows (criteria met on their own, of 3 rows: every premise sourced 3, objections and replies 3, calibrated against a published result 0); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root. Lean: `Proofs/IsOught/Hume.lean`, one block per row (A0149-A0151);
each row has a standalone snippet `is-ought/snippets/<id>.lean` and a negative control
`is-ought/controls/<id>_control.lean`.

Core Lean 4 only (version pinned in `lean-toolchain`). Method guide v8. Search level: 1 (each source below was opened, or is named
as not read). Hume's paragraph, the passage of Reid that answers it and the sections of Restall and
Russell used here were read whole; two well-known replies, Prior 1960 and Searle 1964, were not obtained, so they
have no row and no verdict.

In the last paragraph of Treatise 3.1.1 Hume observes that authors of systems of morality pass from
propositions joined by "is" to propositions joined by "ought" without giving a reason, and adds that
it "seems altogether inconceivable, how this new relation can be a deduction from others, which are
entirely different from it". He draws two consequences: attention to this step "wou'd subvert all
the vulgar systems of morality", and it lets us see that the distinction of vice and virtue "is not
founded merely on the relations of objects, nor is perceiv'd by reason". The rows below separate the
step from the consequences. A verdict says what follows from which premises; it never says which side
is right.

## How to read this page

- `IO1`, `IO2`, `IO3`: the theorems of A0149, A0150 and A0151, in page order. F-numbers are sources.
- VALID means "follows from the premises", not "true". INVALID means that the premises can hold while
  the conclusion fails; the evidence is a countermodel. INCONSISTENT means that the claims together
  imply False; it does not say which one has to go.
- `[moral premise]`, `[definition]`, `[inference rule]`, `[Hume's premise]`, `[Reid's premise]`: the kind
  or the holder of a premise, in the comments of the snippets. `[fact, stipulated]`: a fact the case
  assumes, not asserted by this page.
- RECONSTRUCTED: added by this page so that the argument follows; no source states it in those words.
  A verdict that rests on such a premise carries the mark `+`.
- A witness is a model in which all the premises of a VALID theorem hold together, so that the verdict
  does not rest on premises that contradict each other.

## The premise sets

| id | argument | verdict (Lean) | premise that decides |
|----|----------|----------------|----------------------|
| A0149 | Hume 1740, Treatise 3.1.1.27: from the being of a God and an observation concerning human affairs to "this act ought to be done" | INVALID from the facts alone: the same two facts about the same act are compatible with its being one that ought to be done and with its not being one (`IO1_facts_alone_countermodel`); VALID with the bridge premise named, mark `+` (`IO1_with_bridge`) | the bridge premise "if a God exists, every act with the observed feature ought to be done", a moral premise RECONSTRUCTED here; the reply of A0150 says where such premises may come from |
| A0150 | Reid 1788, essay V, chapter VII, reply to Hume's demand for a reason why "ought" should be a deduction from other relations; applied here to the second consequence Hume draws, that vice and virtue are not perceived by reason | VALID: Hume's conclusion from his premises, mark `+` (`IO2_hume_not_by_reason`); INVALID: the same conclusion without the premise on what reason discovers (`IO2_first_principles_countermodel`); VALID: Reid's conclusion that moral truths are perceived by reason, from his premises, mark `+` (`IO2_reid_by_reason`); INCONSISTENT: Hume's three premises with one self-evident first principle of morals, mark `+` (`IO2_where_they_part`); one sense of "reason" is used for both authors; Reid says that Hume's is narrower | `twoKinds`, that reason discovers only relations, matters of fact, and what is deduced from them, which Hume states without the last clause and which the reply is incompatible with; `selfEvident`, that the first principles of morals are perceived without deduction, which Reid states and Hume's premises exclude |
| A0151 | Restall and Russell 2010, answer to the objection that logic itself crosses from "is" to "ought": sentences sorted by what happens when a model is extended with further worlds | VALID: the barrier theorem (`IO3_barrier`); VALID: no set of fact sentences that can be true together entails an "ought" sentence (`IO3_facts_never_give_ought`); VALID with no premise: the mixed sentence "fact, or ought" is neither preserved nor fragile (`IO3_mixed_outside_barrier`), and the bridge sentence "if fact, then ought" is not a fact sentence (`IO3_bridge_not_factual`) | the definitions of "fact sentence" and of "fragile", and the condition that the premises can be true together; the definition of a model carries one more condition, that at least one world is ideal |

### Premises in words and their sources

- **The facts and the bridge (A0149)**: Hume 1740 (F0178), 3.1.1.27, names the two kinds of starting
  point, "the being of a God" and "observations concerning human affairs"; both are stipulated in the
  case. He names no bridge: the bridge premise is RECONSTRUCTED, the simplest one that makes the step
  valid. Other bridges would do as well; the row does not say that this one is the bridge of any author.
- **Hume's premises (A0150)**: `twoKinds` is 3.1.1.18 (F0178): "the operations of human understanding
  divide themselves into two kinds, the comparing of ideas, and the inferring of matter of fact", "nor is there any third operation"; the
  clause "and what is deduced from them" is RECONSTRUCTED: it lets reason reach more than Hume's words do,
  and it is why `noDeduction` is needed;
  `newRelation` is 3.1.1.26 and 3.1.1.27, where morality "consists not in any matter of fact,
  which can be discover'd by the understanding" (Hume adds that vice is a matter of fact as "the object of
  feeling, not of reason"), and
  "ought" is a relation "entirely different" from the others; `noDeduction` is 3.1.1.27, stated there as
  what "seems altogether inconceivable" and here without the "seems".
- **Reid's premises (A0150)**: Reid 1788 (F0179), essay V, chapter VII: "The first principles of morals are
  not deductions. They are self-evident; and their truth, like that of other axioms, is perceived
  without reasoning or deduction. And moral truths, that are not self-evident, are deduced, not from
  relations quite different from them, but from the first principles of morals." That this is the work of
  reason is read from a line that follows shortly: "by reason, we are to judge of what we ought to do,
  as well as of what we ought to believe". These give `selfEvident` and `deduced`; `carries`, that deduction carries what reason perceives from premise to
  conclusion, is RECONSTRUCTED.
- **Preserved, fragile, fact sentence, ideal world (A0151)**: Restall and Russell 2010 (F0180),
  Definitions 3 and 4, Theorem 5 and section 5.4, first version of Hume's law. The models here are a
  subclass of theirs: the ideal worlds are the same seen from every world. A countermodel in the
  subclass is a countermodel in the whole class. "Fact sentence" is narrower here than their
  "normatively particular": it is a sentence whose truth depends on the actual world's facts alone.
  The premises of the theorems are `satisfiable` (the premises can be true together), `preserved`,
  `fragile`, and `factual` (every premise is a fact sentence).

### Witnesses

- A0149: `IO1_bridge_model`, one act, all three premises true.
- A0150: `IO2_hume_model` for Hume's premises, with two moral claims present; for Reid's premises the
  countermodel `IO2_first_principles_countermodel`, which satisfies them all and also grants Hume
  `newRelation` and `noDeduction`.
- A0151: `IO3_fact_ought_model`, one fact sentence as premise and one "ought" sentence as conclusion.

## What each row answers

**A0149.** *Question*: do the facts Hume lists settle what ought to be done? *Argument*: two facts, then
an "ought"; the second theorem adds the bridge. *Shows*: without a premise that contains "ought", the
same facts go with either answer; with the bridge the step follows, and rests on two stipulated facts
and one reconstructed moral premise (mark `+`). *Open*: whether any bridge is true, and how it would
be known. The systems Hume describes may hold a bridge and leave it unsaid; he asks that it
be "observ'd and explain'd", and "that a reason should be given". Naming the bridge meets only the first
point; it neither explains nor justifies it.

**A0150.** *Question*: if no "ought" is deduced from an "is", does it follow that reason does not perceive
right and wrong? *Argument*: Hume's three premises on one side, Reid's three on the other. *Shows*:
each conclusion follows from its own premises; Reid grants that the first principles of morals are not
deduced from anything else, so he refuses Hume's demand for a reason for the step of A0149
("This is to demand a reason for what does not exist"), and the two sides part on `twoKinds` against
`selfEvident`. Reid does not discuss `twoKinds` in this passage. What Lean shows
is that it must go if `selfEvident`, `newRelation` and `noDeduction` are all kept and some first
principle is a moral claim; it does not say which of them to give up. *Open*: whether any moral principle is self-evident (the reply needs this), and whether
reason has only the two operations Hume lists (his conclusion needs this). Hume argues for his
premises in the rest of 3.1.1; those arguments are not formalized.

**A0151.** *Question*: is "no ought from an is" a truth of logic? *Argument*: a sentence is preserved if it
stays true when worlds are added, fragile if, whenever it is true, some addition makes it false; facts are
preserved, "it ought to be that p" is fragile, because an ideal world without p can be added. *Shows*:
for sentences sorted this way the barrier is a theorem, and rests on definitions only. *Open*: whether
the sorting captures what Hume means by "is" and "ought"; see the next section.

## What a purely logical reading can and cannot settle

**Prior's case.** Restall and Russell report a dilemma from Prior 1960 (F0181, not read here). From any
fact A, logic gives "A or B ought to be", whatever B is. From "A or B ought to be"
together with "not A", logic gives "B ought to be". If the mixed sentence counts as an "ought" sentence, the
first step crosses from "is" to "ought"; if it counts as an "is" sentence, the second step does. So no division
of all sentences into two kinds, with "not A" on the side of A, keeps the law without exception.

**What logic settles.** A0151 gives a law that survives the case, by using three kinds: the mixed sentence is
on neither side, and the law does not speak of it. Premises that contradict each other are also set
aside, since they entail every sentence, "ought" sentences included. And a bridge "if A, then B ought
to be" is not a fact sentence in this sorting: adding it as a premise takes the argument outside the law,
which is why A0149 with its bridge is no exception to it.

**What logic does not settle.** That the first step of Prior's case is valid gives nobody a reason to do
anything: "A or B ought to be" is true because A is. Logic does not say whether a bridge is true, whether
it is known by reason (A0150), or whether a bridge can hold by the meaning of words alone.

**Searle's promise.** That last question is the one raised by Searle 1964 (F0182, not read here), who is widely
reported to go from "Jones uttered certain words" to "Jones ought to pay" through the institution of
promising. In the terms of this page such an argument needs bridges such as "whoever promises is under an obligation";
it answers Hume if they are true by the meaning of "promise", and is a case of A0149 with a moral bridge if they are not. No
verdict is given, because the text was not read.

## The bridge role in other domains

In these existing rows a `[moral premise]` does the work of the bridge in A0149: it joins a factual
premise, sometimes together with moral ones, to a verdict on an act or to a moral status. The conditions
are abridged here. Checked in the snippets; nothing is changed there.
The rows are in the repository [tollens-debates](https://github.com/marcodelpin/tollens-debates).

- Abortion: A0001 (`qualifiedNorm`: from "kills an innocent" and "not necessary to save a life" to "not
  permissible").
- End of life: A0119 (P5 and M1: from "kills" to "not permissible"; `request`, on the other side, from "kills at
  request" to "permissible"), A0120 (`refusal`), A0121 (`doubleEffect`, `ddeSide`), A0122 (`complicity`,
  `autonomy`).
- Animal ethics: A0136 and A0142 (status exactly when a capacity reaches a threshold), A0140 (the same with
  potential capacity).

The list shows a role, not a defect: in each row the premise is declared, on both sides alike.

## Comparison with another formalization

The file `Ought.lean` of https://github.com/rravvenu-bot/Lean-PHI (directory `LeanPhi/Hume/`) was read after the
statements above were written; nothing was copied from it.

- **Agreement.** Its `bareFacts` says that a condition on facts alone allows two opposite evaluations of
  the same case, the point of A0149. Its `earlierFork` derives "not by reason" from Hume's division into two
  operations and the exclusion of both, the structure of `IO2_hume_not_by_reason`, where being deduced from a
  fact is a third case, excluded by a premise of its own.
- **Difference.** It works through a promise-like example with two bridges, from words to a promise and
  from the promise to what is due, and shows that neither can be dropped; this page gives that example no row
  (see "Searle's promise"). It has no counterpart of Reid's reply or of the barrier theorem.
  No disagreement on a verdict was found.

## What core Lean cannot express faithfully

- **"Deduction" in Hume.** A0150 treats "deduced from" as a relation between single claims, left
  undefined; Hume's word may cover any inference, not only a logical one. Deduction from a principle
  together with facts is written as deduction from the principle.
- **"Perceived by reason".** It is one predicate for both authors. Reid says in the same chapter of Hume:
  "When he is not, by custom, led unawares to speak of reason like other men, he limits that word to signify
  only the power of judging in matters merely speculative". If that is right,
  the inconsistency of `IO2_where_they_part` is in part about the word "reason".
- **Other readings of the paragraph.** On some readings Hume asks only for an explanation and does not
  deny that one can be given. A0149 fits that reading too; `noDeduction` in A0150 does not.
- **Obligation.** "Ought" in A0151 is truth at every ideal world, about states of affairs; duties of a
  person to another person are not modelled.

## Sources

- F0178: Hume 1740, A Treatise of Human Nature, 3.1.1, paragraphs 18, 26 and 27; read at
  https://davidhume.org/texts/t/3/1/1
- F0179: Reid 1788, Essays on the Active Powers of Man, essay V, chapter VII; the passage that quotes and
  answers Hume's paragraph, read in the 1843 edition, https://archive.org/details/essaysontheactiv00reiduoft
- F0180: Restall and Russell 2010, "Barriers to Implication", in Pigden (ed.), Hume on Is and Ought, 243-259;
  read in the authors' open copy,
  https://consequently.org/papers/barriers.pdf; the pages of the printed version were not compared.
- F0181: Prior 1960, "The Autonomy of Ethics", Australasian Journal of Philosophy 38, 199-206. Not read: no open
  copy listed under its DOI in an open-access index; behind the publisher's access.
- F0182: Searle 1964, "How to Derive 'Ought' from 'Is'", The Philosophical Review 73, 43-58. Not read: no open
  copy listed under its DOI, none among the web snapshots tried; the reprint in Hudson (ed.), The Is-Ought
  Question, on archive.org needs a loan.

## Checklist (Method guide v8, rule 5.3)

| rule | answer |
|---|---|
| 1.1, 4.11 | yes: the passages used are named and were read whole |
| 1.2 | n/a: units are cited by Hume's own paragraph numbers |
| 1.3, 1.5, 2.5, 4.5, 5.2 | n/a: published texts, no discussion |
| 1.4 | in part: no stake of the analyst was declared; formalization and text were written with AI assistance |
| 2.1 | yes: each position cites its source id |
| 2.2, 2.3 | yes: every premise tagged, every added one marked RECONSTRUCTED |
| 2.4 | yes: readings named under "What core Lean cannot express faithfully"; only one is formalized |
| 2.6 | n/a: no study is used |
| 2.7, 2.8 | n/a: the only facts are stipulated by the case |
| 2.9, 2.10 | yes: search level 1; two sources not read, with what was tried |
| 3.1, 3.2 | yes |
| 4.1, 4.2, 4.3, 4.4 | yes; the five fields are given per row |
| 4.6 | n/a: no count of a group is claimed |
| 4.7 | yes: A0150 names the crux, `twoKinds` against `selfEvident`; it is a claim about reason, argued, and may stay open |
| 4.8, 4.10 | n/a: plain Markdown page, no colour and no print layout |
| 4.9 | yes: mark `+` on the four verdicts with a reconstructed premise or clause |
| 5.1 | human review: none yet; the authors cannot be asked, or were not |
| 5.3 | yes |

## How to verify

```
bash verify.sh                          # all tables, the is and ought table among them
lean is-ought/snippets/A0150.lean       # one row
lake build                              # the whole library, Proofs/IsOught/Hume.lean included
```
