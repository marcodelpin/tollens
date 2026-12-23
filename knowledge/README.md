**English** | [Italiano](README.it.md)

# What we can know - Hume on induction and the Cartesian circle

Status of the analysis: depth 3: 3 rows, 2: 1 (criteria met on their own, of 4 rows: every premise sourced 4, objections and replies 3, calibrated against a published result 0); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root. Lean: `Proofs/Knowledge/Classics.lean`, one block per row
(A0156-A0159); each row has a standalone snippet `knowledge/snippets/<id>.lean` and a negative
control `knowledge/controls/<id>_control.lean`.

Core Lean 4 only (version pinned in `lean-toolchain`). Method guide v8. Search level: 1 (each source
below was opened). Passages analysed: Hume, Treatise 1.3.6, paragraphs 1-12, and Enquiry section 4, part II, read whole;
Reichenbach, section 39, with the summary of Hume in section 38; the paragraphs of Meditations III and V, of the
Second and Fourth Objections and of the Replies that are named under "Sources", not those works as a whole.

Two short classics on what we can know. Hume asks what takes us from the cases we have observed to one we have
not, and argues that no argument can supply the missing step. Arnauld asks Descartes how he can prove
God by clear perception and then trust clear perception because of God. Each has a reply, given here from
its own text: Reichenbach's to Hume and Descartes's to Arnauld. A verdict says what follows from which
premises; it never says which side is right.

## How to read this page

- `KN1` to `KN4`: the theorems of A0156, A0157, A0158 and A0159, in page order. F-numbers are sources; T and E are
  Hume's Treatise and Enquiry, with paragraph numbers.
- VALID means "follows from the premises", not "true". INVALID means that a countermodel makes the premises true and the
  conclusion false. INCONSISTENT means that the premises together imply False; it does not say which one
  has to go. CONSISTENT means that a model makes them all true together; it does not say that they are true.
- `[Hume's premise]`, `[Reichenbach's premise]`, `[Descartes's premise]`, `[Arnauld's premise]`, `[definition]`: the holder or
  the kind of a premise, in the comments of the snippets. `[fact, stipulated]`: a fact the case assumes, not
  asserted by this page.
- RECONSTRUCTED: added by this page so that the argument follows, or a clause added to an author's premise; no source
  states it in those words. A verdict that rests on such a premise carries the mark `+`.
- A witness is a model in which all the premises of a VALID theorem hold together, so that the verdict
  does not rest on premises that contradict each other.
- "Uniformity": that the cases not observed resemble the observed ones. "The rule": that whatever is clearly
  and distinctly perceived is true.
- "Stage": a moment of the meditator's inquiry; stages are numbered from a first one,
  which is an assumption of this page (see "A first stage").

## The premise sets

| id | argument | verdict (Lean) | premise that decides |
|----|----------|----------------|----------------------|
| A0156 | Hume, Treatise 1.3.6 and Enquiry 4: from the bread eaten in the past, which nourished, to the bread not yet eaten | INVALID from the observed cases alone (`KN1_observed_countermodel`); VALID with the premise that the unobserved cases resemble the observed ones (`KN1_with_uniformity`); INCONSISTENT: that premise read of every feature whatever, with one thing observed and one not, mark `+` (`KN1_uniformity_for_every_feature`); CONSISTENT: any two of those three (`KN1_two_of_three_models`) | `uniformity`, for the pair of features in question; Hume names it and does not hold it to be provable |
| A0157 | Hume, Enquiry 4.18-4.21 and Treatise 1.3.6.4-7: no argument proves uniformity; Reichenbach 1938, section 39, reply to Hume: the rule of induction can be justified without proving its conclusion true | VALID: no argument proves uniformity (`KN2_no_argument_for_uniformity`); CONSISTENT: the other premises with an argument from experience that supposes uniformity and proves it, once `noCircle` is left out (`KN2_circle_allowed_model`); VALID: if there is a limit of a frequency and any method leads to it, the rule of induction does (`KN2_rule_finds_limit`); INVALID: that the value posited now is near the limit (`KN2_present_value_countermodel`) | for Hume `noCircle`, that an argument that supposes uniformity does not prove it, with his division of arguments in two kinds; for Reichenbach what counts as justifying a rule, which is said in words and is not a premise |
| A0158 | Arnauld, Fourth Objections, against Descartes: sure of the rule only because God exists, sure of God only by clear perception | VALID: nobody is ever sure that God exists, nor of the rule, mark `+` (`KN3_no_certainty`); INCONSISTENT: the same two premises and someone who is sure that God exists, mark `+` (`KN3_circle`); CONSISTENT: every set got by leaving out one of the three (`KN3_sure_of_theorem_model`, `KN3_one_left_out_models`), and all three when the inquiry has no first stage (`KN3_endless_stages_model`) | none alone: each of the three, and a first stage, is needed for the contradiction, and the verdict does not choose among them; the reply of A0159 concerns `ruleBeforeGod` |
| A0159 | Descartes, Fourth Replies (with the Second), reply to Arnauld: what we clearly perceive now is distinguished from what we remember having clearly perceived | VALID: attending to the proofs one is sure of God without being sure of the rule first (`KN4_present_without_rule`); VALID: after that, what is remembered as clearly perceived is certain, mark `+` (`KN4_remembered_after_god`); INVALID: the same, if memory needs a certainty of God that holds at that very moment (`KN4_remembered_now_countermodel`); INVALID: from being sure that God exists to God's existing (`KN4_sure_not_true_countermodel`); VALID with the rule itself as a premise (`KN4_true_with_rule`) | `presentSure`, that whoever clearly perceives something, while attending to it, is sure of it, which speaks of certainty and not of truth |

### Premises in words and their sources

- **The step and the missing premise (A0156)**: E 4.16 (F0190): "The bread, which I formerly eat, nourished me; that
  is, a body of such sensible qualities, was, at that time, endued with such secret powers: But does it follow, that other
  bread must also nourish me at another time, and that like sensible qualities must always be attended
  with like secret powers? The consequence seems nowise necessary." This gives `experience`, `alike` and `untried`. `uniformity` is T
  1.3.6.4 (F0189): "If reason determin'd us, it wou'd proceed upon that principle, that instances, of which
  we have had no experience, must resemble those, of which we have had experience, and that the course of nature continues
  always uniformly the same." It is stated here for one pair of features, the look of the bread and its nourishing.
- **Uniformity of every feature (A0156)**: `everyFeature` is RECONSTRUCTED. It is the widest reading of the words
  "must resemble"; Hume does not state it. `seen` and `unseen` say only that one thing has been observed and one has not.
- **Hume's fork (A0157)**: `twoKinds` is E 4.18: "All reasonings may be divided into two kinds, namely demonstrative reasoning,
  or that concerning relations of ideas, and moral reasoning, or that concerning matter of fact and
  existence"; for the second kind E 4.19 says that "all our experimental conclusions proceed upon the supposition,
  that the future will be conformable to the past". `conceivable` is T 1.3.6.5: "We can at least conceive
  a change in the course of nature; which sufficiently proves, that such a change is not absolutely
  impossible." `noRefutation` is E 4.18: "whatever is intelligible, and can be distinctly conceived, implies no contradiction, and
  can never be proved false by any demonstrative argument or abstract reasoning", to which he adds "a priori".
  `experienceSupposes` is E 4.21: "It is impossible, therefore, that any arguments from experience
  can prove this resemblance of the past to the future; since all these arguments are founded on the supposition of that resemblance."
- **The circle (A0157)**: E 4.19: to prove uniformity by arguments regarding existence "must be evidently going in a circle, and taking
  that for granted, which is the very point in question". `noCircle` says this of uniformity only, as Hume does here and in the
  "therefore" of E 4.21; no law for every claim is used. The Treatise has a principle of this kind about causes: "The same principle cannot be both the cause and effect of another" (T 1.3.6.7).
- **Reichenbach (A0157)**: section 39 (F0191). `someMethod` and the conclusion: "if there is any method which
  leads to the limit of the frequency, the inductive principle will do the same". `someMethod` contains the limit, as his next words do: "if there is
  a limit of the frequency, the inductive principle is a sufficient condition to find it". `rule` is the procedure he describes: "we may
  continue our procedure and shall always consider the last" observed frequency "as our best value". `Settles` is his
  definition of a limit, with 1/d in place of his small number.
- **Arnauld (A0158)**: Fourth Objections (F0193): "The only remaining scruple I have is an uncertainty as to how
  a circular reasoning is to be avoided in saying: the only secure reason we have for believing that what we clearly and distinctly perceive
  is true, is the fact that God exists. But we can be sure that God exists, only because we clearly and evidently perceive that;
  therefore prior to being certain that God exists, we should be certain that whatever we clearly and evidently perceive is true."
  The first clause gives `ruleThroughGod`, the last `ruleBeforeGod`, for God only, as he states it. "Prior" is Arnauld's word in the last one
  (Latin "priusquam"); in the first clause the order in time is RECONSTRUCTED. The middle clause, that we are sure of God only by
  clear perception, is his ground for the last, which he draws with "therefore". The theorems take the last clause as a premise, so they do not need the
  middle one, and they do not test the "therefore". Arnauld voices a scruple and asks how the circle is to be avoided; that nobody is ever sure
  is the consequence this page draws from the two premises, not a claim of his.
- **A first stage (A0158)**: the stages are the natural numbers, so the inquiry has a first one. This is RECONSTRUCTED: neither
  author says it. With endless earlier stages the two premises are consistent with someone who is sure of God (`KN3_endless_stages_model`).
- **What Descartes says of the first clause (A0158)**: he repeats the two claims as his own in the Fourth Replies (F0194). In
  Meditation III (F0192) he says of the two truths, that God exists and that he is no deceiver: "without a knowledge of these two truths I do not see
  that I can ever be certain of anything". `reached` is Meditation V: "after I have recognised that there is a God".
- **The reply (A0159)**: Fourth Replies (F0194): "There I distinguished those matters that in actual truth we clearly perceive from those we remember to have
  formerly perceived. For first, we are sure that God exists because we have attended to the proofs that established
  this fact; but afterwards it is enough for us to remember that we have perceived something clearly, in order to be sure that it is true; but this
  would not suffice, unless we knew that God existed and that he did not deceive us." `presentSure` also
  has the Second Replies, where of matters perceived very clearly "when we attend sufficiently closely to the reasons on
  which our knowledge of them depends" Descartes says that "we cannot then be in doubt about them". `attended`, `later` and `recalled` are the
  situation the reply describes; `ruleNotYet` is Arnauld's: the meditator is not yet sure of the rule when he comes to God.
- **Once, or at that moment (A0159)**: "unless we knew" does not say when, and the texts allow both readings. `rememberedSure` reads it as "once, at an earlier stage"; this
  clause is RECONSTRUCTED from Meditation V: "after I have recognised that there is a God" (Latin "Postquam vero percepi Deum esse"),
  "although I no longer pay attention to the reasons for which I have judged this to be true, provided that
  I recollect having clearly and distinctly perceived it no contrary reason can be brought forward which could ever cause me to
  doubt of its truth". The other reading is the countermodel. For it there is number 4 of the Second Replies, to which the Fourth refer: the
  question there is whether we can have the same certainty of conclusions "during the time that we recollect that they
  have been deduced from first principles that are evident", and the answer is that "those possess it who, in virtue of their knowledge of God, are aware
  that the faculty of understanding given by Him must tend towards truth; but that this certainty is not shared by others" (Latin "qui Deum sic norunt ut intelligant"), in the present tense.
  The same passage then refers to the end of Meditation V.
- **The rule (A0159)**: `clearTrue` is Meditation III: "I can establish as a general rule that all things which I
  perceive very clearly and very distinctly are true"; Descartes writes there that "it seems to me that already" he can.

### Witnesses

- A0156: `KN1_uniform_model`, with one loaf eaten and one new.
- A0157: `KN2_hume_model` for Hume's five premises: in it a demonstration proves a theorem, and an argument from experience
  proves that the bread will nourish; `KN2_present_value_countermodel` also satisfies the premises of `KN2_rule_finds_limit`.
- A0158: `KN3_sure_of_theorem_model`, where someone is sure of a theorem and nobody of God or of the rule. The premises speak only of
  God and of the rule, so they leave open how one is sure of the theorem.
- A0159: `KN4_reply_model` satisfies the premises of the three VALID theorems together.

## What each row answers

**A0156.** *Question*: does it follow, from every loaf eaten so far having nourished, that the next will? *Argument*: the observed
cases say nothing of a loaf not yet eaten; add that the unobserved cases resemble the observed ones, and it follows. *Shows*: the
step needs a premise that is not among the observations. That premise cannot be taken for every feature
whatever: "has been observed" is a feature shared by all the observed cases and by none of the others. So whoever relies on
uniformity relies on it for some features and not for others. *Open*: which features, and on what ground. Hume does not deny
that the inference is made, and he allows that it may be just: "I shall allow, if you please, that the one proposition may justly be inferred
from the other: I know in fact, that it always is inferred" (E 4.16). His question is by what reasoning.

**A0157.** *Question*: can the missing premise be proved? *Argument*: not by demonstration, since a change in the course of nature
can be conceived; not from experience, since every argument from experience supposes the premise. *Shows*: `noCircle` alone only bars the arguments that suppose uniformity. The theorem adds
that no others are left: arguments are of two kinds, those from experience all suppose it, and the demonstrative ones fail for another
reason, that the contrary can be conceived. So no argument
proves uniformity, and in the witness arguments from experience still prove other things on the supposition of
it. Without `noCircle` the other premises leave room for an argument from experience that proves uniformity while
supposing it. Reichenbach's reply leaves Hume's result standing: of Hume's two objections he says that they
"have stood unshaken for two centuries, and I think they will stand as long as there is a scientific philosophy". What he answers is an
assumption he finds in Hume, that "any justified application of the inductive inference presupposes a demonstration that the conclusion is true". His
own example is a physician who says: "I do not know whether an operation will save the man, but if there is any
remedy, it is an operation." In the same way the rule of induction finds the limit of a frequency if any method does. The proof is
short: the rule posits the frequencies themselves, so its posits settle because the frequencies do, and the other method does no work. Reichenbach
too says that "we may infer from the definition of the limit" that the rule leads to it "if there is a limit". *Open*: the price, which he states. There may be no limit: "The
world may be so disorderly that it is impossible for us to construct series with a limit." The value held today may be far from it, as the
countermodel shows: we do not know, he writes, whether the number of cases reached is already large enough. And the rule is not alone: he says that other
methods converge as well, and prefers this one as "the value of the smallest risk". Whether a rule justified in this sense answers what Hume asks, the
"foundation of this inference" (E 4.21), is the point where the two part.

**A0158.** *Question*: do the two claims of Descartes make a circle? *Argument*: to be sure of God one must first be sure of the rule, to be
sure of the rule one must first be sure of God, and an inquiry has a first stage. *Shows*: on the two premises nobody ever
arrives at either, a consequence this page draws where Arnauld asks how to avoid the circle; with the premise that Descartes did arrive, a contradiction. The two claims of Descartes alone make no contradiction:
the second model of `KN3_one_left_out_models` has God first, by clear perception, and then the rule. The contradiction needs the two premises, the arrival
and a first stage; the second premise, `ruleBeforeGod`, is the one Arnauld draws with "therefore". *Open*: whether Descartes is committed to it. The sentence of Meditation III quoted
above, that without the two truths he does not see that he can ever be certain of anything, speaks for it; the
reply of A0159 speaks against it.

**A0159.** *Question*: does the distinction of the reply avoid the circle, and at what price? *Argument*: while the
proofs of God are attended to, no rule is needed to be sure; the knowledge of God is needed for what is only remembered, and by then he is known.
*Shows*: on this reading the contradiction of A0158 does not arise, because `ruleBeforeGod` is not granted: God is known by present
perception, without the rule. Two things remain to be paid. The first is about memory: if the certainty of God that memory needs had to be renewed at each moment, then once the proofs are no longer attended to
it would itself be something remembered, and the certainty of the theorem would not follow; it follows if having once known God is enough. The
second is about truth: the reply gives certainty, and the step to "God exists" is
missing unless the rule is assumed. Descartes takes up a doubt of this kind in the Second Replies: "What is it to us, though perchance some one
feigns that that, of the truth of which we are so firmly persuaded, appears false to God or to an Angel, and hence is, absolutely speaking, false?" A
conviction that nothing can remove, he says there, "is clearly the same as perfect certitude". On that
reading certainty is all that is asked, and the second price is not one. *Open*: whether that is
enough, and whether memory is all that the knowledge of God is needed for. In the Second Replies he also says of an atheist that "he cannot be sure that he is not
deceived in the things that seem most evident to him", and that sentence does not mention memory, though number 3 opens
with the conclusions that "can recur in memory".

**What each reply answers.** Descartes's words in the Fourth Replies answer Arnauld's scruple and say so ("to prove that I have not argued in a
circle"), and refer for the rest to numbers 3 and 4 of the Second Replies. Those answer other critics: number 3 the
objection that he could not have been sure of being a thinking thing before knowing God, number 4 the
question whether God could deceive. The passage on the Angel comes from number 4; this page applies it to the circle, as his
reference does. Reichenbach's section answers Hume's two objections as he sums them up.

## Existing rows that rest on such premises

Checked in the snippets; nothing is changed there. A0008, A0091 and A0140 are in the repository [tollens-debates](https://github.com/marcodelpin/tollens-debates).

- *From observed to unobserved cases.* A0091 (economics), `e9_with_invariance`: the pass-through measured in the record of 1975-2009 is carried to
  a future exit from the euro by the premise `invariance`, and the row is INVALID without it: the same form as A0156. A0008 (abortion),
  `neverWill`, and A0140 (animal ethics), that the infant "will develop P to the threshold" and the animal will not, state as facts what will
  happen to an individual; such facts are known from other cases. That last remark is a reading of this page.
- *Clear and distinct perception.* A0039 (classics), Descartes's proof of Meditation V: the definition `SupremelyPerfect` holds the step
  that what is clearly and distinctly perceived to belong to a thing belongs to it, as its comment says. It is `clearTrue` of A0159 applied
  to a nature. By A0158 and A0159 the row is about whether God's existence follows from that step, not about how one
  is sure of the step. The rows on the cogito (A0053-A0056) are related and have no such premise: Descartes calls "I think, hence I am" something
  recognised "by a simple act of mental vision" (Second Replies, number 3).

## What core Lean cannot express faithfully

- **Supposing.** That an argument "supposes" a claim is given here as a relation, with no account of it. An argument may use uniformity as a
  premise or only follow a rule that works if uniformity holds; Hume's words ("founded on the supposition") cover both, and a reader who
  accepts `noCircle` for the first may refuse it for the second. The row does not separate them.
- **Probable conclusions.** The rows ask whether a conclusion follows, not whether it becomes likely. Hume meets the weaker
  claim too: "probability is founded on the presumption of a resemblance betwixt those objects, of which we have had
  experience, and those, of which we have had none; and therefore 'tis impossible this presumption can arise from probability" (T 1.3.6.7). There is no row for it.
- **Cause and habit.** Hume's own account of what does lead us to the inference, "certain principles, which associate together the ideas of these
  objects" (T 1.3.6.12), is about the mind and has no row.
- **Best assumption.** Reichenbach's conclusion is that the rule is justified, the "best wager". The theorem states the fact about
  limits he builds it on; that this fact justifies a rule is his claim, in words only. The frequencies here are series of any fractions, and
  only limits that are fractions are covered.
- **Certainty.** "Sure" is one predicate for Arnauld and Descartes. Descartes separates knowing clearly from "true science" (Second
  Replies, number 3, of the atheist), and says that he spoke "only" of "the science apprehending such conclusions as can recur in memory without attending further to the proofs". Read
  so, the sentence of Meditation III is narrower than its words, and `Sure` stands for more than one thing.
- **Other readings of the reply.** The distinction of present and remembered perception is the one Descartes states against Arnauld. Other solutions
  discussed by later readers were not read for this page, and no verdict here concerns them.

## Sources

- F0189: Hume 1739, A Treatise of Human Nature, 1.3.6, "Of the inference from the impression to the idea",
  https://davidhume.org/texts/t/1/3/6
- F0190: Hume 1748, An Enquiry concerning Human Understanding, section 4, part II, https://davidhume.org/texts/e/4
- F0191: Reichenbach 1938, Experience and Prediction, section 38 (pages 341-342) and section 39 (pages 348-357), read at
  https://archive.org/details/experienceandprediction
- F0192: Descartes 1641, Meditations III and V, English of Haldane and Ross, volume I, pages 158-159 and 183-185, read at
  https://archive.org/details/philosophicalwor01desc ; Latin in Adam and Tannery, volume VII, pages 35 and 69-70,
  https://archive.org/details/uvresdedescartes07desc (long s and accents modernized here)
- F0193: Arnauld 1641, Fourth Objections, the passage on the circle; English of Haldane and Ross, volume II, page 92, read at
  https://archive.org/details/philosophicalwor017682mbp ; Latin in Adam and Tannery, volume VII, page 214
- F0194: Descartes 1641, Second Replies, numbers 3 and 4 (volume II, pages 38-43) and Fourth Replies (pages 114-115), same
  volumes; Latin in Adam and Tannery, volume VII, pages 140-146 and 245-246

In the quotations from the English of Haldane and Ross footnote numbers are left out and spacing is normalized.

## Checklist (Method guide v8, rule 5.3)

| rule | answer |
|---|---|
| 1.1, 4.11 | yes: the passages used are named and were read whole |
| 1.2 | n/a: units are cited by paragraph or page of the author |
| 1.3, 1.5, 2.5, 4.5, 5.2 | n/a: published texts, no discussion |
| 1.4 | in part: no stake of the analyst was declared; formalization and text were written with AI assistance |
| 2.1 | yes: each position cites its source id |
| 2.2, 2.3 | yes: every premise tagged, every added one marked RECONSTRUCTED |
| 2.4 | yes: two readings of "unless we knew" and two of uniformity, each with its own theorem; other readings named in words |
| 2.6 | n/a: no study is used |
| 2.7, 2.8 | n/a: the only facts are stipulated by the cases |
| 2.9, 2.10 | yes: search level 1; every source read in the original or, for Descartes and Arnauld, in English with the Latin beside it |
| 3.1, 3.2 | yes |
| 4.1, 4.2, 4.3, 4.4 | yes; the five fields are given per row |
| 4.6 | n/a: no count of a group is claimed |
| 4.7 | yes: between Hume and Reichenbach the crux is whether justifying an inference requires showing its conclusion true; between Arnauld and Descartes, whether being sure by present clear perception needs the rule first; both are claims about what justifies, argued, and may stay open. Agreed: Reichenbach accepts Hume's two objections; Descartes accepts the first two claims Arnauld reports |
| 4.8, 4.10 | n/a: plain Markdown page, no colour and no print layout |
| 4.9 | yes: mark `+` on the four verdicts with a reconstructed premise |
| 5.1 | human review: none yet; the authors cannot be asked |
| 5.3 | yes |

## How to verify

```
bash verify.sh                          # all tables, the knowledge table among them
lean knowledge/snippets/A0156.lean      # one row
lake build                              # the whole library, Proofs/Knowledge/Classics.lean included
```
