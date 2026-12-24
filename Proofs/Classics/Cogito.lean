import Proofs.Core.Descriptions
import Proofs.Core.QuantifierShift
import Proofs.Core.Equivocation

/-
  Classic arguments - Descartes's cogito and its critics: the cogito read as an inference
  (Discourse IV, Principles I.7 and I.10), Lichtenberg's "es denkt", Kant's first paralogism
  (Critique of Pure Reason, B410-411), and Hintikka's performative reading (1962).

  Prior formalization (searches of 2026-12-07 and 2026-12-22 in classics/README.md): Lean 4
  files on these texts exist. moritzbrantner/formal-logos has had the step from an occurring
  thought to a thinking subject since 27 October 2026
  (https://github.com/moritzbrantner/formal-logos, TruthCore/Logic/CogitoSubject.lean): valid
  with a bearer principle, with a model without it. The statements were compared with
  `lichtenberg_valid_with_thinker` and `lichtenberg_invalid`: the same two verdicts. That file
  attributes nothing to Descartes or Lichtenberg. Files on Meditation II and on the
  paralogisms, with other statements, are listed in classics/README.md. A0053 reproduces the step of
  a PUBLISHED verdict: Hintikka (1962) shows that "B(a) -> (Ex)(x = a)" is provable only because the
  usual logic presupposes that every singular term denotes, and that in a logic without that
  presupposition "this we cannot do". A0054-A0056 were written independently of those files and
  are compared with the informal verdicts of the texts and of the Stanford Encyclopedia of Philosophy.

  Sources (checked 2026-12-07):
  - R. Descartes, Discours de la methode (1637), part IV, Project Gutenberg eBook 13846,
    https://www.gutenberg.org/ebooks/13846 ("je pense, donc je suis")
  - R. Descartes, Meditationes de prima philosophia (1641), Meditatio II, Project Gutenberg
    eBook 23306, https://www.gutenberg.org/ebooks/23306 ("ego sum, ego existo, quoties a me
    profertur, vel mente concipitur, necessario esse verum")
  - R. Descartes, The Principles of Philosophy (1644), I.7 and I.10, tr. J. Veitch, Project
    Gutenberg eBook 4391, https://www.gutenberg.org/ebooks/4391 (I.7: "there is a repugnance
    in conceiving that what thinks does not exist at the very time when it thinks"; I.10:
    "the truth that, in order to think it is necessary to be")
  - G. C. Lichtenberg, Vermischte Schriften, vol. 2 (Goettingen 1800), p. 96, Internet
    Archive, https://archive.org/details/vermischteschrif02lichuoft ("Es denkt, sollte man
    sagen, so wie man sagt: es blitzt. Zu sagen cogito, ist schon zu viel, so bald man es
    durch Ich denke uebersetzt")
  - B. Russell, The Problems of Philosophy (1912), ch. 2, Project Gutenberg eBook 5827,
    https://www.gutenberg.org/ebooks/5827 (read 2026-12-24; the passage quoted at
    `lichtenberg_no_single_subject`)
  - I. Kant, Critique of Pure Reason, B410-411 (Paralogisms of Pure Reason), tr. J. M. D.
    Meiklejohn, Project Gutenberg eBook 4280, https://www.gutenberg.org/ebooks/4280
  - J. Hintikka, "Cogito, ergo sum: Inference or Performance?", The Philosophical Review 71
    (1962) 3-32, https://doi.org/10.2307/2183678; read in the reprint in W. Doney (ed.),
    Descartes: A Collection of Critical Essays (1967) 108-139, Internet Archive,
    Doney, W. (ed.) (1967), Descartes: A Collection of Critical Essays, Anchor Books (Sec. 4 and 6)
  - L. Newman, "Descartes' Epistemology", Stanford Encyclopedia of Philosophy, Sec. 4.1,
    https://plato.stanford.edu/entries/descartes-epistemology/ (Lichtenberg's objection, echoed
    by Russell in 1945: "the word 'I' is really illegitimate")
  - A. Brook, "Kant's View of the Mind and Consciousness of Self", Stanford Encyclopedia of
    Philosophy, Sec. 4.4, https://plato.stanford.edu/entries/kant-mind/

  Main declarations: A0053 cogito_classical, cogito_classical_needs_no_thought (VALID),
  cogito_free_invalid (countermodel), cogito_free_valid, cogito_negative_free (VALID);
  A0054 lichtenberg_invalid (countermodel), lichtenberg_valid_with_thinker (VALID),
  lichtenberg_no_single_subject (INVALID, quantifier shift); A0055 paralogism_univocal_valid
  (VALID), paralogism_equivocation_invalid (countermodel), paralogism_form_invalid,
  paralogism_bridge_valid; A0056 hintikka_self_defeating (VALID), hintikka_not_logically_false,
  hintikka_premises_consistent (models), hintikka_not_substance (countermodel).
-/

namespace Classics.Cogito

open Core.Descriptions (FEx FreeDescLogic)

/-! ### A0053 - the cogito as an inference: "I think, therefore I am"

  `B`: the things a name can be given to. `Think x`: x thinks. `me`: the name "I".
  In classical logic (Lean's own) every term denotes, so "me exists" is just
  "something is identical to me". In a FREE logic (Proofs/Core/Descriptions.lean) a name may
  denote nothing: `null` stands for "denotes nothing", the free quantifier `FEx` ranges over
  the individuals other than `null`, and "me exists" is `FEx null (fun x => x = me)`. -/

/-- A0053 (VALID, classical) "I think, therefore I am", Hintikka's formula (1):
    "B(a) -> (Ex)(x = a)". Premise: `think` (I think). Valid in classical logic, where the
    name "me" denotes. -/
theorem cogito_classical {B : Type} (Think : B -> Prop) (me : B) (think : Think me) :
    exists x, x = me /\ Think x :=
  Exists.intro me (And.intro rfl think)

/-- A0053 (VALID without the premise) In classical logic "I exist" needs no premise at all:
    the conclusion follows from nothing, because the logic presupposes that the name
    denotes. Hintikka (1962, Sec. 4): the provability of (1) "does not depend on the
    attribute B at all", so "ambulo, ergo sum" (Gassendi) is as good as "cogito, ergo sum";
    "we in fact decided that the sentence 'I exist' is true when we decided that the
    sentence 'I think' is of the form B(a)". -/
theorem cogito_classical_needs_no_thought {B : Type} (me : B) : exists x, x = me :=
  Exists.intro me rfl

/-- A0053 (INVALID, free logic) With names that may fail to denote, "I think" does not give
    "I exist". Countermodel: two individuals, `false` is the null one, the name "me"
    denotes nothing (`me = false`), and the predicate "thinks" holds of everything,
    including of the null individual (Hintikka's example: "Hamlet did think a great many
    things; does it follow that he existed?"). Published verdict: Hintikka (1962, Sec. 4),
    in a logic without existential presuppositions "this we cannot do". -/
theorem cogito_free_invalid :
    (fun (_ : Bool) => True) false /\ Not (FEx false (fun x => x = false)) := by
  refine And.intro trivial ?_
  intro h
  cases h with
  | intro x hx => exact hx.1 hx.2

/-- A0053 (VALID, free logic with Principles I.10) With the premise `whatever_thinks_exists`
    ("in order to think it is necessary to be", Principles I.10; "there is a repugnance in
    conceiving that what thinks does not exist at the very time when it thinks", I.7), "I
    think" gives "I exist" also when names may fail to denote. The premise is decisive:
    `cogito_free_invalid` is a countermodel without it. -/
theorem cogito_free_valid {U : Type} (null : U) (Think : U -> Prop)
    (whatever_thinks_exists : forall x, Think x -> Not (x = null)) (me : U) (think : Think me) :
    FEx null (fun x => x = me) :=
  Exists.intro me (And.intro (whatever_thinks_exists me think) rfl)

/-- A0053 (VALID, negative free logic) In the negative free logic of
    Proofs/Core/Descriptions.lean an ATOMIC predicate is false of what denotes nothing; so
    the premise of Principles I.10 is exactly the premise that "thinks" is atomic
    (`think_atomic`). Premises: the logic `L`, `think_atomic`, `think`. -/
theorem cogito_negative_free {U : Type} {null : U} {atomic : (U -> Prop) -> Prop}
    {desc : (U -> Prop) -> U} (L : FreeDescLogic null atomic desc) (Think : U -> Prop)
    (think_atomic : atomic Think) (me : U) (think : Think me) :
    FEx null (fun x => x = me) :=
  cogito_free_valid null Think
    (fun _ hx e => L.negativity Think think_atomic (Eq.subst (motive := Think) e hx)) me think

/-! ### A0054 - Lichtenberg: "es denkt", thinking occurs

  Two types: `T`, the thoughts; `S`, the subjects. `thinks s t`: subject s thinks thought t.
  "Thinking occurs" (es denkt) is "there is a thought"; "there is a thinker" is "some subject
  thinks some thought". -/

/-- A0054 (INVALID) From "thinking occurs" to "there is a thinker". Countermodel: one thought
    and NO subject at all (the empty type of subjects). Lichtenberg: "Es denkt, sollte man
    sagen, so wie man sagt: es blitzt" (one should say "it thinks", as one says "it
    lightens"). -/
theorem lichtenberg_invalid :
    (exists _ : Unit, True) /\
    Not (exists (s : Empty) (t : Unit), (fun (_ : Empty) (_ : Unit) => True) s t) := by
  refine And.intro (Exists.intro () trivial) ?_
  intro h
  cases h with
  | intro s _ => exact Empty.elim s

/-- A0054 (VALID with the premise) With `every_thought_has_thinker` (every thought is thought
    by some subject), "thinking occurs" gives "there is a thinker". The premise is decisive:
    `lichtenberg_invalid` is a countermodel without it. -/
theorem lichtenberg_valid_with_thinker {T S : Type} (thinks : S -> T -> Prop)
    (every_thought_has_thinker : forall t, exists s, thinks s t)
    (occurs : exists _ : T, True) :
    exists (s : S) (t : T), thinks s t := by
  cases occurs with
  | intro t _ =>
    cases every_thought_has_thinker t with
    | intro s hs => exact Exists.intro s (Exists.intro t hs)

/-- A0054 (INVALID, quantifier shift) Even with `every_thought_has_thinker`, it does not follow
    that ONE subject thinks every thought (the "I" of "I think" as the single subject of all
    thoughts): "every thought has a thinker" is "forall t, exists s", the single subject is
    "exists s, forall t". Lichtenberg's note does not speak of this step; Russell does (The
    Problems of Philosophy, 1912, ch. 2): that a brown colour is being seen "of course involves
    something (or somebody) which (or who) sees the brown colour; but it does not of itself
    involve that more or less permanent person whom we call 'I'". The step is the quantifier
    shift of Proofs/Core/QuantifierShift.lean, with two thoughts, each thought by a different
    subject. -/
theorem lichtenberg_no_single_subject :
    Not (forall (thinks : Bool -> Bool -> Prop),
      (forall t, exists s, thinks s t) -> exists s, forall t, thinks s t) := by
  intro h
  exact Core.QuantifierShift.shift_invalid (fun Q hQ => h (fun s t => Q t s) hQ)

/-! ### A0055 - Kant, first paralogism (substantiality), B410-411

  Kant's syllogism: "That which cannot be cogitated otherwise than as subject, does not exist
  otherwise than as subject, and is therefore substance. A thinking being, considered merely
  as such, cannot be cogitated otherwise than as subject. Therefore it exists also as such,
  that is, as substance." Kant's diagnosis: "Sophisma figurae dictionis", "Thought is taken
  in the two premisses in two totally different senses". In Lean the two senses are two
  predicates (Proofs/Core/Equivocation.lean): `RealSubject x`, x cannot be thought otherwise
  than as subject "as it may be given in intuition" (the major), and `LogicalSubject x`, x
  is the subject "relatively to thought and the unity of consciousness" (the minor). -/

/-- A0055 (VALID, one sense) If "subject" means the same in both premises, the syllogism is
    valid (Barbara). Premises: `major` (whatever can only be thought as subject is a
    substance), `minor` (a thinking being can only be thought as subject). -/
theorem paralogism_univocal_valid {B : Type} (Subject Substance Thinking : B -> Prop)
    (major : forall x, Subject x -> Substance x)
    (minor : forall x, Thinking x -> Subject x) :
    forall x, Thinking x -> Substance x :=
  fun x hx => major x (minor x hx)

/-- A0055 (INVALID, two senses) The major speaks of real subjects, the minor of the logical
    subject of thought. Countermodel: one thinking being, the logical subject of its
    thoughts, not a real subject, not a substance. Both premises hold, the conclusion fails.
    Kant: the conclusion can only be "I can, in cogitating my existence, employ my Ego only
    as the subject of the judgement", an "identical proposition". -/
theorem paralogism_equivocation_invalid :
    (forall x : Unit, (fun _ => False) x -> (fun _ => False) x) /\
    (forall x : Unit, (fun _ => True) x -> (fun _ => True) x) /\
    Not (forall x : Unit, (fun _ => True) x -> (fun _ => False) x) := by
  refine And.intro (fun _ h => h) (And.intro (fun _ h => h) ?_)
  intro h
  exact h () trivial

/-- A0055 (INVALID, the form) The FORM of the paralogism with two senses is invalid: if it were
    valid, the general equivocation form of Proofs/Core/Equivocation.lean would be valid too
    (take the thinking being's predicate as the first sense), and `equivocation_invalid`
    refutes it. The same core theorem is used for the equivocation on "human being" (N5). -/
theorem paralogism_form_invalid :
    Not (forall (B : Type) (RealSubject LogicalSubject Substance Thinking : B -> Prop),
      (forall x, RealSubject x -> Substance x) ->
      (forall x, Thinking x -> LogicalSubject x) ->
      forall x, Thinking x -> Substance x) := by
  intro h
  exact Core.Equivocation.equivocation_invalid
    (fun B Sense1 Sense2 Q x h1 principle =>
      h B Sense2 Sense1 Q Sense1 principle (fun _ hy => hy) x h1)

/-- A0055 (VALID with the bridge) With the bridge "whatever is a logical subject of thought is
    a real subject" the paralogism becomes valid; the bridge is then the premise that
    carries the weight, and it is what Kant denies (B411-412: the concept of a thing that
    exists only as subject "possesses no objective reality" without a permanent intuition).
    Proof: Proofs/Core/Equivocation.lean, `bridge_valid`. -/
theorem paralogism_bridge_valid {B : Type} (RealSubject LogicalSubject Substance Thinking : B -> Prop)
    (major : forall x, RealSubject x -> Substance x)
    (minor : forall x, Thinking x -> LogicalSubject x)
    (bridge : forall x, LogicalSubject x -> RealSubject x) :
    forall x, Thinking x -> Substance x :=
  fun x hx =>
    Core.Equivocation.bridge_valid LogicalSubject RealSubject Substance bridge x (minor x hx) major

/-! ### A0056 - Hintikka: the performative reading

  `C`: contexts of utterance; `speaker c`: who speaks in c; `E c x`: x exists in the world of
  c (existence is a predicate here, as in A0039 and in the free logic of A0053); `uttered c`: in
  c the speaker asserts the sentence "I do not exist". The sentence uttered in c is true
  iff the speaker of c does not exist in c. -/

/-- The sentence "I do not exist", evaluated in the context c. -/
def IDoNotExist {C B : Type} (E : C -> B -> Prop) (speaker : C -> B) (c : C) : Prop :=
  Not (E c (speaker c))

/-- A0056 (VALID) Premise `utterer_exists`: whoever utters a sentence in a context exists in it
    (Meditation II: "I am, I exist" is "necessarily true whenever it is put forward by me").
    Conclusion: "I do not exist" is false in every context in which it is uttered.
    Hintikka (1962, Sec. 6): uttering it is "existentially inconsistent", the inconsistency is
    "of performatory (performative) character". -/
theorem hintikka_self_defeating {C B : Type} (E : C -> B -> Prop) (speaker : C -> B)
    (uttered : C -> Prop) (utterer_exists : forall c, uttered c -> E c (speaker c)) :
    forall c, uttered c -> Not (IDoNotExist E speaker c) :=
  fun c hc hn => hn (utterer_exists c hc)

/-- A0056 (CONSISTENT) The sentence is not false for logical reasons alone: with the premise in
    force, there is a context in which nobody utters it and it is TRUE (the speaker of that
    context does not exist). Hintikka: "None of them is false for logical reasons alone";
    what is inconsistent is the attempt "to use one of these sentences to make a statement". -/
theorem hintikka_not_logically_false :
    (forall c : Unit, (fun _ => False) c -> (fun (_ : Unit) (_ : Unit) => False) c ((fun _ => ()) c)) /\
    Not ((fun _ => False) ()) /\
    IDoNotExist (fun (_ : Unit) (_ : Unit) => False) (fun _ => ()) () := by
  exact And.intro (fun _ h => h) (And.intro (fun h => h) (fun h => h))

/-- A0056 (CONSISTENT) The premise and an actual utterance have a model: one context, the
    sentence is uttered, the speaker exists. The premise is not satisfied only vacuously. -/
theorem hintikka_premises_consistent :
    (forall c : Unit, (fun _ => True) c -> (fun (_ : Unit) (_ : Unit) => True) c ((fun _ => ()) c)) /\
    (fun _ => True) () := by
  exact And.intro (fun _ _ => trivial) trivial

/-- A0056 (INVALID, to substance) The performance shows that the utterer EXISTS, not that it is
    a substance (link with A0055). Countermodel: one context, the sentence is uttered, the
    speaker exists, and is not a substance; the premise holds and "the speaker is a
    substance" fails. -/
theorem hintikka_not_substance :
    (forall c : Unit, (fun _ => True) c -> (fun (_ : Unit) (_ : Unit) => True) c ((fun _ => ()) c)) /\
    (fun _ => True) () /\
    (fun (_ : Unit) (_ : Unit) => True) () ((fun _ => ()) ()) /\
    Not ((fun (_ : Unit) => False) ((fun _ => ()) ())) := by
  exact And.intro (fun _ _ => trivial) (And.intro trivial (And.intro trivial (fun h => h)))

end Classics.Cogito
