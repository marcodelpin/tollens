/-
  A0053 (was K26) - Descartes, the cogito as an inference: valid in classical logic, invalid in a free logic without Principles I.10
  Verdict: "I think, therefore I am" VALID in classical logic, where it needs no premise because the name "I" is presupposed to denote; INVALID in a free logic (countermodel: a non-denoting name of which "thinks" holds); VALID there with "whatever thinks exists" (Principles I.10), which in a negative free logic is "thinks is atomic"

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Cogito.lean of the repository (same statements, same proofs);
  the shared definitions they use are inlined from Proofs/Core/Descriptions.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0053.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Core.Descriptions

/-- Identity of the free logic: true only between denoting terms (O&Z 1991 p. 511). -/
def Is {U : Type} (null : U) (x y : U) : Prop := Not (x = null) /\ x = y

/-- Free existential quantifier: some individual other than the null one. -/
def FEx {U : Type} (null : U) (phi : U -> Prop) : Prop := exists x, Not (x = null) /\ phi x

/-- The logic of descriptions: negativity, atomic identity, Russell's description axiom
    (O&Z 1991 p. 513; Blumson Sec. 2-3). -/
structure FreeDescLogic {U : Type} (null : U) (atomic : (U -> Prop) -> Prop)
    (desc : (U -> Prop) -> U) : Prop where
  /-- Negativity: an atomic predicate is false of the null individual. -/
  negativity : forall psi, atomic psi -> Not (psi null)
  /-- Identity is atomic. -/
  identity_atomic : forall x, atomic (Is null x)
  /-- Description axiom, for atomic psi: psi(the phi) iff something is phi, it is the only
      phi, and it is psi. -/
  description : forall (phi psi : U -> Prop), atomic psi ->
    (psi (desc phi) <-> exists x, Not (x = null) /\ phi x /\
      (forall y, Not (y = null) -> phi y -> Is null x y) /\ psi x)

end Core.Descriptions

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

end Classics.Cogito

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Cogito.cogito_classical
#print axioms Classics.Cogito.cogito_classical_needs_no_thought
#print axioms Classics.Cogito.cogito_free_invalid
#print axioms Classics.Cogito.cogito_free_valid
#print axioms Classics.Cogito.cogito_negative_free
