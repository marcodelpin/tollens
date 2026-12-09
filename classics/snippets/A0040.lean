/-
  A0040 (was K13) - Kant, existence is not a real predicate: only the conditional follows
  Verdict: with existence as the quantifier, the definitional premise gives only "if a supremely perfect being exists, it exists necessarily" (VALID); the unconditional conclusion INVALID (countermodel)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Descartes.lean of the repository (same statements, same proofs);
  the shared definitions they use are inlined from Proofs/Core/Modal.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0040.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Core.Modal

/-- A modal proposition: true or false at each possible world. -/
abbrev MProp (W : Type) := W -> Prop

/-- Validity: true at every world. -/
def Valid {W : Type} (p : MProp W) : Prop := forall w, p w

end Core.Modal

namespace Classics.Descartes

open Core.Modal (MProp Valid)

/-! ### A0040 - Kant: existence is not a real predicate

  `D w` is the type of the things that exist in world w: existence is the quantifier
  ("merely the positing of a thing"). A concept is a property `G w x` of the things of w. "A
  G exists in w" is "some thing of w falls under G". There is no existence predicate: of a
  thing of w, "it exists" is always true, so it adds nothing to a concept (the hundred
  dollars). "Necessary existence", which Descartes puts in the concept as a predicate, can
  only be read here as a claim about the concept: it is instantiated in every world. -/

/-- The concept G is instantiated in w: something that exists in w falls under it. -/
def Instantiated {W : Type} {D : W -> Type} (G : (w : W) -> D w -> Prop) (w : W) : Prop :=
  exists x : D w, G w x

/-- The concept is instantiated in every world ("necessary existence", Kant's reading;
    validity of Proofs/Core/Modal.lean). -/
def NecessarilyInstantiated {W : Type} {D : W -> Type} (G : (w : W) -> D w -> Prop) : Prop :=
  Valid (Instantiated G)

/-- A0040 (VALID, conditional only) The "definitional" premise in this encoding: whatever falls
    under the concept of a supremely perfect being, in any world, the concept is instantiated
    in every world (`def_ne`, "necessary existence belongs to the concept"). What follows: IF
    a supremely perfect being exists in some world, it exists necessarily. Kant: "His
    omnipotence cannot be denied, if the existence of a Deity is posited". -/
theorem kant_conditional {W : Type} {D : W -> Type} (G : (w : W) -> D w -> Prop)
    (def_ne : forall w (x : D w), G w x -> NecessarilyInstantiated G) :
    forall w, Instantiated G w -> NecessarilyInstantiated G := by
  intro w h
  cases h with
  | intro x hx => exact def_ne w x hx

/-- A0040 (INVALID) The unconditional conclusion does not follow from the definitional premise.
    Countermodel: one world, one thing in it (so the world is not empty), nothing falls
    under the concept; `def_ne` holds vacuously, and the concept is instantiated nowhere.
    Published verdict (informal): SEP, Sec. 5, the "by definition" form "is now clearly
    invalid". -/
theorem kant_unconditional_invalid :
    (forall (w : Unit) (x : (fun (_ : Unit) => Unit) w),
      (fun (_ : Unit) (_ : Unit) => False) w x ->
      NecessarilyInstantiated (D := fun (_ : Unit) => Unit) (fun _ _ => False)) /\
    Not (NecessarilyInstantiated (D := fun (_ : Unit) => Unit) (fun _ _ => False)) /\
    (exists _ : (fun (_ : Unit) => Unit) (), True) := by
  refine And.intro (fun _ _ h => False.elim h) (And.intro ?_ (Exists.intro () trivial))
  intro h
  cases h () with
  | intro x hx => exact hx

/-- K12's decisive premise, "there is a supremely perfect being" among what the quantifier
    ranges over, says in this encoding exactly what was to be proved: it IS the conclusion
    (definitionally). The premise that did the work in A0039 cannot be stated here without
    assuming the existence it was meant to establish. -/
theorem kant_idea_is_the_conclusion {W : Type} {D : W -> Type} (G : (w : W) -> D w -> Prop)
    (w : W) : (exists x : D w, G w x) = Instantiated G w := rfl

/-- "A hundred real dollars contain no more than a hundred possible dollars" (Meiklejohn's
    translation): the only existence predicate available of a thing of w is the constantly
    true one, and adding it to a concept changes nothing. -/
theorem existence_adds_nothing {W : Type} {D : W -> Type} (G : (w : W) -> D w -> Prop)
    (w : W) (x : D w) : (G w x /\ (fun (_ : D w) => True) x) <-> G w x :=
  Iff.intro (fun h => h.1) (fun h => And.intro h trivial)

end Classics.Descartes

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Descartes.kant_conditional
#print axioms Classics.Descartes.kant_unconditional_invalid
#print axioms Classics.Descartes.kant_idea_is_the_conclusion
#print axioms Classics.Descartes.existence_adds_nothing
