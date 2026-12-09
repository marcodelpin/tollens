/-
  A0073 (was K46) - Black's two spheres (1952) and the identity of indiscernibles
  Verdict: CONSISTENT: two distinct iron spheres sharing every quality, the relational one included, so the identity of indiscernibles for those qualities fails (model); CONSISTENT: the spheres are weakly discernible; VALID: with "being identical to x" counted as a quality the principle holds for logical reasons alone
  Reading: a verdict says what follows from which premises; it does not say which premises to accept, or who is right.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/LeibnizClarke.lean of the repository (same statements, same proofs);
  the Core declarations they use are inlined from Proofs/Core/Indiscernibles.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0073.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Core.Indiscernibles

/-- `a` and `b` are indiscernible with respect to the qualities `qual q`, `q : Q`. -/
def Indiscernible {Q A : Type} (qual : Q -> A -> Prop) (a b : A) : Prop :=
  forall q, qual q a <-> qual q b

/-- The identity of indiscernibles for the family `qual`. -/
def PII {Q A : Type} (qual : Q -> A -> Prop) : Prop :=
  forall a b, Indiscernible qual a b -> a = b

/-- The map `f` preserves every quality of the family. -/
def Preserves {Q A : Type} (qual : Q -> A -> Prop) (f : A -> A) : Prop :=
  forall q a, qual q (f a) <-> qual q a

/-- A quality-preserving map sends each thing to an indiscernible one. -/
theorem preserves_indiscernible {Q A : Type} (qual : Q -> A -> Prop) (f : A -> A)
    (hf : Preserves qual f) (a : A) : Indiscernible qual a (f a) :=
  fun q => (hf q a).symm

/-- With the PII, a quality-preserving map moves nothing. -/
theorem pii_fixes_preserving_map {Q A : Type} (qual : Q -> A -> Prop) (f : A -> A)
    (hpii : PII qual) (hf : Preserves qual f) (a : A) : f a = a :=
  (hpii a (f a) (preserves_indiscernible qual f hf a)).symm

/-- Two distinct things indiscernible in the family refute the PII for that family. -/
theorem twins_refute_pii {Q A : Type} (qual : Q -> A -> Prop) (a b : A)
    (hind : Indiscernible qual a b) (hne : Not (a = b)) : Not (PII qual) :=
  fun hpii => hne (hpii a b hind)

/-- With "being identical to x" a quality for every x, the PII holds for logical reasons
    alone: what has every quality of `a` has the quality "being identical to a". -/
theorem pii_with_identity_trivial {A : Type} : PII (fun (x a : A) => a = x) :=
  fun a _ h => ((h a).1 rfl).symm

end Core.Indiscernibles

namespace Classics.LeibnizClarke

open Core.Indiscernibles

/-! ### A0073 - Black's two spheres

  `S`: the things of Black's universe, two spheres (`Bool`). The qualities of `black_qual`:
  `true`, "an iron sphere of that diameter, colour and temperature" (true of both), and
  `false`, "at that distance from a sphere" (a relational quality: there is another sphere).
  `apart x y`: x is at that distance from y. -/

/-- The qualities of Black's universe: intrinsic (`true`) and relational (`false`). -/
def black_qual (q x : Bool) : Prop := Bool.rec (exists y : Bool, Not (y = x)) True q

/-- A0073 (CONSISTENT) Black's world: two distinct spheres that share every quality of the
    family, the relational one included; so the PII for these qualities fails (Core
    `twins_refute_pii`). The SEP calls it "the most influential argument against the Identity
    of Indiscernibles in the history of philosophy"; whether such a world is POSSIBLE is
    what its critics dispute (Hacking 1975: one sphere at a distance from itself), not this
    model. -/
theorem black_spheres :
    Indiscernible black_qual true false /\ Not (true = false) /\ Not (PII black_qual) := by
  have hind : Indiscernible black_qual true false := by
    intro q
    cases q
    case true => exact Iff.intro id id
    case false =>
      exact Iff.intro (fun _ => Exists.intro true Bool.noConfusion)
        (fun _ => Exists.intro false Bool.noConfusion)
  exact And.intro hind (And.intro Bool.noConfusion (twins_refute_pii black_qual true false hind
    Bool.noConfusion))

/-- A0073 (CONSISTENT) Weak discernibility (Saunders 2006, Muller 2015, as reported by the
    SEP): with "at that distance from" a relation that holds between the spheres and not of
    either with itself, the spheres are not related to each other as each is to itself; the
    SEP notes this "does not touch the claim that Black's spheres constitute a counterexample"
    to the PII for qualities, which `black_spheres` shows. -/
theorem black_weakly_discernible :
    let apart := fun (x y : Bool) => Not (x = y)
    apart true false /\ Not (apart true true) /\ Not (apart false false) :=
  And.intro Bool.noConfusion (And.intro (fun h => h rfl) (fun h => h rfl))

/-- A0073 (VALID) With "being identical to x" a quality, for every x, Black's two spheres are
    no longer indiscernible: the PII holds for logical reasons alone (Core
    `pii_with_identity_trivial`). The dispute is about which qualities count, which this
    theorem does not settle. -/
theorem black_with_identity_qualities : PII (fun (x a : Bool) => a = x) :=
  pii_with_identity_trivial

end Classics.LeibnizClarke

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.LeibnizClarke.black_spheres
#print axioms Classics.LeibnizClarke.black_weakly_discernible
#print axioms Classics.LeibnizClarke.black_with_identity_qualities
