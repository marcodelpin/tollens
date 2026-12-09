/-
  NEGATIVE CONTROL for A0073 (was K46) - Black's two spheres (1952) and the identity of indiscernibles

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the identity of indiscernibles for Black's qualities, and a sphere at that distance from itself; same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

theorem black_with_identity_qualities_twin : PII (fun (x a : Bool) => a = x) := by
  first | assumption | trivial | grind | solve_by_elim [black_with_identity_qualities] | (apply black_with_identity_qualities <;> assumption)

-- CONTROL A0073.1 the identity of indiscernibles for Black's qualities (black_spheres refutes it)
theorem black_pii_control : PII black_qual := by
  first | assumption | trivial | grind | solve_by_elim [black_spheres] | (apply black_spheres <;> assumption)

-- CONTROL A0073.2 a sphere at that distance from itself (black_weakly_discernible)
theorem apart_self_control :
    let apart := fun (x y : Bool) => Not (x = y)
    apart true true := by
  first | assumption | trivial | grind | solve_by_elim [black_weakly_discernible] | (apply black_weakly_discernible <;> assumption)

end Classics.LeibnizClarke
