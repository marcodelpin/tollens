/-
  Core - indiscernibility and the identity of indiscernibles.

  Two things are INDISCERNIBLE with respect to a family of qualities when every quality of
  the family holds of both or of neither (`Indiscernible`). The identity of indiscernibles
  (PII) for that family says that indiscernible things are one and the same (`PII`). The
  family is always an explicit parameter: the principle says nothing until one fixes which
  qualities count.

  - The converse, the indiscernibility of identicals, holds for every family
    (`identicals_indiscernible`); it is not in dispute.
  - If "being identical to x" counts as a quality, for every x, the PII holds trivially
    (`pii_with_identity_trivial`): the principle is substantive only for a family that
    excludes such properties (SEP "The Identity of Indiscernibles", Sec. 2, "non-trivializing"
    properties). A Lean 4 proof of the trivial version over ALL predicates exists
    (mdnestor/MiscLean, identity_of_indiscernibles.lean).
  - Two distinct indiscernible things refute the PII for that family (`twins_refute_pii`):
    the form of Black's two spheres (A0073).
  - A map that preserves every quality sends each thing to an indiscernible one
    (`preserves_indiscernible`); with the PII such a map moves nothing
    (`pii_fixes_preserving_map`): the form of Leibniz's shift argument (A0072).

  Used by: Classics/LeibnizClarke.lean (A0072 the shift argument and Clarke's reply, A0073 Black's
  two spheres), Classics/Euthyphro.lean (A0068, Socrates: the indiscernibility of identicals
  refutes "holy" = "dear to the gods").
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

/-- Indiscernibility is reflexive. -/
theorem indiscernible_refl {Q A : Type} (qual : Q -> A -> Prop) (a : A) :
    Indiscernible qual a a :=
  fun _ => Iff.intro id id

/-- Indiscernibility is symmetric. -/
theorem indiscernible_symm {Q A : Type} (qual : Q -> A -> Prop) {a b : A}
    (h : Indiscernible qual a b) : Indiscernible qual b a :=
  fun q => (h q).symm

/-- Indiscernibility is transitive. -/
theorem indiscernible_trans {Q A : Type} (qual : Q -> A -> Prop) {a b c : A}
    (h1 : Indiscernible qual a b) (h2 : Indiscernible qual b c) : Indiscernible qual a c :=
  fun q => (h1 q).trans (h2 q)

/-- The indiscernibility of identicals: the same thing has the same qualities, for every
    family. -/
theorem identicals_indiscernible {Q A : Type} (qual : Q -> A -> Prop) {a b : A} (h : a = b) :
    Indiscernible qual a b := by
  rw [h]
  exact indiscernible_refl qual b

/-- With "being identical to x" a quality for every x, the PII holds for logical reasons
    alone: what has every quality of `a` has the quality "being identical to a". -/
theorem pii_with_identity_trivial {A : Type} : PII (fun (x a : A) => a = x) :=
  fun a _ h => ((h a).1 rfl).symm

/-- Two distinct things indiscernible in the family refute the PII for that family. -/
theorem twins_refute_pii {Q A : Type} (qual : Q -> A -> Prop) (a b : A)
    (hind : Indiscernible qual a b) (hne : Not (a = b)) : Not (PII qual) :=
  fun hpii => hne (hpii a b hind)

/-- A quality-preserving map sends each thing to an indiscernible one. -/
theorem preserves_indiscernible {Q A : Type} (qual : Q -> A -> Prop) (f : A -> A)
    (hf : Preserves qual f) (a : A) : Indiscernible qual a (f a) :=
  fun q => (hf q a).symm

/-- With the PII, a quality-preserving map moves nothing. -/
theorem pii_fixes_preserving_map {Q A : Type} (qual : Q -> A -> Prop) (f : A -> A)
    (hpii : PII qual) (hf : Preserves qual f) (a : A) : f a = a :=
  (hpii a (f a) (preserves_indiscernible qual f hf a)).symm

end Core.Indiscernibles
