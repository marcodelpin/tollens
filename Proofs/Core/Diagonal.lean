/-
  Core - the diagonal argument: no type holds a faithful copy of its own concepts.

  A concept on a type A is a predicate `A -> Prop`. The diagonal argument (Cantor 1891,
  used by Russell in 1901-1902) shows two things, both without any axiom:

  - no map `ext` from concepts on A to objects of A can send concepts that differ to objects
    that differ (`no_extension_map`). The proof builds the concept "x is the extension of some
    concept under which x does not fall" and asks whether its own extension falls under it;
  - no family of concepts indexed by A contains, up to coextension, every concept on A
    (`no_surjection`). The proof builds "x does not apply to itself".

  Both are statements about a SINGLE type. If extensions live in a DIFFERENT type, as in a
  typed reading, nothing here applies, and a model exists (Classics/Frege.lean, A0063).

  Used by: Classics/Frege.lean (A0062, Frege's Basic Law V and Russell's paradox, in the class
  version and in the predicate version of Russell's letter; A0063, why a typed reading avoids it).
-/

namespace Core.Diagonal

/-- The diagonal concept of a map `ext` from concepts to objects: "x is the extension of some
    concept under which x does not fall" (Frege, Grundgesetze II, Appendix; SEP "Frege's Theorem
    and Foundations for Arithmetic", Sec. 2.5). -/
def diag {A : Type} (ext : (A -> Prop) -> A) (x : A) : Prop :=
  exists F, ext F = x /\ Not (F x)

/-- INCONSISTENT: a map from concepts on A to objects of A cannot satisfy "same extension, then
    the same objects fall under both concepts". Its own diagonal concept would fall under itself
    exactly when it does not. No axiom is used. -/
theorem no_extension_map {A : Type} (ext : (A -> Prop) -> A)
    (same_ext_same_objects : forall F G, ext F = ext G -> forall x, F x <-> G x) : False :=
  have h : Not (diag ext (ext (diag ext))) := fun hd =>
    match hd with
    | Exists.intro F hF => hF.2 ((same_ext_same_objects F (diag ext) hF.1 (ext (diag ext))).2 hd)
  h (Exists.intro (diag ext) (And.intro rfl h))

/-- INCONSISTENT: a family `g` of concepts indexed by A cannot contain every concept on A, even
    up to coextension. The concept "x does not apply to itself" is missing. No axiom is used. -/
theorem no_surjection {A : Type} (g : A -> A -> Prop) :
    Not (forall F : A -> Prop, exists a, forall x, g a x <-> F x) := fun h =>
  match h (fun x => Not (g x x)) with
  | Exists.intro a ha =>
    have n : Not (g a a) := fun hg => (ha a).1 hg hg
    n ((ha a).2 n)

end Core.Diagonal
