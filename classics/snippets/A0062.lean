/-
  A0062 (was K35) - Frege's Basic Law V and Russell's paradox (letter of 16 June 1902)
  Verdict: INCONSISTENT: Basic Law V with extensions as objects of the same domain (Frege's first derivation, and Russell's class); the half Vb alone is enough, Va alone CONSISTENT (a model); the predicate version of Russell's letter is INCONSISTENT with unrestricted comprehension for predicates
  Reading: a verdict says what follows from which premises; it does not say which premises, or which logic, to accept.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Frege.lean of the repository (same statements, same proofs);
  the Core declarations they use are inlined from Proofs/Core/Diagonal.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0062.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

namespace Classics.Frege

/-! ### A0062 - Basic Law V and Russell's paradox

  Encoding: `A` the objects; a concept is a predicate `A -> Prop`; `ext F` the extension of F,
  an object of A (Frege: every concept has an extension, and extensions are objects). Basic Law
  V in both directions: `ext F = ext G <-> forall x, F x <-> G x`. Comprehension is built into
  the encoding: any Lean predicate on A is a concept. Membership is Frege's: x is a member of y
  when y is the extension of some concept under which x falls (SEP "Frege's Theorem", Sec. 2.4,
  Law of Extensions). -/

/-- Frege's membership: x is a member of y when y is the extension of a concept x falls under. -/
def Mem {A : Type} (ext : (A -> Prop) -> A) (x y : A) : Prop :=
  exists F, ext F = y /\ F x

/-- A0062 (INCONSISTENT) Basic Law V, both directions, with extensions as objects of the same
    domain. Frege's first derivation in the Appendix: the concept "x is the extension of some
    concept under which x does not fall" (Core `diag`). Premise used: only the left-to-right
    half of `law_V`. -/
theorem basic_law_V_inconsistent {A : Type} (ext : (A -> Prop) -> A)
    (law_V : forall F G, ext F = ext G <-> forall x, F x <-> G x) : False :=
  Core.Diagonal.no_extension_map ext (fun F G h => (law_V F G).1 h)

/-- A0062 (INCONSISTENT) The decisive half, Vb, alone: "if two concepts have the same extension,
    the same objects fall under them" (Frege's question on p. 234 of the translation). -/
theorem law_Vb_inconsistent {A : Type} (ext : (A -> Prop) -> A)
    (law_Vb : forall F G, ext F = ext G -> forall x, F x <-> G x) : False :=
  Core.Diagonal.no_extension_map ext law_Vb

/-- A0062 (CONSISTENT) The other half, Va ("coextensive concepts have the same extension"), alone
    has a model: one object, every extension is that object. In the same model Vb fails. -/
theorem law_Va_alone_consistent :
    (forall F G : Unit -> Prop, (forall x, F x <-> G x) ->
      (fun (_ : Unit -> Prop) => ()) F = (fun (_ : Unit -> Prop) => ()) G) /\
    Not (forall F G : Unit -> Prop, (fun (_ : Unit -> Prop) => ()) F = (fun (_ : Unit -> Prop) => ()) G ->
      forall x, F x <-> G x) :=
  And.intro (fun _ _ _ => rfl)
    (fun h => (h (fun _ => True) (fun _ => False) rfl ()).1 trivial)

/-- A0062 (VALID from Vb) The Law of Extensions (Grundgesetze I, par. 55, Theorem 1): an object
    is a member of the extension of F exactly when it falls under F. -/
theorem law_of_extensions {A : Type} (ext : (A -> Prop) -> A)
    (law_Vb : forall F G, ext F = ext G -> forall x, F x <-> G x) (F : A -> Prop) (x : A) :
    Mem ext x (ext F) <-> F x :=
  Iff.intro
    (fun h => match h with
      | Exists.intro G hG => (law_Vb G F hG.1 x).1 hG.2)
    (fun h => Exists.intro F (And.intro rfl h))

/-- A0062 (INCONSISTENT) Russell's class, Frege's second derivation: the extension R of "x is not
    a member of itself" is a member of itself exactly when it is not. Premise used: Vb. -/
theorem russell_class {A : Type} (ext : (A -> Prop) -> A)
    (law_Vb : forall F G, ext F = ext G -> forall x, F x <-> G x) : False :=
  have h : Mem ext (ext (fun x => Not (Mem ext x x))) (ext (fun x => Not (Mem ext x x))) <->
      Not (Mem ext (ext (fun x => Not (Mem ext x x))) (ext (fun x => Not (Mem ext x x)))) :=
    law_of_extensions ext law_Vb (fun x => Not (Mem ext x x)) (ext (fun x => Not (Mem ext x x)))
  have n : Not (Mem ext (ext (fun x => Not (Mem ext x x))) (ext (fun x => Not (Mem ext x x)))) :=
    fun m => h.1 m m
  n (h.2 n)

/-- A0062 (INCONSISTENT) The predicate version of Russell's letter: if predicates are things a
    predicate can apply to (`app w p`: w is predicated of p) and every condition on predicates is
    expressed by some predicate (`comprehension`), then "w: being a predicate that cannot be
    predicated of itself" both is and is not predicated of itself (Core `no_surjection`). -/
theorem russell_predicate {P : Type} (app : P -> P -> Prop)
    (comprehension : forall phi : P -> Prop, exists w, forall p, app w p <-> phi p) : False :=
  Core.Diagonal.no_surjection app comprehension

end Classics.Frege

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Frege.basic_law_V_inconsistent
#print axioms Classics.Frege.law_Vb_inconsistent
#print axioms Classics.Frege.law_Va_alone_consistent
#print axioms Classics.Frege.law_of_extensions
#print axioms Classics.Frege.russell_class
#print axioms Classics.Frege.russell_predicate
