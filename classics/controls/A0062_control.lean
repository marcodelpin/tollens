/-
  NEGATIVE CONTROL for A0062 (was K35) - Frege's Basic Law V and Russell's paradox (letter of 16 June 1902)

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): False from Va alone (law_Va_alone_consistent is a model), and the predicate version without comprehension; same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

theorem law_Vb_inconsistent_twin {A : Type} (ext : (A -> Prop) -> A)
    (law_Vb : forall F G, ext F = ext G -> forall x, F x <-> G x) : False := by
  first | assumption | trivial | grind | solve_by_elim [law_Vb_inconsistent] | (apply law_Vb_inconsistent <;> assumption)

theorem russell_predicate_twin {P : Type} (app : P -> P -> Prop)
    (comprehension : forall phi : P -> Prop, exists w, forall p, app w p <-> phi p) : False := by
  first | assumption | trivial | grind | solve_by_elim [russell_predicate] | (apply russell_predicate <;> assumption)

-- CONTROL A0062.1 law_Vb_inconsistent: replace Vb by Va (law_Va_alone_consistent is a model)
theorem va_control {A : Type} (ext : (A -> Prop) -> A)
    (law_Va : forall F G, (forall x, F x <-> G x) -> ext F = ext G) : False := by
  first | assumption | trivial | grind | solve_by_elim [law_Vb_inconsistent] | (apply law_Vb_inconsistent <;> assumption)

-- CONTROL A0062.2 russell_predicate: drop premise "comprehension"
theorem predicate_control {P : Type} (app : P -> P -> Prop) : False := by
  first | assumption | trivial | grind | solve_by_elim [russell_predicate] | (apply russell_predicate <;> assumption)

end Classics.Frege
