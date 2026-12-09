/-
  NEGATIVE CONTROL for A0063 (was K36) - The repairs: a typed reading of Basic Law V, and Frege's way out (Appendix, V')

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): False from V' without "p_moves" (the identity map; way_out_one_object is a model), and from a map back without "j_injective" (typed_law_V_consistent is a model); same generic proof.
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

/-! ### A0063 - The repairs: a typed reading, and Frege's way out

  The typed reading (Russell 1903, Appendix B, and later the theory of types): extensions of
  concepts on A are not objects of A but of a type one level up, so "x is a member of x" cannot
  even be written. Frege's way out (Appendix, p. 243 of the translation): keep extensions as
  objects, but let two concepts have the same extension when they agree on every object except
  the extensions themselves:
    (V') ext F = ext G <-> forall x, x /= ext F -> x /= ext G -> (F x <-> G x). -/

/-- A0063 (CONSISTENT) The typed reading: extensions of concepts on A are objects of the type
    `A -> Prop` one level up, and the extension of F is F itself. Basic Law V then holds in both
    directions, for every type A. The proof uses function and propositional extensionality
    (`funext`, `propext`), which is where the axioms printed for this theorem come from. -/
theorem typed_law_V_consistent {A : Type} :
    forall F G : A -> Prop, (fun (H : A -> Prop) => H) F = (fun (H : A -> Prop) => H) G <->
      forall x, F x <-> G x :=
  fun _ _ => Iff.intro
    (fun h x => Iff.of_eq (congrFun h x))
    (fun h => funext (fun x => propext (h x)))

/-- A0063 (INCONSISTENT) The typed reading is safe only while the levels stay apart: any map back
    from concepts to objects that keeps different concepts apart (`j_injective`) restores the
    diagonal argument of A0062 (Core `no_extension_map`). -/
theorem collapse_types_inconsistent {A : Type} (j : (A -> Prop) -> A)
    (j_injective : forall F G, j F = j G -> F = G) : False :=
  Core.Diagonal.no_extension_map j (fun F G h x => Iff.of_eq (congrFun (j_injective F G h) x))

/-- Frege's restricted membership after the amendment (SEP supplement): x is a member of y when
    x is distinct from y and y is the extension of a concept under which x falls. -/
def MemR {A : Type} (ext : (A -> Prop) -> A) (x y : A) : Prop :=
  Not (x = y) /\ exists F, ext F = y /\ F x

/-- A0063 (VALID) After the amendment no object is a member of itself, so the Russell class of
    A0062 cannot be formed: "no extension is a member of itself" (SEP supplement). No premise. -/
theorem way_out_no_self_membership {A : Type} (ext : (A -> Prop) -> A) (y : A) :
    Not (MemR ext y y) :=
  fun h => h.1 rfl

/-- A0063 (CONSISTENT) V', both directions, has a model with one object (SEP supplement, citing
    Cook 2019, 15.2.12): the extension of every concept is that object; the right-hand side
    is vacuous, since there is no other object. -/
theorem way_out_one_object :
    forall F G : Unit -> Prop,
      (fun (_ : Unit -> Prop) => ()) F = (fun (_ : Unit -> Prop) => ()) G <->
      forall x : Unit, Not (x = ()) -> Not (x = ()) -> (F x <-> G x) :=
  fun _ _ => Iff.intro (fun _ _ h1 _ => absurd rfl h1) (fun _ => rfl)

/-- The diagonal concept for V': "y falls under no concept whose extension e has p e = y". -/
def wayDiag {A : Type} (ext : (A -> Prop) -> A) (p : A -> A) (y : A) : Prop :=
  forall e (F : A -> Prop), p e = y -> ext F = e -> Not (F y)

/-- A0063 (INCONSISTENT) The left-to-right half of V' fails in every domain with a map `p` that
    is injective and moves every object (two objects swapped; a cycle; in an infinite domain a
    shift). With G = `wayDiag ext p` and e0 its extension, the object p e0 is not e0, and G
    both holds and fails at p e0. Premises used: `way_out_b`, `p_injective`, `p_moves`. -/
theorem way_out_inconsistent_with_derangement {A : Type} (ext : (A -> Prop) -> A)
    (way_out_b : forall F G, ext F = ext G ->
      forall x, Not (x = ext F) -> Not (x = ext G) -> (F x <-> G x))
    (p : A -> A) (p_injective : forall a b, p a = p b -> a = b)
    (p_moves : forall a, Not (p a = a)) : False :=
  have nG : Not (wayDiag ext p (p (ext (wayDiag ext p)))) :=
    fun hg => hg _ (wayDiag ext p) rfl rfl hg
  have hy : Not (p (ext (wayDiag ext p)) = ext (wayDiag ext p)) := p_moves _
  nG (fun _ F hpe hext hFy =>
    have hFG : ext F = ext (wayDiag ext p) := hext.trans (p_injective _ _ hpe)
    nG ((way_out_b F _ hFG _ (fun h => hy (h.trans hFG)) hy).1 hFy))

/-- A0063 (INCONSISTENT) With exactly two objects (`Bool`) the left-to-right half of V' has no
    model: swapping the two objects is injective and moves both. In Frege's system there are at
    least two objects, the True and the False (SEP supplement). -/
theorem way_out_two_objects (ext : (Bool -> Prop) -> Bool) :
    Not (forall F G, ext F = ext G ->
      forall x, Not (x = ext F) -> Not (x = ext G) -> (F x <-> G x)) :=
  fun way_out_b => way_out_inconsistent_with_derangement ext way_out_b (fun b => !b)
    (fun a b h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide))
    (fun a => by cases a <;> decide)

theorem way_out_inconsistent_with_derangement_twin {A : Type} (ext : (A -> Prop) -> A)
    (way_out_b : forall F G, ext F = ext G ->
      forall x, Not (x = ext F) -> Not (x = ext G) -> (F x <-> G x))
    (p : A -> A) (p_injective : forall a b, p a = p b -> a = b)
    (p_moves : forall a, Not (p a = a)) : False := by
  first | assumption | trivial | grind | solve_by_elim [way_out_inconsistent_with_derangement] | (apply way_out_inconsistent_with_derangement <;> assumption)

theorem collapse_types_inconsistent_twin {A : Type} (j : (A -> Prop) -> A)
    (j_injective : forall F G, j F = j G -> F = G) : False := by
  first | assumption | trivial | grind | solve_by_elim [collapse_types_inconsistent] | (apply collapse_types_inconsistent <;> assumption)

-- CONTROL A0063.1 way_out_inconsistent_with_derangement: drop premise "p_moves" (way_out_one_object is a model)
theorem way_out_control {A : Type} (ext : (A -> Prop) -> A)
    (way_out_b : forall F G, ext F = ext G ->
      forall x, Not (x = ext F) -> Not (x = ext G) -> (F x <-> G x))
    (p : A -> A) (p_injective : forall a b, p a = p b -> a = b) : False := by
  first | assumption | trivial | grind | solve_by_elim [way_out_inconsistent_with_derangement] | (apply way_out_inconsistent_with_derangement <;> assumption)

-- CONTROL A0063.2 collapse_types_inconsistent: drop premise "j_injective" (typed_law_V_consistent is a model)
theorem collapse_control {A : Type} (j : (A -> Prop) -> A) : False := by
  first | assumption | trivial | grind | solve_by_elim [collapse_types_inconsistent] | (apply collapse_types_inconsistent <;> assumption)

end Classics.Frege
