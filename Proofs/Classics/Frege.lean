import Proofs.Core.Diagonal

/-
  Classic arguments - Frege's Basic Law V and Russell's paradox (letter of 16 June 1902), and
  the repairs: Frege's own amendment (Grundgesetze II, Appendix, 1903) and a typed reading.

  A0062: Basic Law V (Grundgesetze I, par. 20, Axiom V), for concepts: the extension of F is the
  extension of G if and only if the same objects fall under F and under G. With every concept
  having an extension that is an OBJECT of the same domain, the law is INCONSISTENT. The
  decisive half is Vb ("same extension, then the same objects"); Va alone has a model.
  A0063: the two repairs. Read with extensions one type up, Basic Law V has a model; Frege's
  amended law V' has a model with ONE object and none with two (nor in any domain with a
  fixed-point-free injective map), the verdict published by Quine (1955) and Cook (2019).

  Prior formalization: the core of A0062, "no injective map from the sets on a type to the
  type", is a theorem of Lean's Mathlib (`Function.cantor_injective`, Mathlib/Logic/Function/
  Basic.lean, read); Russell's paradox for sets is `ru` in Metamath's set.mm
  (https://us.metamath.org/mpeuni/ru.html, read), and a type-theoretic version (Coquand) is a
  lecture file of the Logical Verification course (LoVe12_Russell.lean, read). No machine-checked
  formalization of Basic Law V with Frege's two derivations, or of Frege's amendment V', was
  found (searches in classics/README.md). The encoding here is independent and uses core Lean only.

  Sources (checked 2026-12-07):
  - B. Russell, letter to Frege of 16 June 1902, in J. van Heijenoort (ed.), From Frege to
    Goedel (1967), p. 125, as quoted in H. Deutsch, O. Marshall and A. D. Irvine,
    "Russell's Paradox", Stanford Encyclopedia of Philosophy, Sec. 2.4,
    https://plato.stanford.edu/entries/russell-paradox/
    ("Let w be the predicate of being a predicate that cannot be predicated of itself ...
    there is no class (as a whole) of those classes which, as wholes, are not members of
    themselves")
  - G. Frege, Grundgesetze der Arithmetik II (1903), Appendix, pp. 253-265, tr. P. Geach in
    P. Geach and M. Black (eds.), Translations from the Philosophical Writings of Gottlob Frege,
    pp. 234-244, Internet Archive,
    Geach, P. and Black, M. (eds.) (1952), Translations from the Philosophical Writings of Gottlob Frege, Blackwell
    (p. 234: "Can we always infer from one concept's coinciding in extension with another
    concept that any object that falls under the one falls under the other likewise?"; p. 243:
    "The extension of one concept coincides with that of another when every object that falls
    under the first concept, except the extension of the first concept, falls under the second
    concept likewise", and the converse)
  - E. N. Zalta, "Frege's Theorem and Foundations for Arithmetic", Stanford Encyclopedia of
    Philosophy, Sec. 2.4-2.6, https://plato.stanford.edu/entries/frege-theorem/ (Basic Law V for
    concepts; the two derivations of the contradiction in the Appendix)
  - H. Deutsch, O. Marshall and A. D. Irvine, "Russell's Paradox", SEP, Sec. 3.2 and the supplement
    "Frege's and Russell's Ways Out of the Paradox",
    https://plato.stanford.edu/entries/russell-paradox/supplement.html ((V') "is not satisfiable
    in a domain containing more than two elements (Cook, 2019, theorem 15.2.11)", "satisfied in a
    domain of only one element", in Frege's system "satisfiable only by at most one element";
    Geach 1956, Quine 1955, Lesniewski as written up by Sobocinski)

  Main declarations: A0062 basic_law_V_inconsistent, law_Vb_inconsistent (INCONSISTENT),
  law_Va_alone_consistent (CONSISTENT), law_of_extensions (VALID from Vb), russell_class
  (INCONSISTENT), russell_predicate (INCONSISTENT); A0063 typed_law_V_consistent (CONSISTENT),
  collapse_types_inconsistent (INCONSISTENT), way_out_no_self_membership (VALID),
  way_out_one_object (CONSISTENT), way_out_inconsistent_with_derangement and
  way_out_two_objects (INCONSISTENT).
-/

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

end Classics.Frege
