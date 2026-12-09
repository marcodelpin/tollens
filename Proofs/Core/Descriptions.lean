/-
  Core - definite descriptions in a negative free logic.

  "The so-and-so" ("that than which none greater can be conceived", "the perfect island")
  is a DEFINITE DESCRIPTION. In a free logic a description may fail to denote, and an atomic
  predication about a term that denotes nothing is false (negativity). This is the reading
  of Oppenheimer and Zalta (1991) and of Blumson's Isabelle embedding (2017).

  Every Lean term denotes, so a NULL individual `null` stands for "denotes nothing"; the
  free quantifiers range over the individuals other than `null`; `atomic` is a predicate of
  predicates, and WHICH predicates are atomic is always a premise, never built in. The logic
  itself is a structure of three axioms (`FreeDescLogic`), taken as an explicit hypothesis.

  Used by: Classics/Anselm.lean (Anselm, Gaunilo), Core/Greater.lean, Classics/Cogito.lean
  (A0053, the cogito when the name "I" may fail to denote).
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

/-- Description Theorem 1 (O&Z 1991 p. 513): if x is the only phi, x is the phi. -/
theorem desc_thm1 {U : Type} {null : U} {atomic : (U -> Prop) -> Prop}
    {desc : (U -> Prop) -> U} (L : FreeDescLogic null atomic desc) (phi : U -> Prop) (x : U)
    (hx0 : Not (x = null)) (hx : phi x) (huniq : forall y, Not (y = null) -> phi y -> Is null x y) :
    Is null x (desc phi) :=
  (L.description phi (Is null x) (L.identity_atomic x)).mpr
    (Exists.intro x (And.intro hx0 (And.intro hx (And.intro huniq (And.intro hx0 rfl)))))

/-- Description Theorem 2 (O&Z 1991 p. 514; Blumson lemma_1): if something is the phi, the
    phi is phi. -/
theorem desc_thm2 {U : Type} {null : U} {atomic : (U -> Prop) -> Prop}
    {desc : (U -> Prop) -> U} (L : FreeDescLogic null atomic desc) (phi : U -> Prop) (a : U)
    (h : Is null a (desc phi)) : phi (desc phi) := by
  cases (L.description phi (Is null a) (L.identity_atomic a)).mp h with
  | intro x hx =>
    have hax : a = x := hx.2.2.2.2
    have had : a = desc phi := h.2
    rw [<- had, hax]
    exact hx.2.1

/-- Description Theorem 3 (O&Z 2011 p. 345; Blumson description_theorem_3): if an ATOMIC
    predicate is true of the phi, the phi denotes. It rests on negativity. -/
theorem desc_thm3 {U : Type} {null : U} {atomic : (U -> Prop) -> Prop}
    {desc : (U -> Prop) -> U} (L : FreeDescLogic null atomic desc) (psi phi : U -> Prop)
    (ha : atomic psi) (h : psi (desc phi)) : Not (desc phi = null) := by
  intro e
  rw [e] at h
  exact L.negativity psi ha h

end Core.Descriptions
