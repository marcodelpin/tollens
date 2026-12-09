import Proofs.Core.Descriptions

/-
  Core - "greater than": maximal elements, connectedness, no maximum.

  Arguments from greatness (Anselm, Gaunilo's island) use a relation `G y x`, "y is
  greater than x", and a predicate `C x`, "x can be conceived". Three notions recur:
  - `NoneGreater`: x can be conceived and nothing greater than x can be conceived (a
    MAXIMAL conceivable thing);
  - `Connected`: of two distinct things one is greater; it makes a maximal thing UNIQUE
    (`unique_none_greater`), which is what licenses "THE greatest";
  - `NoMaximum`: every conceivable thing has a greater conceivable one (one more palm tree);
    it rules out any maximal thing (`no_none_greater_of_no_maximum`).
  The quantifiers are the free ones of Core/Descriptions.lean (they skip the null
  individual).
  The classical form of the last two notions, with every member of the type counted and no
  conceivability predicate, is `Maximal` and `Unbounded`: with no maximum nothing is maximal
  (`not_maximal_of_unbounded`). Leibniz's best possible world is a maximal world of this kind.

  Used by: Classics/Anselm.lean (A0031 Anselm, A0032 Gaunilo), Classics/Evil.lean (A0043 Leibniz, the
  best possible world; A0046 Leibniz against Voltaire).
-/

namespace Core.Greater

open Core.Descriptions (Is FEx)

/-- phi1 of O&Z: x can be conceived and nothing greater than x can be conceived. -/
def NoneGreater {U : Type} (null : U) (C : U -> Prop) (G : U -> U -> Prop) : U -> Prop :=
  fun x => C x /\ Not (FEx null (fun y => G y x /\ C y))

/-- Connectedness of "greater than" (O&Z 1991, the meaning postulate for G; Blumson
    connectivity): of two distinct things, one is greater. -/
def Connected {U : Type} (null : U) (G : U -> U -> Prop) : Prop :=
  forall x, Not (x = null) -> forall y, Not (y = null) -> G x y \/ G y x \/ Is null x y

/-- No maximum: every conceivable thing has a greater conceivable thing (any conceivable
    island can be improved, e.g. one more palm tree; Plantinga, as reported by the Stanford
    Encyclopedia of Philosophy, "Ontological Arguments", Sec. 11; Rushby 2013, Sec. 4). -/
def NoMaximum {U : Type} (null : U) (C : U -> Prop) (G : U -> U -> Prop) : Prop :=
  forall x, Not (x = null) -> C x -> exists y, Not (y = null) /\ G y x /\ C y

/-- Lemma 2 of O&Z 1991 (p. 518, as cited by Blumson): with connectedness, at most one thing
    satisfies NoneGreater. -/
theorem unique_none_greater {U : Type} {null : U} (C : U -> Prop) (G : U -> U -> Prop)
    (conn : Connected null G) (x : U) (hx0 : Not (x = null)) (hx : NoneGreater null C G x) :
    forall y, Not (y = null) -> NoneGreater null C G y -> Is null x y := by
  intro y hy0 hy
  cases conn x hx0 y hy0 with
  | inl hxy => exact False.elim (hy.2 (Exists.intro x (And.intro hx0 (And.intro hxy hx.1))))
  | inr h =>
    cases h with
    | inl hyx => exact False.elim (hx.2 (Exists.intro y (And.intro hy0 (And.intro hyx hy.1))))
    | inr e => exact e

/-- With no maximum, nothing is maximal: no conceivable thing has none greater. -/
theorem no_none_greater_of_no_maximum {U : Type} {null : U} (C : U -> Prop)
    (G : U -> U -> Prop) (no_maximum : NoMaximum null C G) :
    Not (FEx null (NoneGreater null C G)) := by
  intro h
  cases h with
  | intro x hx =>
    cases no_maximum x hx.1 hx.2.1 with
    | intro y hy => exact hx.2.2 (Exists.intro y (And.intro hy.1 (And.intro hy.2.1 hy.2.2)))

/-- Classical form: x is maximal, nothing is greater than x. -/
def Maximal {U : Type} (G : U -> U -> Prop) (x : U) : Prop := forall y, Not (G y x)

/-- Classical form of no maximum: everything has something greater. -/
def Unbounded {U : Type} (G : U -> U -> Prop) : Prop := forall x, exists y, G y x

/-- With no maximum, nothing is maximal (classical form). -/
theorem not_maximal_of_unbounded {U : Type} (G : U -> U -> Prop) (unbounded : Unbounded G)
    (x : U) : Not (Maximal G x) := by
  cases unbounded x with
  | intro y hy => exact fun hx => hx y hy

end Core.Greater
