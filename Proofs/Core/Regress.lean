/-
  Core - well-foundedness: "no infinite regress".

  "There is no infinite regress of movers (or causes)" is stated as the WELL-FOUNDEDNESS of
  the relation `R y x` ("y moves x", "y causes x"): every non-empty collection has a member
  with no predecessor in the collection. Lean's own `WellFounded` is used, and it is always
  a named PREMISE of a theorem, never built in.

  The basic facts: a well-founded relation has a minimal element in every non-empty
  collection (`wf_min`), nothing precedes itself (`wf_irrefl`), and there is no infinite
  descending chain (`wf_no_descending_chain`); the natural numbers with "n + 1 precedes n"
  are the standard infinite regress, and that relation is not well-founded
  (`succ_chain_not_wf`).

  Used by: Classics/Aquinas.lean (Prima via, Tertia via, Hume's objections),
  Classics/Paley.lean (A0049, Hume: a designer of the designer) and Classics/Contingency.lean
  (A0070, Copleston's chain of reasons).
-/

namespace Core.Regress

/-- A well-founded relation has a minimal element in every non-empty collection. -/
theorem wf_min {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) (S : A -> Prop)
    (h : exists a, S a) : exists m, S m /\ forall y, R y m -> Not (S y) := by
  apply Classical.byContradiction
  intro hno
  have none : forall x, Not (S x) := fun x =>
    WellFounded.induction (C := fun x => Not (S x)) wf x
      (fun z ih hz => hno (Exists.intro z (And.intro hz (fun y hy hSy => ih y hy hSy))))
  cases h with
  | intro a ha => exact none a ha

/-- A well-founded relation is irreflexive: nothing precedes itself. -/
theorem wf_irrefl {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) :
    forall x, Not (R x x) := fun x =>
  WellFounded.induction (C := fun x => Not (R x x)) wf x (fun z ih hz => ih z hz hz)

/-- A well-founded relation has no infinite descending chain f 0, f 1, f 2, ... in which
    each member is preceded by the next one. -/
theorem wf_no_descending_chain {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) :
    Not (exists f : Nat -> A, forall n, R (f (n + 1)) (f n)) := by
  intro h
  cases h with
  | intro f hf =>
    cases wf_min wf (fun a => exists n, f n = a) (Exists.intro (f 0) (Exists.intro 0 rfl)) with
    | intro m hm =>
      cases hm.1 with
      | intro n hn =>
        have hR : R (f (n + 1)) m := by rw [<- hn]; exact hf n
        exact hm.2 (f (n + 1)) hR (Exists.intro (n + 1) rfl)

/-- The infinite regress of the natural numbers, "n + 1 precedes n", is not well-founded. -/
theorem succ_chain_not_wf : Not (WellFounded (fun (y x : Nat) => y = x + 1)) :=
  fun wf => wf_no_descending_chain wf (Exists.intro (fun n => n) (fun _ => rfl))

end Core.Regress
