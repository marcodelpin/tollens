/-
  A0033 (was K6) - Aquinas, Prima via (the argument from motion)
  Verdict: VALID with the regress premise stated as well-foundedness; countermodel without it (an infinite chain); uniqueness NOT given (two first movers)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Aquinas.lean of the repository (same statements, same proofs);
  the shared definitions they use are inlined from Proofs/Core/Regress.lean, Proofs/Core/Modal.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0033.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Core.Regress

namespace Core.Modal

/-- A modal proposition: true or false at each possible world. -/
abbrev MProp (W : Type) := W -> Prop

/-- Validity: true at every world. -/
def Valid {W : Type} (p : MProp W) : Prop := forall w, p w

end Core.Modal

namespace Classics.Aquinas

open Core.Modal (MProp Valid)

/-! ### A lemma on well-founded relations

  "No infinite regress" is stated as WELL-FOUNDEDNESS of the relation "y moves x" (or "y
  causes the necessity of x"): every non-empty collection has a member with no predecessor
  in the collection. Lean's `WellFounded` is a premise of each theorem, never built in.
  The two lemmas are proved once in Proofs/Core/Regress.lean and keep their names here. -/

/-- A well-founded relation has a minimal element in every non-empty collection. -/
theorem wf_min {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) (S : A -> Prop)
    (h : exists a, S a) : exists m, S m /\ forall y, R y m -> Not (S y) :=
  Core.Regress.wf_min wf S h

/-- A well-founded relation is irreflexive: nothing precedes itself. -/
theorem wf_irrefl {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) :
    forall x, Not (R x x) :=
  Core.Regress.wf_irrefl wf

/-! ### A0033 - Prima via (the argument from motion) -/

/-- x is moved: something moves x. `moves y x` reads "y puts x in motion". -/
def Moved {T : Type} (moves : T -> T -> Prop) (x : T) : Prop := exists y, moves y x

/-- A first mover: it moves something and is put in motion by no other ("primum movens, quod
    a nullo movetur"). -/
def FirstMover {T : Type} (moves : T -> T -> Prop) (m : T) : Prop :=
  (exists x, moves m x) /\ Not (Moved moves m)

/-- Premise "whatever is moved is moved by another" (omne quod movetur ab alio movetur):
    nothing moves itself. -/
def ByAnother {T : Type} (moves : T -> T -> Prop) : Prop := forall x y, moves y x -> Not (y = x)

/-- A0033 (VALID) Prima via. From "no infinite regress of movers" (well-foundedness of "moves")
    and "something is moved" (certum est ... aliqua moveri), a first mover exists: a mover
    put in motion by no other. Text: ST I q.2 a.3 co. Our verdict, new formal work (no
    published machine-checked version found). Proof: among the things that move something,
    take a minimal one for "moves"; whatever moved it would itself be a mover, hence it has
    no mover. The premise "moved by another" is NOT needed once the regress premise is
    well-foundedness: it follows from it (`prima_via_by_another_follows`). In Aquinas it is
    what generates the series; in this reading the regress premise carries the weight. -/
theorem prima_via_valid {T : Type} (moves : T -> T -> Prop)
    (no_regress : WellFounded moves) (something_moved : exists x, Moved moves x) :
    exists m, FirstMover moves m := by
  cases something_moved with
  | intro a ha =>
    cases ha with
    | intro b hb =>
      cases wf_min no_regress (fun y => exists x, moves y x) (Exists.intro b (Exists.intro a hb)) with
      | intro m hm =>
        refine Exists.intro m (And.intro hm.1 ?_)
        intro hmoved
        cases hmoved with
        | intro y hy => exact hm.2 y hy (Exists.intro m hy)

/-- Well-foundedness already gives "whatever is moved is moved by another". -/
theorem prima_via_by_another_follows {T : Type} (moves : T -> T -> Prop)
    (no_regress : WellFounded moves) : ByAnother moves :=
  fun x y h e => wf_irrefl no_regress x (by rw [e] at h; exact h)

/-- The regress premise is decisive. Countermodel: the natural numbers, n + 1 moves n (an
    infinite chain). Every moved thing is moved by another, something is moved, and nothing
    is a first mover; so "moves" is not well-founded here. -/
theorem prima_via_needs_no_regress :
    ByAnother (fun (y x : Nat) => y = x + 1) /\ (exists x, Moved (fun (y x : Nat) => y = x + 1) x) /\
    Not (exists m, FirstMover (fun (y x : Nat) => y = x + 1) m) := by
  refine And.intro ?ba (And.intro ?sm ?nf)
  case ba => intro x y h e; omega
  case sm => exact Exists.intro 0 (Exists.intro 1 rfl)
  case nf =>
    intro h
    cases h with
    | intro m hm => exact hm.2 (Exists.intro (m + 1) rfl)

/-- What the Prima via does NOT give: uniqueness. In this model 0 moves 2 and 1 moves 3;
    every premise holds and there are two distinct first movers. "This everyone understands
    to be God" needs a further premise. -/
theorem prima_via_not_unique :
    WellFounded (fun (y x : Nat) => (y = 0 /\ x = 2) \/ (y = 1 /\ x = 3)) /\
    FirstMover (fun (y x : Nat) => (y = 0 /\ x = 2) \/ (y = 1 /\ x = 3)) 0 /\
    FirstMover (fun (y x : Nat) => (y = 0 /\ x = 2) \/ (y = 1 /\ x = 3)) 1 := by
  refine And.intro ?wf (And.intro ?f0 ?f1)
  case wf =>
    exact WellFounded.intro (fun x => Acc.intro x (fun y hy => Acc.intro y (fun z hz =>
      False.elim (by omega))))
  case f0 =>
    refine And.intro (Exists.intro 2 (Or.inl (And.intro rfl rfl))) ?_
    intro h
    cases h with
    | intro y hy => omega
  case f1 =>
    refine And.intro (Exists.intro 3 (Or.inr (And.intro rfl rfl))) ?_
    intro h
    cases h with
    | intro y hy => omega

end Classics.Aquinas

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Aquinas.prima_via_valid
#print axioms Classics.Aquinas.prima_via_by_another_follows
#print axioms Classics.Aquinas.prima_via_needs_no_regress
#print axioms Classics.Aquinas.prima_via_not_unique
