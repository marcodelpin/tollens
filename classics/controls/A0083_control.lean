/-
  NEGATIVE CONTROL for A0083 (was K56) - Kripke's sceptic: plus, quus and the finite record

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): plus_quus_agree without "hx"; sceptical_conclusion without "reduction" (primitive_meaning_model, A0084), without "uniqueness" and without "fidelity"; same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Classics.Wittgenstein

/-! ### A0083 - Kripke's sceptic: plus and quus

  A function on numbers is `Nat -> Nat -> Nat`. A record of past use is a finite list of
  computations `(x, y, z)`: asked "x + y", the answer was z. `Fits f r`: f gives every answer
  of r. `means f`: by "plus" the speaker means f. -/

/-- Kripke's quus: "x quus y = x + y, if x, y < 57; = 5 otherwise" (1982, p. 9). -/
def quus (x y : Nat) : Nat := if x < 57 /\ y < 57 then x + y else 5

/-- f gives every answer of the record. -/
def Fits (f : Nat -> Nat -> Nat) : List (Prod Nat (Prod Nat Nat)) -> Prop
  | [] => True
  | (x, y, z) :: rest => f x y = z /\ Fits f rest

/-- A number above every argument in the record. -/
def bound : List (Prod Nat (Prod Nat Nat)) -> Nat
  | [] => 0
  | (x, y, _) :: rest => x + y + 1 + bound rest

/-- The quus-like deviant of f: f below n, something else from n on. -/
def deviant (f : Nat -> Nat -> Nat) (n : Nat) : Nat -> Nat -> Nat :=
  fun x y => if x < n /\ y < n then f x y else f x y + 1

/-- A0083 (VALID) Plus and quus agree on every computation with numbers below 57 ("All, we
    have supposed, involved numbers smaller than 57", p. 8). -/
theorem plus_quus_agree (x y : Nat) (hx : x < 57) (hy : y < 57) : x + y = quus x y := by
  unfold quus
  split
  next => rfl
  next h => exact absurd (And.intro hx hy) h

/-- A0083 (VALID) They differ on 68 + 57: 125 against 5. -/
theorem plus_quus_differ : 68 + 57 = 125 /\ quus 68 57 = 5 := by decide

/-- The deviant fits every record that f fits, if the bound is not exceeded. -/
theorem fits_deviant (f : Nat -> Nat -> Nat) (n : Nat) :
    forall r : List (Prod Nat (Prod Nat Nat)), bound r <= n -> Fits f r -> Fits (deviant f n) r
  | [], _, _ => trivial
  | (x, y, z) :: rest, hb, hf => by
    have hb' : x + y + 1 + bound rest <= n := hb
    have hx : x < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right x y))
      (Nat.le_trans (Nat.le_add_right _ _) hb')
    have hy : y < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left y x))
      (Nat.le_trans (Nat.le_add_right _ _) hb')
    have hr : bound rest <= n := Nat.le_trans (Nat.le_add_left _ _) hb'
    refine And.intro ?_ (fits_deviant f n rest hr hf.2)
    show (if x < n /\ y < n then f x y else f x y + 1) = z
    split
    next => exact hf.1
    next h => exact absurd (And.intro hx hy) h

/-- A0083 (VALID) Every finite record of past use that fits a function fits two functions that differ beyond it:
    for every f that fits r there is a g that fits r and differs from f. "In the past I gave
    myself only a finite number of examples instantiating this function" (p. 8). -/
theorem finite_record_underdetermines (f : Nat -> Nat -> Nat) (r : List (Prod Nat (Prod Nat Nat)))
    (hf : Fits f r) :
    exists g : Nat -> Nat -> Nat, Fits g r /\ Not (g (bound r) (bound r) = f (bound r) (bound r)) :=
  Exists.intro (deviant f (bound r)) (And.intro (fits_deviant f (bound r) r (Nat.le_refl _) hf)
    (by
      show Not ((if bound r < bound r /\ bound r < bound r then f (bound r) (bound r)
        else f (bound r) (bound r) + 1) = f (bound r) (bound r))
      split
      next h => exact absurd h.1 (Nat.lt_irrefl _)
      next => exact Nat.succ_ne_self _))

/-- A0083 (VALID) The sceptical conclusion, with the premise it needs named. `fidelity`: what
    the speaker means fits the record of past use (Kripke grants that past computations were
    accurate, p. 11); `reduction`: meaning is fixed by that record, so whatever fits the
    record equally well is equally meant (the premise that meaning facts reduce to past use;
    with dispositions, see A0084); `uniqueness`: by "plus" one means at most one function. Then
    the speaker means no function: "There can be no fact as to what I mean by 'plus'"
    (p. 21). -/
theorem sceptical_conclusion (means : (Nat -> Nat -> Nat) -> Prop) (r : List (Prod Nat (Prod Nat Nat)))
    (fidelity : forall f, means f -> Fits f r)
    (reduction : forall f g, means f -> Fits g r -> means g)
    (uniqueness : forall f g, means f -> means g -> forall x y, f x y = g x y) :
    forall f, Not (means f) := by
  intro f hf
  cases finite_record_underdetermines f r (fidelity f hf) with
  | intro g hg => exact hg.2 (uniqueness g f (reduction f g hf hg.1) hf _ _)

theorem plus_quus_agree_twin (x y : Nat) (hx : x < 57) (hy : y < 57) : x + y = quus x y := by
  first | assumption | trivial | grind | solve_by_elim [plus_quus_agree] | (apply plus_quus_agree <;> assumption)

theorem finite_record_underdetermines_twin (f : Nat -> Nat -> Nat) (r : List (Prod Nat (Prod Nat Nat)))
    (hf : Fits f r) :
    exists g : Nat -> Nat -> Nat, Fits g r /\ Not (g (bound r) (bound r) = f (bound r) (bound r)) := by
  first | assumption | trivial | grind | solve_by_elim [finite_record_underdetermines] | (apply finite_record_underdetermines <;> assumption)

theorem sceptical_conclusion_twin (means : (Nat -> Nat -> Nat) -> Prop) (r : List (Prod Nat (Prod Nat Nat)))
    (fidelity : forall f, means f -> Fits f r)
    (reduction : forall f g, means f -> Fits g r -> means g)
    (uniqueness : forall f g, means f -> means g -> forall x y, f x y = g x y) :
    forall f, Not (means f) := by
  first | assumption | trivial | grind | solve_by_elim [sceptical_conclusion] | (apply sceptical_conclusion <;> assumption)

-- CONTROL A0083.1 plus_quus_agree: drop premise "hx" (x = 68)
theorem hx_control (x y : Nat) (hy : y < 57) : x + y = quus x y := by
  first | assumption | trivial | grind | solve_by_elim [plus_quus_agree] | (apply plus_quus_agree <;> assumption)

-- CONTROL A0083.2 sceptical_conclusion: drop premise "reduction" (primitive_meaning_model, A0084, is a model)
theorem reduction_control (means : (Nat -> Nat -> Nat) -> Prop) (r : List (Prod Nat (Prod Nat Nat)))
    (fidelity : forall f, means f -> Fits f r)
    (uniqueness : forall f g, means f -> means g -> forall x y, f x y = g x y) :
    forall f, Not (means f) := by
  first | assumption | trivial | grind | solve_by_elim [sceptical_conclusion] | (apply sceptical_conclusion <;> assumption)

-- CONTROL A0083.3 sceptical_conclusion: drop premise "uniqueness" (one may mean every function that fits)
theorem uniqueness_control (means : (Nat -> Nat -> Nat) -> Prop) (r : List (Prod Nat (Prod Nat Nat)))
    (fidelity : forall f, means f -> Fits f r)
    (reduction : forall f g, means f -> Fits g r -> means g) :
    forall f, Not (means f) := by
  first | assumption | trivial | grind | solve_by_elim [sceptical_conclusion] | (apply sceptical_conclusion <;> assumption)

-- CONTROL A0083.4 sceptical_conclusion: drop premise "fidelity" (meaning unconstrained by past use)
theorem fidelity_control (means : (Nat -> Nat -> Nat) -> Prop) (r : List (Prod Nat (Prod Nat Nat)))
    (reduction : forall f g, means f -> Fits g r -> means g)
    (uniqueness : forall f g, means f -> means g -> forall x y, f x y = g x y) :
    forall f, Not (means f) := by
  first | assumption | trivial | grind | solve_by_elim [sceptical_conclusion] | (apply sceptical_conclusion <;> assumption)

end Classics.Wittgenstein
