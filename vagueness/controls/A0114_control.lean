/-
  NEGATIVE CONTROL for A0114 (was V5) - degrees of truth: Lukasiewicz on a finite scale

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the positive form of a countermodel. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Vagueness.Degrees

/-- Degrees of truth 0..D (D = wholly true). Degree to which n grains make a heap: one step
    per grain from 1 grain (degree 0) to D + 1 grains (degree D). -/
def deg (D n : Nat) : Nat := min (n - 1) D

/-- Lukasiewicz negation and implication on the scale 0..D. -/
def neg (D a : Nat) : Nat := D - a
def imp (D a b : Nat) : Nat := min D (D - a + b)

/-- A0114 (computed generically) The degree model (Goguen 1969, Machina 1976, SEP 3.3.3), for any
    scale D >= 2: (a) "D + 1 grains are a heap" and "a single grain is not a heap" are wholly
    true (degree D); (b) every tolerance conditional "if n + 1 grains are a heap, so are n" has
    degree at least D - 1 (nearly true), and degree exactly D - 1 at n = 1. -/
theorem V5_degree_model (D : Nat)
    -- [degree premise] the scale has at least three values
    (scale : 2 <= D) :
    (deg D (D + 1) = D /\ neg D (deg D 1) = D) /\
    (forall n, D - 1 <= imp D (deg D (n + 1)) (deg D n)) /\
    imp D (deg D 2) (deg D 1) = D - 1 := by
  unfold deg neg imp
  refine And.intro (And.intro ?_ ?_) (And.intro ?_ ?_)
  . simp only [Nat.add_sub_cancel, Nat.min_self]
  . simp
  . intro n
    simp only [Nat.min_def]
    split <;> split <;> split <;> omega
  . simp only [Nat.min_def]
    split <;> split <;> split <;> omega

/-- A0114 (VALID) Validity as preservation of the value D (Hyde 2008, "type 2" in SEP): modus
    ponens preserves degree D, so the conditional sorites is VALID; it is UNSOUND because a
    premise (a tolerance conditional, degree D - 1) is not wholly true. -/
theorem V5_mp_preserves_full (D a b : Nat) (hb : b <= D)
    (ha : a = D) (hab : imp D a b = D) : b = D := by
  unfold imp at hab
  simp only [Nat.min_def] at hab
  split at hab <;> omega

/-- A0114 (VALID) Lukasiewicz modus ponens loses at most what the conditional lacks: the degree
    of the conclusion is at least deg(A) + deg(A -> B) - D. Over k steps the loss adds up,
    which is how D - 1 at every step reaches 0 after D steps (a property of the Lukasiewicz
    connectives, proved here on the scale 0..D). -/
theorem V5_mp_loss_bound (D a b : Nat) (ha : a <= D) :
    a + imp D a b <= b + D := by
  unfold imp
  simp only [Nat.min_def]
  split <;> omega

/-- A0114 (INVALID, countermodel) Validity as preservation of the LOWEST premise degree (Machina
    1976): every premise of the conditional sorites has degree at least D - 1 >= 1, the
    conclusion "a single grain is a heap" has degree 0. Shown for D = 100 and 101 grains. -/
theorem V5_machina_countermodel :
    deg 100 101 = 100 /\
      (forall n, n < 101 -> 99 <= imp 100 (deg 100 (n + 1)) (deg 100 n)) /\
      deg 100 1 = 0 := by
  refine And.intro (by decide) (And.intro ?_ (by decide))
  intro n _
  unfold imp deg
  simp only [Nat.min_def]
  split <;> split <;> split <;> omega

/-- A0114 (VALID, computed) The objection (SEP 3.3.3; Keefe 2000): excluded middle "n grains are a
    heap or not" is not wholly true at a borderline n (degree of a disjunction = the max). Here
    at 51 grains on the scale 100 it has degree 50. The supervaluationist keeps it super-true. -/
theorem V5_excluded_middle_not_full :
    max (deg 100 51) (neg 100 (deg 100 51)) = 50 := by decide

/-- A0114 (computed) The degree model fixes the base at D + 1 grains, not at a fixed count: with
    the base of 10000 grains used for the classical sorites, the scale D = 10000 gives that base
    degree 9999, one below wholly true; 10001 grains reach degree 10000. -/
theorem V5_fixed_base_counterexample :
    deg 10000 10000 = 9999 /\ deg 10000 10001 = 10000 := by decide

theorem V5_mp_preserves_full_twin (D a b : Nat) (hb : b <= D)
    (ha : a = D) (hab : imp D a b = D) : b = D := by
  unfold imp at hab
  simp only [Nat.min_def] at hab
  split at hab <;> omega

theorem V5_degree_model_twin (D : Nat)
    -- [degree premise] the scale has at least three values
    (scale : 2 <= D) :
    (deg D (D + 1) = D /\ neg D (deg D 1) = D) /\
    (forall n, D - 1 <= imp D (deg D (n + 1)) (deg D n)) /\
    imp D (deg D 2) (deg D 1) = D - 1 := by
  unfold deg neg imp
  refine And.intro (And.intro ?_ ?_) (And.intro ?_ ?_)
  . simp only [Nat.add_sub_cancel, Nat.min_self]
  . simp
  . intro n
    simp only [Nat.min_def]
    split <;> split <;> split <;> omega
  . simp only [Nat.min_def]
    split <;> split <;> split <;> omega

-- CONTROL A0114.1 V5_mp_preserves_full: drop "b is on the scale" (b <= D)
theorem V5_mp_preserves_full_control (D a b : Nat)
    (ha : a = D) (hab : imp D a b = D) : b = D := by
  unfold imp at hab
  simp only [Nat.min_def] at hab
  split at hab <;> omega

-- CONTROL A0114.2 V5_machina_countermodel: claim the conclusion keeps degree 99
theorem V5_machina_control : 99 <= deg 100 1 := by decide

-- CONTROL A0114.3 V5_degree_model: claim the tolerance conditional at one grain is wholly true
theorem V5_degree_model_control (D : Nat) (scale : 2 <= D) :
    imp D (deg D 2) (deg D 1) = D := by
  unfold deg imp
  simp only [Nat.min_def]
  split <;> split <;> split <;> omega

-- CONTROL A0114.4 V5_fixed_base_counterexample: claim that 10000 grains are wholly a heap on every
-- scale D >= 2
theorem V5_fixed_base_control (D : Nat) (scale : 2 <= D) : deg D 10000 = D := by
  unfold deg
  simp only [Nat.min_def]
  split <;> omega

end Vagueness.Degrees
