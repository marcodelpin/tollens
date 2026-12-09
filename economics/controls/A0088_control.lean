/-
  NEGATIVE CONTROL for A0088 (was X2) - E13 against C13: Tinbergen, two targets and the instruments

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed, or the
  positive form of a countermodel, or an added premise a model violates.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Economics.Euro.Tinbergen

/-- The algebra the impossibility theorem needs, declared as explicit hypotheses instead of
    taken from a library: a zero, a one, a product, and four laws. The integers satisfy them
    (`intScalars`), and so do the rationals and the reals: the theorem does not depend on
    instruments being whole numbers. -/
structure Scalars (S : Type) where
  zero : S
  one : S
  mul : S -> S -> S
  /-- Zero and one differ. -/
  zero_ne_one : Not (zero = one)
  /-- Anything times zero is zero. -/
  mul_zero : forall x, mul x zero = zero
  /-- Zero times anything is zero. -/
  zero_mul : forall x, mul zero x = zero
  /-- No zero divisors: a product is zero only if a factor is. -/
  no_zero_divisors : forall x y, mul x y = zero -> x = zero \/ y = zero

/-- The integers satisfy the laws (so the hypotheses are not vacuous). -/
def intScalars : Scalars Int where
  zero := 0
  one := 1
  mul := fun x y => x * y
  zero_ne_one := by decide
  mul_zero := Int.mul_zero
  zero_mul := Int.zero_mul
  no_zero_divisors := fun _ _ h => Int.mul_eq_zero.mp h

/-- One instrument u moves the two targets by a1 * u and a2 * u (a linear system). The
    target pair (t1, t2) is reachable when some setting of u gives both. -/
def ReachableOne {S : Type} (A : Scalars S) (a1 a2 t1 t2 : S) : Prop :=
  exists u, A.mul a1 u = t1 /\ A.mul a2 u = t2

/-- A0088 (VALID) E13 P1, Tinbergen with two targets and one instrument: whatever the effects
    a1, a2 of the instrument, some target pair is not reachable. Premise `A`: the algebraic
    laws above. -/
theorem one_instrument_not_all {S : Type} (A : Scalars S) (a1 a2 : S) :
    exists t1 t2, Not (ReachableOne A a1 a2 t1 t2) := by
  cases Classical.em (a1 = A.zero) with
  | inl h =>
    refine Exists.intro A.one (Exists.intro A.zero ?_)
    intro hr
    cases hr with
    | intro u hu =>
      apply A.zero_ne_one
      rw [<- hu.1, h, A.zero_mul]
  | inr h =>
    refine Exists.intro A.zero (Exists.intro A.one ?_)
    intro hr
    cases hr with
    | intro u hu =>
      cases A.no_zero_divisors a1 u hu.1 with
      | inl h1 => exact h h1
      | inr h2 =>
        apply A.zero_ne_one
        rw [<- hu.2, h2, A.mul_zero]

/-- Two instruments on the integers, as a model of C13: fiscal policy u1 raises output by u1
    and lowers the external balance by u1; a supply-side instrument u2 (productivity, wage
    coordination: C13 P1-P3) raises the balance by u2 and leaves output unchanged. -/
def reachC13 (t1 t2 : Int) : Prop := exists u1 u2, u1 = t1 /\ -u1 + u2 = t2

/-- A0088 (CONSISTENT) C13: with two independent instruments every target pair is reachable. -/
theorem c13_every_target (t1 t2 : Int) : reachC13 t1 t2 :=
  Exists.intro t1 (Exists.intro (t2 + t1) (And.intro rfl (by omega)))

/-- E13's implicit premise, as a model: the second instrument works like the first, through
    demand compression (internal devaluation lowers output and raises the balance by the same
    amount as a fiscal tightening). The two columns are collinear. -/
def reachCollinear (t1 t2 : Int) : Prop := exists u1 u2, u1 - u2 = t1 /\ -u1 + u2 = t2

/-- A0088 (VALID) With this collinear pair, raising output and improving the balance together
    (targets 1 and 1) is not reachable: each instrument moves the two targets by equal and
    opposite amounts, so the reachable targets always sum to zero. Collinearity alone does not
    exclude (1, 1): columns (1, 1) and (2, 2) reach it. -/
theorem collinear_not_both : Not (reachCollinear 1 1) := by
  intro h
  cases h with
  | intro u1 h1 =>
    cases h1 with
    | intro u2 h2 => omega

theorem collinear_not_both_twin : Not (reachCollinear 1 1) := by
  intro h
  cases h with
  | intro u1 h1 =>
    cases h1 with
    | intro u2 h2 => omega

/-- The laws of `Scalars` without "no zero divisors". -/
structure ScalarsWeak (S : Type) where
  zero : S
  one : S
  mul : S -> S -> S
  zero_ne_one : Not (zero = one)
  mul_zero : forall x, mul x zero = zero
  zero_mul : forall x, mul zero x = zero

def ReachableOneWeak {S : Type} (A : ScalarsWeak S) (a1 a2 t1 t2 : S) : Prop :=
  exists u, A.mul a1 u = t1 /\ A.mul a2 u = t2

/-- Twin of A0088.1: the weak laws plus "no zero divisors" as an explicit premise `nzd`, and the
    generic proof the control below uses (the law is found by `assumption`, never by name). -/
theorem one_instrument_not_all_twin {S : Type} (A : ScalarsWeak S) (a1 a2 : S)
    (nzd : forall x y, A.mul x y = A.zero -> x = A.zero \/ y = A.zero) :
    exists t1 t2, Not (ReachableOneWeak A a1 a2 t1 t2) := by
  cases Classical.em (a1 = A.zero) with
  | inl h =>
    refine Exists.intro A.one (Exists.intro A.zero ?_)
    intro hr
    cases hr with
    | intro u hu =>
      apply A.zero_ne_one
      rw [<- hu.1, h, A.zero_mul]
  | inr h =>
    refine Exists.intro A.zero (Exists.intro A.one ?_)
    intro hr
    cases hr with
    | intro u hu =>
      have law : forall x y, A.mul x y = A.zero -> x = A.zero \/ y = A.zero := by assumption
      cases law a1 u hu.1 with
      | inl h1 => exact h h1
      | inr h2 =>
        apply A.zero_ne_one
        rw [<- hu.2, h2, A.mul_zero]

-- Countermodel for A0088.1: without "no zero divisors" ONE instrument reaches EVERY target pair.
-- Scalars are Boolean sequences; multiplying by `one` reads the even positions of u,
-- multiplying by any other nonzero scalar reads the odd positions.
open Classical in
noncomputable def seqMul (x y : Nat -> Bool) (n : Nat) : Bool :=
  if x = (fun _ => false) then false
  else if x = (fun _ => true) then y (2 * n) else y (2 * n + 1)

noncomputable def seqWeak : ScalarsWeak (Nat -> Bool) where
  zero := fun _ => false
  one := fun _ => true
  mul := seqMul
  zero_ne_one := fun h => Bool.noConfusion (congrFun h 0)
  mul_zero := by
    intro x; funext n; unfold seqMul
    split
    . rfl
    . split <;> rfl
  zero_mul := by intro x; funext n; unfold seqMul; rw [ite_eq_left rfl]

theorem seqWeak_mul : seqWeak.mul = seqMul := rfl

theorem seqWeak_reaches_all (t1 t2 : Nat -> Bool) :
    ReachableOneWeak seqWeak (fun _ => true) (fun n => n == 0) t1 t2 := by
  refine Exists.intro (fun m => if m % 2 = 0 then t1 (m / 2) else t2 (m / 2)) (And.intro ?_ ?_)
  . funext n
    have a : Not ((fun (_ : Nat) => true) = (fun _ => false)) := fun h =>
      Bool.noConfusion (congrFun h 0)
    have e : 2 * n % 2 = 0 := by omega
    have d : 2 * n / 2 = n := by omega
    rw [seqWeak_mul]
    unfold seqMul
    rw [ite_eq_right a, ite_eq_left rfl]
    dsimp only
    rw [ite_eq_left e, d]
  . funext n
    have a : Not ((fun (n : Nat) => n == 0) = (fun _ => false)) := by
      intro h; have := congrFun h 0; simp at this
    have b : Not ((fun (n : Nat) => n == 0) = (fun _ => true)) := by
      intro h; have := congrFun h 1; simp at this
    have e : Not ((2 * n + 1) % 2 = 0) := by omega
    have d : (2 * n + 1) / 2 = n := by omega
    rw [seqWeak_mul]
    unfold seqMul
    rw [ite_eq_right a, ite_eq_right b]
    dsimp only
    rw [ite_eq_right e, d]

/-- The weakened A0088.1 is refuted, not merely unproved: its negation holds in `seqWeak`. -/
theorem one_instrument_not_all_weak_false :
    Not (forall (S : Type) (A : ScalarsWeak S) (a1 a2 : S),
      exists t1 t2, Not (ReachableOneWeak A a1 a2 t1 t2)) := by
  intro h
  cases h (Nat -> Bool) seqWeak (fun _ => true) (fun n => n == 0) with
  | intro t1 ht =>
    cases ht with
    | intro t2 hn => exact hn (seqWeak_reaches_all t1 t2)

-- CONTROL A0088.1 one_instrument_not_all: drop the law "no zero divisors" (countermodel: seqWeak)
theorem one_instrument_not_all_control {S : Type} (A : ScalarsWeak S) (a1 a2 : S) :
    exists t1 t2, Not (ReachableOneWeak A a1 a2 t1 t2) := by
  cases Classical.em (a1 = A.zero) with
  | inl h =>
    refine Exists.intro A.one (Exists.intro A.zero ?_)
    intro hr
    cases hr with
    | intro u hu =>
      apply A.zero_ne_one
      rw [<- hu.1, h, A.zero_mul]
  | inr h =>
    refine Exists.intro A.zero (Exists.intro A.one ?_)
    intro hr
    cases hr with
    | intro u hu =>
      have law : forall x y, A.mul x y = A.zero -> x = A.zero \/ y = A.zero := by assumption
      cases law a1 u hu.1 with
      | inl h1 => exact h h1
      | inr h2 =>
        apply A.zero_ne_one
        rw [<- hu.2, h2, A.mul_zero]

-- CONTROL A0088.2 collinear_not_both: replace the collinear instruments by C13's independent ones
theorem collinear_not_both_control : Not (reachC13 1 1) := by
  intro h
  cases h with
  | intro u1 h1 =>
    cases h1 with
    | intro u2 h2 => omega

end Economics.Euro.Tinbergen
