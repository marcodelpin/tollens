/-
  A0088 (was X2) - E13 against C13: Tinbergen, two targets and the instruments
  Verdict: VALID (one instrument cannot reach every target; collinear instruments), CONSISTENT (C13's two instruments)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Economics/Euro.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean economics/snippets/A0088.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Economics.Euro.Tinbergen

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Economics.Euro.Tinbergen.one_instrument_not_all
#print axioms Economics.Euro.Tinbergen.c13_every_target
#print axioms Economics.Euro.Tinbergen.collinear_not_both
