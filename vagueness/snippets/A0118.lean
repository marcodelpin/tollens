/-
  A0118 (was V9) - the same tolerance structure in the gradualism rows of the abortion domain
  Verdict: INCONSISTENT (continuum argument over days); VALID (gradualism as degrees)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Vagueness/Sorites.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean vagueness/snippets/A0118.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Vagueness.Gradualism

/-- A0118 (INCONSISTENT) The continuum argument against a line in development, a sorites over
    days: the newborn (day 270) has the right to life; one day earlier never makes the
    difference; the embryo at day 1 has no right to life. Same form as A0110. A position that
    keeps the newborn and the embryo verdicts must reject the day-by-day tolerance: this is
    where abortion/POSITIONS.md of tollens-debates C5 (birth), C6 (viability) and M4 (a threshold fixes the
    boundary) place a line, the epistemicist or precisification move of A0112 and A0113. -/
theorem V9_continuum_sorites (RightToLife : Nat -> Prop)
    -- [moral premise] the newborn, at day 270 of development, has the right to life
    (newborn : RightToLife 270)
    -- [tolerance] one day of development less never removes the right
    (tolerance : forall d, RightToLife (d + 1) -> RightToLife d)
    -- [moral premise] the embryo at day 1 has no right to life
    (embryo : Not (RightToLife 1)) :
    False := by
  have chain : forall k, RightToLife (1 + k) -> RightToLife 1 := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih => intro h; exact ih (tolerance (1 + k) (by rw [Nat.add_assoc]; exact h))
  exact embryo (chain 269 newborn)

/-- Lukasiewicz implication on the scale 0..D (as in A0114). -/
def imp (D a b : Nat) : Nat := min D (D - a + b)

/-- A0118 (VALID, computed generically) The gradualist reading is the DEGREE response of A0114:
    with status min(d, N) (the model named in the price column of C7: growth that stops at
    day N, before birth), every day-by-day tolerance conditional "status at d + 1, so status
    at d" has degree at least N - 1 on the scale 0..N: nearly true, never wholly true before
    day N, wholly true from day N on. G1 and G2 (Debates/Abortion/Phase2Gradualism.lean of tollens-debates) are
    the costs of the two other places to stop the growth. -/
theorem V9_gradualism_as_degrees (N : Nat)
    -- [degree premise] the status scale has at least three values
    (scale : 2 <= N) :
    (forall d, N - 1 <= imp N (min (d + 1) N) (min d N)) /\
      (forall d, N <= d -> imp N (min (d + 1) N) (min d N) = N) /\
      imp N (min 1 N) (min 0 N) = N - 1 := by
  unfold imp
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro d
    simp only [Nat.min_def]
    split <;> split <;> split <;> omega
  . intro d hd
    simp only [Nat.min_def]
    split <;> split <;> split <;> omega
  . simp only [Nat.min_def]
    split <;> split <;> split <;> omega

end Vagueness.Gradualism

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Vagueness.Gradualism.V9_continuum_sorites
#print axioms Vagueness.Gradualism.imp
#print axioms Vagueness.Gradualism.V9_gradualism_as_degrees
