/-
  A0012 (was C7) - Gradualism
  Verdict: CONDITIONAL: if status grows strictly at every pair of ages, INCONSISTENT with equal
  status of newborn and adult (G1); a cutoff at birth is INCONSISTENT with intrinsic status (G2)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0012.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Gradualism

-- G1_growth_vs_equal_protection (INCONSISTENT). One line per hypothesis, what it means:
--   grows [moral premise]: status strictly grows with development
--   younger [fact]: the newborn is less developed than the adult
--   equalProtection [moral premise]: newborn and adult have equal status (equal protection of the born)
/-- G1 (INCONSISTENT) If status keeps growing with development, a newborn has less
    status than an adult, while equal protection of born human beings says the
    two are equal. A gradualist must give up one of the two. -/
theorem G1_growth_vs_equal_protection
    (statusAt : Nat -> Nat) (newbornDay adultDay : Nat)
    (grows : forall s t, s < t -> statusAt s < statusAt t)
    (younger : newbornDay < adultDay)
    (equalProtection : statusAt newbornDay = statusAt adultDay) :
    False := by
  have h := grows newbornDay adultDay younger
  omega

-- G2_birth_cutoff_vs_intrinsic_status (INCONSISTENT). One line per hypothesis, what it means:
--   moreDevelopedNotLess [moral premise]: a being at least as developed has at least as much status (status depends on development only)
--   pretermBornIsFull [moral premise]: a baby born at day 210 has full status
--   fetusIsBelowFull [moral premise]: a fetus still in the womb at day 224 has less than full status
/-- G2 (INCONSISTENT) The usual escape: growth stops at birth, from where status is
    full. Birth is a sharp event, so this is not arbitrary in the sense of M4. But
    if status depends only on development (an intrinsic property, where more
    developed means at least as much status), a preterm baby born at day 210 and a
    fetus still in the womb at day 224 contradict it: the more developed one would
    have less status. Same structure as Abortion.C3 (viability): birth is a change
    of PLACE, not of the being. -/
theorem G2_birth_cutoff_vs_intrinsic_status
    (status : Nat -> Bool -> Nat) (full : Nat)
    (moreDevelopedNotLess : forall d1 d2 b1 b2, d1 <= d2 -> status d1 b1 <= status d2 b2)
    (pretermBornIsFull : full <= status 210 true)
    (fetusIsBelowFull : status 224 false < full) :
    False := by
  have h := moreDevelopedNotLess 210 224 true false (by omega)
  omega

-- G3_less_status_less_justification_needed (VALID). One line per hypothesis, what it means:
--   needed [moral premise]: the justification needed equals the status
--   grows [moral premise]: status strictly grows with development
--   before [fact]: the early embryo is less developed than the newborn
/-- G3 (VALID) What a coherent gradualist is left with: if status grows with
    development and is never full before some day, then killing an early embryo
    requires LESS justification than killing a newborn. The position is consistent;
    the cost is G1 (unequal status among the born) or G2 (status from place, not
    development). -/
theorem G3_less_status_less_justification_needed
    (statusAt : Nat -> Nat) (justificationNeeded : Nat -> Nat) (early newborn : Nat)
    (needed : forall d, justificationNeeded d = statusAt d)
    (grows : forall s t, s < t -> statusAt s < statusAt t)
    (before : early < newborn) :
    justificationNeeded early < justificationNeeded newborn := by
  rw [needed, needed]
  exact grows early newborn before

end Phase2Gradualism

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Gradualism.G1_growth_vs_equal_protection
#print axioms Phase2Gradualism.G2_birth_cutoff_vs_intrinsic_status
#print axioms Phase2Gradualism.G3_less_status_less_justification_needed
