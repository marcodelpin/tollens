/-
  NEGATIVE CONTROL for A0012 (was C7) - Gradualism

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Gradualism

theorem G1_growth_vs_equal_protection_twin
    (statusAt : Nat -> Nat)
    (newbornDay adultDay : Nat)
    (grows : forall s t, s < t -> statusAt s < statusAt t)
    (younger : newbornDay < adultDay)
    (equalProtection : statusAt newbornDay = statusAt adultDay) :
    False := by
  have h := grows newbornDay adultDay younger; omega

theorem G2_birth_cutoff_vs_intrinsic_status_twin
    (status : Nat -> Bool -> Nat)
    (full : Nat)
    (moreDevelopedNotLess : forall d1 d2 b1 b2, d1 <= d2 -> status d1 b1 <= status d2 b2)
    (pretermBornIsFull : full <= status 210 true)
    (fetusIsBelowFull : status 224 false < full) :
    False := by
  have h := moreDevelopedNotLess 210 224 true false (by omega); omega

theorem G3_less_status_less_justification_needed_twin
    (statusAt : Nat -> Nat)
    (justificationNeeded : Nat -> Nat)
    (early newborn : Nat)
    (needed : forall d, justificationNeeded d = statusAt d)
    (grows : forall s t, s < t -> statusAt s < statusAt t)
    (before : early < newborn) :
    justificationNeeded early < justificationNeeded newborn := by
  have h := grows early newborn (by assumption); have a := needed early; have b := needed newborn; omega

-- CONTROL C7.1 G1_growth_vs_equal_protection: drop premise "equalProtection"
theorem G1_growth_vs_equal_protection_control
    (statusAt : Nat -> Nat)
    (newbornDay adultDay : Nat)
    (grows : forall s t, s < t -> statusAt s < statusAt t)
    (younger : newbornDay < adultDay) :
    False := by
  have h := grows newbornDay adultDay younger; omega

-- CONTROL C7.2 G2_birth_cutoff_vs_intrinsic_status: drop premise "fetusIsBelowFull"
theorem G2_birth_cutoff_vs_intrinsic_status_control
    (status : Nat -> Bool -> Nat)
    (full : Nat)
    (moreDevelopedNotLess : forall d1 d2 b1 b2, d1 <= d2 -> status d1 b1 <= status d2 b2)
    (pretermBornIsFull : full <= status 210 true) :
    False := by
  have h := moreDevelopedNotLess 210 224 true false (by omega); omega

-- CONTROL C7.3 G3_less_status_less_justification_needed: drop premise "before"
theorem G3_less_status_less_justification_needed_control
    (statusAt : Nat -> Nat)
    (justificationNeeded : Nat -> Nat)
    (early newborn : Nat)
    (needed : forall d, justificationNeeded d = statusAt d)
    (grows : forall s t, s < t -> statusAt s < statusAt t) :
    justificationNeeded early < justificationNeeded newborn := by
  have h := grows early newborn (by assumption); have a := needed early; have b := needed newborn; omega

end Phase2Gradualism
