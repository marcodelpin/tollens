/-
  A0023 (was C14) - Actual Future Principle (Harman 1999)
  Verdict: VALID

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0023.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Additional

variable {Act Being : Type}

-- AF1_actual_future_principle (VALID). One line per hypothesis, what it means:
--   principle [moral premise]: the fetus has status exactly if it will in fact become a person
--   abortionPreventsIt [fact]: abortion prevents that future
--   aborted [fact]: the fetus is aborted
/-- AF1 (VALID) Actual Future Principle (Harman 1999): an early fetus has moral status
    only if it WILL in fact become a person. An abortion prevents that future, so the
    aborted fetus never had status. Price: the status of the being is fixed by the very
    act being judged. (Laws.CS1 is a different schema: it compares offence
    classifications and has no status predicate.) -/
theorem AF1_actual_future_principle
    (HasStatus WillBecomePerson Aborted : Prop)
    (principle : HasStatus <-> WillBecomePerson)
    (abortionPreventsIt : Aborted -> Not WillBecomePerson)
    (aborted : Aborted) :
    Not HasStatus :=
  fun h => abortionPreventsIt aborted ((principle.mp h))

end Phase2Additional

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Additional.AF1_actual_future_principle
