/-
  NEGATIVE CONTROL for A0023 (was C14) - Actual Future Principle (Harman 1999)

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Additional

variable {Act Being : Type}

theorem AF1_actual_future_principle_twin
    (HasStatus WillBecomePerson Aborted : Prop)
    (principle : HasStatus <-> WillBecomePerson)
    (abortionPreventsIt : Aborted -> Not WillBecomePerson)
    (aborted : Aborted) :
    Not HasStatus := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C14.1 AF1_actual_future_principle: drop premise "principle"
theorem AF1_actual_future_principle_control
    (HasStatus WillBecomePerson Aborted : Prop)
    (abortionPreventsIt : Aborted -> Not WillBecomePerson)
    (aborted : Aborted) :
    Not HasStatus := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Additional
