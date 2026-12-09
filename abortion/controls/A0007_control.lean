/-
  NEGATIVE CONTROL for A0007 (was C2) - Lacks a property NOW (consciousness, heartbeat, viability)

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Criteria

variable {Being : Type}

theorem M1_marginal_case_twin
    (P RightToLife : Being -> Prop)
    (bornHuman : Being)
    (criterion : forall x, Not (P x) -> Not (RightToLife x))
    (lacksP : Not (P bornHuman))
    (hasRight : RightToLife bornHuman) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C2.1 M1_marginal_case: drop premise "hasRight"
theorem M1_marginal_case_control
    (P RightToLife : Being -> Prop)
    (bornHuman : Being)
    (criterion : forall x, Not (P x) -> Not (RightToLife x))
    (lacksP : Not (P bornHuman)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Criteria
