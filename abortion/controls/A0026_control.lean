/-
  NEGATIVE CONTROL for A0026 (was C17) - "Conscience decides" as a general principle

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

theorem CN1_conscience_principle_proves_too_much_twin
    (ConscienceApproves Permissible : Act -> Prop)
    (wrongAct : Act)
    (principle : forall a, ConscienceApproves a -> Permissible a)
    (approved : ConscienceApproves wrongAct)
    (wrong : Not (Permissible wrongAct)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C17.1 CN1_conscience_principle_proves_too_much: drop premise "wrong"
theorem CN1_conscience_principle_proves_too_much_control
    (ConscienceApproves Permissible : Act -> Prop)
    (wrongAct : Act)
    (principle : forall a, ConscienceApproves a -> Permissible a)
    (approved : ConscienceApproves wrongAct) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Additional
