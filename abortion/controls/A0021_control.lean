/-
  NEGATIVE CONTROL for A0021 (was L8) - "Never kill a human being" (consistent life ethic) plus death penalty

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

theorem CL2_never_kill_a_human_being_vs_death_penalty_twin
    (KillsAHumanBeing Permissible : Act -> Prop)
    (execution : Act)
    (principle : forall a, KillsAHumanBeing a -> Not (Permissible a))
    (kills : KillsAHumanBeing execution)
    (supported : Permissible execution) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL L8.1 CL2_never_kill_a_human_being_vs_death_penalty: drop premise "supported"
theorem CL2_never_kill_a_human_being_vs_death_penalty_control
    (KillsAHumanBeing Permissible : Act -> Prop)
    (execution : Act)
    (principle : forall a, KillsAHumanBeing a -> Not (Permissible a))
    (kills : KillsAHumanBeing execution) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Additional
