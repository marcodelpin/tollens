/-
  NEGATIVE CONTROL for A0020 (was L7) - Double effect (death never intended as a means)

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

theorem DE1_double_effect_vs_DR8_on_craniotomy_twin
    (IntendedAsMeans NecessaryToSaveALife Permissible : Act -> Prop)
    (craniotomy : Act)
    (doubleEffect : forall a, IntendedAsMeans a -> Not (Permissible a))
    (dr8Exception : forall a, NecessaryToSaveALife a -> Permissible a)
    (means : IntendedAsMeans craniotomy)
    (necessary : NecessaryToSaveALife craniotomy) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL L7.1 DE1_double_effect_vs_DR8_on_craniotomy: drop premise "dr8Exception"
theorem DE1_double_effect_vs_DR8_on_craniotomy_control
    (IntendedAsMeans NecessaryToSaveALife Permissible : Act -> Prop)
    (craniotomy : Act)
    (doubleEffect : forall a, IntendedAsMeans a -> Not (Permissible a))
    (means : IntendedAsMeans craniotomy)
    (necessary : NecessaryToSaveALife craniotomy) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Additional
