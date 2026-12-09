/-
  NEGATIVE CONTROL for A0015 (was C10) - A right "for any reason" plus a ban on sex-selective abortion

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Remaining

variable {Act : Type}

theorem SS1_sex_selection_twin
    (Permissible : Act -> Prop)
    (sexSelectiveAbortion : Act)
    (anyReason : forall b, Permissible b)
    (sexSelectionWrong : Not (Permissible sexSelectiveAbortion)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C10.1 SS1_sex_selection: drop premise "sexSelectionWrong"
theorem SS1_sex_selection_control
    (Permissible : Act -> Prop)
    (sexSelectiveAbortion : Act)
    (anyReason : forall b, Permissible b) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Remaining
