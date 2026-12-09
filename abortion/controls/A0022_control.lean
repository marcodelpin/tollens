/-
  NEGATIVE CONTROL for A0022 (was L9) - "It's my choice" as an argument; "fetus as patient"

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

theorem WP1_status_depends_on_being_wanted_twin
    (IsPatient : Being -> Prop)
    (wantedFetus unwantedFetus : Being)
    (sameAgeSameStatus : IsPatient wantedFetus <-> IsPatient unwantedFetus)
    (wanted : IsPatient wantedFetus)
    (unwanted : Not (IsPatient unwantedFetus)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL L9.1 CQ1_choice_does_not_make_permissible: the positive form of the invalid inference
theorem CQ1_control (Act : Type) (Chosen Permissible : Act -> Prop) (a : Act)
    (h : Chosen a) : Permissible a := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL L9.2 WP1_status_depends_on_being_wanted: drop premise "sameAgeSameStatus"
theorem WP1_status_depends_on_being_wanted_control
    (IsPatient : Being -> Prop)
    (wantedFetus unwantedFetus : Being)
    (wanted : IsPatient wantedFetus)
    (unwanted : Not (IsPatient unwantedFetus)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Additional
