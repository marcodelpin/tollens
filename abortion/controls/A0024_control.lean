/-
  NEGATIVE CONTROL for A0024 (was C15) - Contractarianism (rights only for parties to agreement)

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

theorem CT1_contractarianism_proves_too_much_twin
    (RightToLife CanBePartyToAgreement : Being -> Prop)
    (infant : Being)
    (rule : forall x, RightToLife x -> CanBePartyToAgreement x)
    (cannot : Not (CanBePartyToAgreement infant))
    (infantHasRight : RightToLife infant) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C15.1 CT1_contractarianism_proves_too_much: drop premise "infantHasRight"
theorem CT1_contractarianism_proves_too_much_control
    (RightToLife CanBePartyToAgreement : Being -> Prop)
    (infant : Being)
    (rule : forall x, RightToLife x -> CanBePartyToAgreement x)
    (cannot : Not (CanBePartyToAgreement infant)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Additional
