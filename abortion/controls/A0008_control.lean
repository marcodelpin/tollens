/-
  NEGATIVE CONTROL for A0008 (was C3) - Developed rationality or self-awareness (Warren, Tooley)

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

theorem M3_developed_capacity_and_the_newborn_twin
    (HasHadP RightToLife : Being -> Prop)
    (newborn : Being)
    (rule : forall x, RightToLife x <-> HasHadP x)
    (neverHad : Not (HasHadP newborn))
    (hasRight : RightToLife newborn) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Criteria

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

theorem B1b_newborn_inconsistent_twin
    (Person Rational : Being -> Prop)
    (newborn : Being)
    (Q1 : forall x, Person x -> Rational x)
    (lacks : Not (Rational newborn))
    (newbornIsPerson : Person newborn) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Arguments

end Abortion

namespace Phase2AdHoc

variable {Being : Type}

theorem L1_acquired_property_and_the_child_diagnosed_late_twin
    (WillAcquireP RightToLife : Being -> Prop)
    (childAtThree : Being)
    (criterion : forall y, RightToLife y -> WillAcquireP y)
    (neverWill : Not (WillAcquireP childAtThree))
    (hasRight : RightToLife childAtThree) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2AdHoc

namespace Phase2Criteria

variable {Being : Type}

-- CONTROL C3.1 M3_developed_capacity_and_the_newborn: drop premise "hasRight"
theorem M3_developed_capacity_and_the_newborn_control
    (HasHadP RightToLife : Being -> Prop)
    (newborn : Being)
    (rule : forall x, RightToLife x <-> HasHadP x)
    (neverHad : Not (HasHadP newborn)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Criteria

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

-- CONTROL C3.2 B1b_newborn_inconsistent: drop premise "newbornIsPerson"
theorem B1b_newborn_inconsistent_control
    (Person Rational : Being -> Prop)
    (newborn : Being)
    (Q1 : forall x, Person x -> Rational x)
    (lacks : Not (Rational newborn)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Arguments

end Abortion

namespace Phase2AdHoc

variable {Being : Type}

-- CONTROL C3.3 L1_acquired_property_and_the_child_diagnosed_late: drop premise "hasRight"
theorem L1_acquired_property_and_the_child_diagnosed_late_control
    (WillAcquireP RightToLife : Being -> Prop)
    (childAtThree : Being)
    (criterion : forall y, RightToLife y -> WillAcquireP y)
    (neverWill : Not (WillAcquireP childAtThree)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2AdHoc
