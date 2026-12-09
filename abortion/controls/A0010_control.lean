/-
  NEGATIVE CONTROL for A0010 (was C5) - Birth as the line

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Gradualism

theorem G2_birth_cutoff_vs_intrinsic_status_twin
    (status : Nat -> Bool -> Nat)
    (full : Nat)
    (moreDevelopedNotLess : forall d1 d2 b1 b2, d1 <= d2 -> status d1 b1 <= status d2 b2)
    (pretermBornIsFull : full <= status 210 true)
    (fetusIsBelowFull : status 224 false < full) :
    False := by
  have h := moreDevelopedNotLess 210 224 true false (by omega); omega

end Phase2Gradualism

namespace Phase2UniversalRights

variable {Being : Type}

theorem U4_inherent_vs_born_reading_twin
    (RightToLife Born : Being -> Prop)
    (AtLeastAsDeveloped : Being -> Being -> Prop)
    (preterm30w fetus32w : Being)
    (inherent : forall x y, AtLeastAsDeveloped y x -> RightToLife x -> RightToLife y)
    (bornReading : forall x, RightToLife x <-> Born x)
    (pretermBorn : Born preterm30w)
    (fetusUnborn : Not (Born fetus32w))
    (moreDeveloped : AtLeastAsDeveloped fetus32w preterm30w) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2UniversalRights

namespace Phase2Gradualism

-- CONTROL C5.1 G2_birth_cutoff_vs_intrinsic_status: drop premise "fetusIsBelowFull"
theorem G2_birth_cutoff_vs_intrinsic_status_control
    (status : Nat -> Bool -> Nat)
    (full : Nat)
    (moreDevelopedNotLess : forall d1 d2 b1 b2, d1 <= d2 -> status d1 b1 <= status d2 b2)
    (pretermBornIsFull : full <= status 210 true) :
    False := by
  have h := moreDevelopedNotLess 210 224 true false (by omega); omega

end Phase2Gradualism

namespace Phase2UniversalRights

variable {Being : Type}

-- CONTROL C5.2 U4_inherent_vs_born_reading: drop premise "moreDeveloped"
theorem U4_inherent_vs_born_reading_control
    (RightToLife Born : Being -> Prop)
    (AtLeastAsDeveloped : Being -> Being -> Prop)
    (preterm30w fetus32w : Being)
    (inherent : forall x y, AtLeastAsDeveloped y x -> RightToLife x -> RightToLife y)
    (bornReading : forall x, RightToLife x <-> Born x)
    (pretermBorn : Born preterm30w)
    (fetusUnborn : Not (Born fetus32w)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2UniversalRights
