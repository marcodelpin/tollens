/-
  NEGATIVE CONTROL for A0009 (was C4) - Has HAD consciousness (McMahan, Boonin)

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

/-- The usual reply (developed-capacity view, e.g. McMahan, Boonin): what counts is
    having HAD P (a sleeper has been conscious and will be again); the embryo never
    has. M2: this position is CONSISTENT with the sleeper case - a model where all
    of it holds. So objection (1) does not refute the refined version. -/
structure DevelopedCapacityPosition (Being : Type) where
  embryo : Being
  sleeper : Being
  ConsciousNow : Being -> Prop
  HasBeenConscious : Being -> Prop
  RightToLife : Being -> Prop
  rule : forall x, RightToLife x <-> HasBeenConscious x
  sleeperNotConsciousNow : Not (ConsciousNow sleeper)
  sleeperProtected : RightToLife sleeper
  embryoNotProtected : Not (RightToLife embryo)

inductive Who
  | embryo
  | sleeper
  | awakeAdult

def M2_developed_capacity_model : DevelopedCapacityPosition Who where
  embryo := Who.embryo
  sleeper := Who.sleeper
  ConsciousNow := fun w => match w with
    | Who.awakeAdult => True
    | _ => False
  HasBeenConscious := fun w => match w with
    | Who.embryo => False
    | _ => True
  RightToLife := fun w => match w with
    | Who.embryo => False
    | _ => True
  rule := by intro x; cases x <;> exact Iff.rfl
  sleeperNotConsciousNow := fun h => h
  sleeperProtected := trivial
  embryoNotProtected := fun h => h

end Phase2Criteria

namespace Phase2AdHoc

variable {Being : Type}

theorem L2_has_had_consciousness_protects_that_child_twin
    (HasBeenConscious RightToLife : Being -> Prop)
    (childAtThree : Being)
    (criterion : forall y, RightToLife y <-> HasBeenConscious y)
    (wasConscious : HasBeenConscious childAtThree) :
    RightToLife childAtThree := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2AdHoc

namespace Phase2UniversalRights

variable {Being : Type}

theorem U5_conscious_reading_has_no_birth_problem_twin
    (RightToLife HasBeenConscious : Being -> Prop)
    (preterm30w : Being)
    (reading : forall x, RightToLife x <-> HasBeenConscious x)
    (wasConscious : HasBeenConscious preterm30w) :
    RightToLife preterm30w := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2UniversalRights

namespace Phase2Criteria

variable {Being : Type}

-- CONTROL C4.1 M2_developed_capacity_model: add a premise the model violates (embryoHasBeenConscious)
structure DevelopedCapacityPositionPlus (Being : Type) extends DevelopedCapacityPosition Being where
  embryoHasBeenConscious : HasBeenConscious embryo

def M2_developed_capacity_model_control : DevelopedCapacityPositionPlus Who :=
  { M2_developed_capacity_model with embryoHasBeenConscious := by first | assumption | trivial | simp }

end Phase2Criteria

namespace Phase2AdHoc

variable {Being : Type}

-- CONTROL C4.2 L2_has_had_consciousness_protects_that_child: drop premise "criterion"
theorem L2_has_had_consciousness_protects_that_child_control
    (HasBeenConscious RightToLife : Being -> Prop)
    (childAtThree : Being)
    (wasConscious : HasBeenConscious childAtThree) :
    RightToLife childAtThree := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2AdHoc

namespace Phase2UniversalRights

variable {Being : Type}

-- CONTROL C4.3 U5_conscious_reading_has_no_birth_problem: drop premise "reading"
theorem U5_conscious_reading_has_no_birth_problem_control
    (RightToLife HasBeenConscious : Being -> Prop)
    (preterm30w : Being)
    (wasConscious : HasBeenConscious preterm30w) :
    RightToLife preterm30w := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2UniversalRights
