/-
  NEGATIVE CONTROL for A0016 (was C11) - Wrong, but should not be criminalised (harm reduction)

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Rights

variable {Act : Type}

/-- DR3 (CONSISTENT, model) "Wrong but not punished" is a coherent position: an act
    can be not permissible and not punishable at once (an excuse). -/
structure ExcusedButWrong (Act : Type) where
  act : Act
  Permissible : Act -> Prop
  Punishable : Act -> Prop
  wrong : Not (Permissible act)
  notPunished : Not (Punishable act)

def DR3_excuse_model : ExcusedButWrong Unit where
  act := ()
  Permissible := fun _ => False
  Punishable := fun _ => False
  wrong := fun h => h
  notPunished := fun h => h

end Phase2Rights

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

theorem B5_harm_reduction_twin
    (BanIncreasesHarm ShouldBeLegal : Act -> Prop)
    (H1 : forall a, BanIncreasesHarm a -> ShouldBeLegal a)
    (H2 : BanIncreasesHarm abortion) :
    ShouldBeLegal abortion := by
  first | assumption | trivial | grind | simp_all | omega

end Arguments

end Abortion

namespace Phase2Rights

variable {Act : Type}

-- CONTROL C11.1 DR3_excuse_model: add a premise the model violates (punished)
structure ExcusedButWrongPlus (Act : Type) extends ExcusedButWrong Act where
  punished : Punishable act

def DR3_excuse_model_control : ExcusedButWrongPlus Unit :=
  { DR3_excuse_model with punished := by first | assumption | trivial | simp }

end Phase2Rights

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

-- CONTROL C11.2 B5_harm_reduction: drop premise "H1"
theorem B5_harm_reduction_control
    (BanIncreasesHarm ShouldBeLegal : Act -> Prop)
    (H2 : BanIncreasesHarm abortion) :
    ShouldBeLegal abortion := by
  first | assumption | trivial | grind | simp_all | omega

end Arguments

-- CONTROL C11.3 A10_immoral_hence_banned_invalid: the positive form of the invalid inference
theorem A10_control (Act : Type) (Permissible ShouldBeBanned : Act -> Prop) (a : Act)
    (h : Not (Permissible a)) : ShouldBeBanned a := by
  first | assumption | trivial | grind | simp_all | omega

end Abortion
