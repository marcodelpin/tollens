/-
  NEGATIVE CONTROL for A0017 (was C12) - "Legal, so moral"; "it happens anyway, so moral"

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace C12Twins

/-! Twins: each invalid inference with the missing bridge premise added (`bridge`), same
    generic proof. They compile, so the failures below come from the missing bridge. -/

theorem B6_twin (Act : Type) (ShouldBeLegal Permissible : Act -> Prop) (a : Act)
    (bridge : forall x, ShouldBeLegal x -> Permissible x)
    (h : ShouldBeLegal a) : Permissible a := by
  first | assumption | trivial | grind | simp_all | omega

theorem B7_twin (Act : Type) (HappensEvenIfBanned Permissible : Act -> Prop) (a : Act)
    (bridge : forall x, HappensEvenIfBanned x -> Permissible x)
    (h : HappensEvenIfBanned a) : Permissible a := by
  first | assumption | trivial | grind | simp_all | omega

theorem Q5_twin (Act : Type) (Unpunished Permissible : Act -> Prop) (a : Act)
    (bridge : forall x, Unpunished x -> Permissible x)
    (h : Unpunished a) : Permissible a := by
  first | assumption | trivial | grind | simp_all | omega

theorem DR4_twin (Act : Type) (Punishable MoralRight : Act -> Prop) (a : Act)
    (bridge : forall x, Not (Punishable x) -> MoralRight x)
    (h : Not (Punishable a)) : MoralRight a := by
  first | assumption | trivial | grind | simp_all | omega

end C12Twins

namespace Abortion

-- CONTROL C12.1 B6_legal_hence_moral_invalid: the positive form of the invalid inference
theorem B6_control (Act : Type) (ShouldBeLegal Permissible : Act -> Prop) (a : Act)
    (h : ShouldBeLegal a) : Permissible a := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C12.2 B7_happens_anyway_invalid: the positive form of the invalid inference
theorem B7_control (Act : Type) (HappensEvenIfBanned Permissible : Act -> Prop) (a : Act)
    (h : HappensEvenIfBanned a) : Permissible a := by
  first | assumption | trivial | grind | simp_all | omega

end Abortion

namespace Phase2Arbitrariness

-- CONTROL C12.3 Q5_unpunished_is_not_permissible: the positive form of the invalid inference
theorem Q5_control (Act : Type) (Unpunished Permissible : Act -> Prop) (a : Act)
    (h : Unpunished a) : Permissible a := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Arbitrariness

namespace Phase2Rights

variable {Act : Type}

-- CONTROL C12.4 DR4_not_punishable_is_not_a_right: the positive form of the invalid inference
theorem DR4_control (Act : Type) (Punishable MoralRight : Act -> Prop) (a : Act)
    (h : Not (Punishable a)) : MoralRight a := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Rights
