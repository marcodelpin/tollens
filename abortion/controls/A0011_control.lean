/-
  NEGATIVE CONTROL for A0011 (was C6) - Viability as the line

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

theorem C3_viability_vs_intrinsic_status_twin
    (Protected Viable : Being -> Prop)
    (SameIntrinsic : Being -> Being -> Prop)
    (x y : Being)
    (intrinsic : forall u v, SameIntrinsic u v -> (Protected u <-> Protected v))
    (viability : forall u, Protected u <-> Viable u)
    (alike : SameIntrinsic x y)
    (vx : Viable x)
    (nvy : Not (Viable y)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C6.1 C3_viability_vs_intrinsic_status: drop premise "intrinsic"
theorem C3_viability_vs_intrinsic_status_control
    (Protected Viable : Being -> Prop)
    (SameIntrinsic : Being -> Being -> Prop)
    (x y : Being)
    (viability : forall u, Protected u <-> Viable u)
    (alike : SameIntrinsic x y)
    (vx : Viable x)
    (nvy : Not (Viable y)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Arguments

end Abortion
