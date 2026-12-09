/-
  NEGATIVE CONTROL for A0014 (was C9) - Bodily autonomy, consensual sex with contraception

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Thomson

variable {Act : Type}

theorem CR5_precautions_vs_accepted_risk_twin
    (TookPrecautions AcceptedResidualRisk Responsible : Act -> Prop)
    (sex : Act)
    (thomson : forall a, TookPrecautions a -> Not (Responsible a))
    (acceptedRisk : forall a, AcceptedResidualRisk a -> Responsible a)
    (precautions : TookPrecautions sex)
    (residual : AcceptedResidualRisk sex) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

theorem CL1_prudent_driver_vs_precautions_principle_twin
    (TookPrecautions Responsible : Act -> Prop)
    (prudentDriverHitsSomeone : Act)
    (thomson : forall a, TookPrecautions a -> Not (Responsible a))
    (prudent : TookPrecautions prudentDriverHitsSomeone)
    (driverLiable : Responsible prudentDriverHitsSomeone) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C9.1 CR5_precautions_vs_accepted_risk: drop premise "acceptedRisk"
theorem CR5_precautions_vs_accepted_risk_control
    (TookPrecautions AcceptedResidualRisk Responsible : Act -> Prop)
    (sex : Act)
    (thomson : forall a, TookPrecautions a -> Not (Responsible a))
    (precautions : TookPrecautions sex)
    (residual : AcceptedResidualRisk sex) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C9.2 CL1_prudent_driver_vs_precautions_principle: drop premise "driverLiable"
theorem CL1_prudent_driver_vs_precautions_principle_control
    (TookPrecautions Responsible : Act -> Prop)
    (prudentDriverHitsSomeone : Act)
    (thomson : forall a, TookPrecautions a -> Not (Responsible a))
    (prudent : TookPrecautions prudentDriverHitsSomeone) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Thomson
