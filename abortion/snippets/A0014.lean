/-
  A0014 (was C9) - Bodily autonomy, consensual sex with contraception
  Verdict: CONDITIONAL: "precautions remove responsibility" is INCONSISTENT with "an accepted residual risk keeps responsibility" (CR5) and with liability of a prudent driver (CL1)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0014.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Thomson

variable {Act : Type}

-- CR5_precautions_vs_accepted_risk (INCONSISTENT). One line per hypothesis, what it means:
--   thomson [moral premise]: whoever took reasonable precautions is not responsible
--   acceptedRisk [moral premise]: whoever accepted a known residual risk is responsible for its outcome
--   precautions [fact]: the couple took precautions (contraception)
--   residual [fact]: the couple accepted the known residual risk
/-- CR5 (INCONSISTENT) What is left of the dispute: Thomson's "people-seeds" (an
    innocent seed takes root despite the window screens) rests on "reasonable
    precautions remove responsibility"; CR1 says "a known residual risk
    accepted keeps it". On a couple using contraception both cannot hold: ONE of the
    two premises has to go, and that choice is the open moral premise. -/
theorem CR5_precautions_vs_accepted_risk
    (TookPrecautions AcceptedResidualRisk Responsible : Act -> Prop) (sex : Act)
    (thomson : forall a, TookPrecautions a -> Not (Responsible a))
    (acceptedRisk : forall a, AcceptedResidualRisk a -> Responsible a)
    (precautions : TookPrecautions sex) (residual : AcceptedResidualRisk sex) :
    False :=
  thomson sex precautions (acceptedRisk sex residual)

-- CL1_prudent_driver_vs_precautions_principle (INCONSISTENT). One line per hypothesis, what it means:
--   thomson [moral premise]: whoever took precautions is not responsible
--   prudent [fact]: the driver took every precaution
--   driverLiable [moral premise]: the prudent driver who hits someone is liable (responsible)
/-- CL1 (INCONSISTENT) The consistency argument: whoever holds that a
    PRUDENT driver who still hits someone is liable cannot also hold, universally,
    "whoever took precautions is not responsible" (Thomson's people-seeds premise).
    This is logic, not taste: the two premises contradict on the driver. -/
theorem CL1_prudent_driver_vs_precautions_principle
    (TookPrecautions Responsible : Act -> Prop) (prudentDriverHitsSomeone : Act)
    (thomson : forall a, TookPrecautions a -> Not (Responsible a))
    (prudent : TookPrecautions prudentDriverHitsSomeone)
    (driverLiable : Responsible prudentDriverHitsSomeone) :
    False :=
  thomson prudentDriverHitsSomeone prudent driverLiable

end Phase2Thomson

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Thomson.CR5_precautions_vs_accepted_risk
#print axioms Phase2Thomson.CL1_prudent_driver_vs_precautions_principle
