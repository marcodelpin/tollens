/-
  A0007 (was C2) - Lacks a property NOW (consciousness, heartbeat, viability)
  Verdict: INCONSISTENT

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0007.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Criteria

variable {Being : Type}

-- M1_marginal_case (INCONSISTENT). One line per hypothesis, what it means:
--   criterion [moral premise]: whoever lacks P now has no right to life
--   lacksP [fact]: a born human being lacks P now (sleep, anaesthesia, coma, ...)
--   hasRight [moral premise]: that born human being has the right to life
/-- M1 (INCONSISTENT) "Whoever lacks P now has no right to life" + one born human
    who lacks P now and has the right to life. Instances, all real:
      consciousness  -> a sleeping person, a patient under general anaesthesia, coma
      heartbeat      -> a patient with a total artificial heart (heart removed)
      sentience      -> general anaesthesia
      viability      -> a patient alive only on a ventilator or on dialysis
      rationality    -> a newborn, advanced dementia, profound cognitive disability
    Objection (1) refutes an occurrent criterion P whenever some born human who lacks P
    now has the right to life (the witness `bornHuman`); the list above names a candidate
    witness for each criterion, and that witness is a premise, not a theorem. -/
theorem M1_marginal_case
    (P RightToLife : Being -> Prop) (bornHuman : Being)
    (criterion : forall x, Not (P x) -> Not (RightToLife x))
    (lacksP : Not (P bornHuman)) (hasRight : RightToLife bornHuman) :
    False :=
  criterion bornHuman lacksP hasRight

end Phase2Criteria

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Criteria.M1_marginal_case
