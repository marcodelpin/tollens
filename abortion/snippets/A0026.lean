/-
  A0026 (was C17) - "Conscience decides" as a general principle
  Verdict: INCONSISTENT with an added premise: some act a conscience approves is impermissible
  (CN1)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0026.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Additional

variable {Act Being : Type}

-- CN1_conscience_principle_proves_too_much (INCONSISTENT). One line per hypothesis, what it means:
--   principle [moral premise]: what a person's conscience approves is permissible for them
--   approved [fact]: some conscience approves the act
--   wrong [moral premise]: the act is wrong (not permissible)
/-- CN1 (INCONSISTENT) "What a person's conscience approves is permissible for them"
    (one reading of the conscience argument) proves too much: some consciences approve
    acts everyone holds wrong. The principle alone is satisfiable; the contradiction
    needs the added case of an approved act that is impermissible (`approved`,
    `wrong`). -/
theorem CN1_conscience_principle_proves_too_much
    (ConscienceApproves Permissible : Act -> Prop) (wrongAct : Act)
    (principle : forall a, ConscienceApproves a -> Permissible a)
    (approved : ConscienceApproves wrongAct) (wrong : Not (Permissible wrongAct)) :
    False :=
  wrong (principle wrongAct approved)

end Phase2Additional

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Additional.CN1_conscience_principle_proves_too_much
