/-
  A0021 (was L8) - "Never kill a human being" (consistent life ethic) plus death penalty
  Verdict: INCONSISTENT

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0021.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Additional

variable {Act Being : Type}

-- CL2_never_kill_a_human_being_vs_death_penalty (INCONSISTENT). One line per hypothesis, what it means:
--   principle [moral premise]: killing a human being is never permissible
--   kills [fact]: an execution kills a human being
--   supported [moral premise]: the execution is permissible (the death penalty is supported)
/-- CL2 (INCONSISTENT) But with the WIDER principle "never kill a human being" (the
    consistent life ethic), supporting the death penalty contradicts it. Which principle
    a pro-life person holds decides whether the tu quoque lands. -/
theorem CL2_never_kill_a_human_being_vs_death_penalty
    (KillsAHumanBeing Permissible : Act -> Prop) (execution : Act)
    (principle : forall a, KillsAHumanBeing a -> Not (Permissible a))
    (kills : KillsAHumanBeing execution) (supported : Permissible execution) :
    False :=
  principle execution kills supported

-- CL1_innocence_principle_allows_execution (INVALID). No hypothesis: the theorem is the countermodel
--   (one act, killing no innocent, permissible) to "never kill an innocent" => "no execution is permissible"
/-- CL1 (INVALID) Answer to a tu quoque against pro-life supporters of the death
    penalty: the principle "never kill an INNOCENT" says nothing about executing the
    guilty (countermodel), so holding both is not inconsistent. -/
theorem CL1_innocence_principle_allows_execution :
    Not (forall (Act : Type) (KillsAnInnocent Permissible : Act -> Prop) (execution : Act),
      (forall a, KillsAnInnocent a -> Not (Permissible a)) -> Not (Permissible execution)) := by
  intro h
  exact h Unit (fun _ => False) (fun _ => True) () (fun _ hk => False.elim hk) trivial

end Phase2Additional

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Additional.CL2_never_kill_a_human_being_vs_death_penalty
#print axioms Phase2Additional.CL1_innocence_principle_allows_execution
