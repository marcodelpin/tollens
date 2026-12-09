/-
  A0011 (was C6) - Viability as the line
  Verdict: INCONSISTENT with intrinsic status

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0011.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

-- C3_viability_vs_intrinsic_status (INCONSISTENT). One line per hypothesis, what it means:
--   intrinsic [moral premise]: beings alike in every intrinsic respect have the same protection
--   viability [moral premise]: protection holds exactly for the viable
--   alike [fact]: x and y are alike in every intrinsic respect
--   vx [fact]: x is viable (a neonatal unit exists)
--   nvy [fact]: y is not viable (no such unit exists where y is)
/-- C3 (for-side and legal practice) Protection starts at viability + moral status
    depends only on intrinsic properties: INCONSISTENT, because viability depends
    on the hospital. Two fetuses alike in every intrinsic respect, one viable in a
    neonatal unit, one not viable where none exists. One premise has to go. -/
theorem C3_viability_vs_intrinsic_status
    (Protected Viable : Being -> Prop) (SameIntrinsic : Being -> Being -> Prop) (x y : Being)
    (intrinsic : forall u v, SameIntrinsic u v -> (Protected u <-> Protected v))
    (viability : forall u, Protected u <-> Viable u)
    (alike : SameIntrinsic x y) (vx : Viable x) (nvy : Not (Viable y)) :
    False :=
  nvy ((viability y).mp ((intrinsic x y alike).mp ((viability x).mpr vx)))

end Arguments

end Abortion

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Abortion.C3_viability_vs_intrinsic_status
