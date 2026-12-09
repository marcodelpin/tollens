/-
  A0015 (was C10) - A right "for any reason" plus a ban on sex-selective abortion
  Verdict: INCONSISTENT

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0015.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Remaining

variable {Act : Type}

-- SS1_sex_selection (INCONSISTENT). One line per hypothesis, what it means:
--   anyReason [moral premise]: abortion is permissible for any reason
--   sexSelectionWrong [moral premise]: sex-selective abortion is not permissible
/-- SS1 (INCONSISTENT) "Abortion is a right for ANY reason" + "abortion chosen because
    the fetus is a girl (sex selection) is wrong", which many pro-choice authors hold.
    Repair: a right limited by reasons - which is no longer a right for any reason. -/
theorem SS1_sex_selection
    (Permissible : Act -> Prop) (sexSelectiveAbortion : Act)
    (anyReason : forall b, Permissible b)
    (sexSelectionWrong : Not (Permissible sexSelectiveAbortion)) :
    False :=
  sexSelectionWrong (anyReason sexSelectiveAbortion)

end Phase2Remaining

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Remaining.SS1_sex_selection
