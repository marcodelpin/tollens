/-
  A0019 (was L6) - Impairment argument (Hendricks 2019): grants the fetus is not a person
  Verdict: VALID

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0019.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Additional

variable {Act Being : Type}

-- IA1_impairment_argument (VALID). One line per hypothesis, what it means:
--   fasIsWrong [moral premise]: causing fetal alcohol syndrome is wrong
--   moreImpairmentNoLessWrong [moral premise]: an act that impairs at least as much is at least as wrong
--   killingImpairsMore [moral premise]: killing impairs at least as much as causing FAS (contested)
/-- IA1 (VALID) Impairment argument (Hendricks 2019): it GRANTS that the fetus is not a
    person. Causing fetal alcohol syndrome is wrong; an act that impairs more is at
    least as wrong; killing impairs more than FAS; so abortion is wrong. Contested
    premise (Raesaenen 2020, Crummett 2021): whether killing "impairs" at all - the FAS
    child lives with the harm, the killed fetus has no life left to be impaired. -/
theorem IA1_impairment_argument
    (Impairment : Act -> Nat) (Wrong : Act -> Prop) (causeFAS abortion : Act)
    (fasIsWrong : Wrong causeFAS)
    (moreImpairmentNoLessWrong : forall a b, Impairment a <= Impairment b -> Wrong a -> Wrong b)
    (killingImpairsMore : Impairment causeFAS <= Impairment abortion) :
    Wrong abortion :=
  moreImpairmentNoLessWrong causeFAS abortion killingImpairsMore fasIsWrong

end Phase2Additional

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Additional.IA1_impairment_argument
