/-
  NEGATIVE CONTROL for A0019 (was L6) - Impairment argument (Hendricks 2019): grants the fetus is not a person

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Additional

variable {Act Being : Type}

theorem IA1_impairment_argument_twin
    (Impairment : Act -> Nat)
    (Wrong : Act -> Prop)
    (causeFAS abortion : Act)
    (fasIsWrong : Wrong causeFAS)
    (moreImpairmentNoLessWrong : forall a b, Impairment a <= Impairment b -> Wrong a -> Wrong b)
    (killingImpairsMore : Impairment causeFAS <= Impairment abortion) :
    Wrong abortion := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL L6.1 IA1_impairment_argument: drop premise "moreImpairmentNoLessWrong"
theorem IA1_impairment_argument_control
    (Impairment : Act -> Nat)
    (Wrong : Act -> Prop)
    (causeFAS abortion : Act)
    (fasIsWrong : Wrong causeFAS)
    (killingImpairsMore : Impairment causeFAS <= Impairment abortion) :
    Wrong abortion := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Additional
