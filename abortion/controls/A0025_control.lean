/-
  NEGATIVE CONTROL for A0025 (was C16) - Sex equality (bans burden only women)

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

theorem SE1_sex_equality_with_its_premise_twin
    (BurdensOnlyWomen GroundedInBiology Discriminatory : Act -> Prop)
    (ban : Act)
    (rule : forall a, BurdensOnlyWomen a -> Not (GroundedInBiology a) -> Discriminatory a)
    (only : BurdensOnlyWomen ban)
    (notBiological : Not (GroundedInBiology ban)) :
    Discriminatory ban := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C16.1 SE1_sex_equality_with_its_premise: drop premise "rule"
theorem SE1_sex_equality_with_its_premise_control
    (BurdensOnlyWomen GroundedInBiology Discriminatory : Act -> Prop)
    (ban : Act)
    (only : BurdensOnlyWomen ban)
    (notBiological : Not (GroundedInBiology ban)) :
    Discriminatory ban := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C16.2 SE2_incidence_alone_is_not_discrimination: the positive form of the invalid inference
theorem SE2_control (Act : Type) (BurdensOnlyWomen Discriminatory : Act -> Prop) (a : Act)
    (h : BurdensOnlyWomen a) : Discriminatory a := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Additional
