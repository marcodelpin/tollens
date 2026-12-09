/-
  A0025 (was C16) - Sex equality (bans burden only women)
  Verdict: VALID with a sufficient premise: a burden on one sex not grounded in biology is discrimination (SE1); INVALID from incidence alone (SE2)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0025.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Additional

variable {Act Being : Type}

-- SE1_sex_equality_with_its_premise (VALID). One line per hypothesis, what it means:
--   rule [moral premise]: a law that burdens only women, for a reason not grounded in biology, is discriminatory
--   only [fact]: the ban burdens only women
--   notBiological [moral premise]: the burden is not grounded in biology (the contested premise)
/-- SE1 (VALID) Sex-equality argument (Siegel, Ginsburg): a law that burdens only women,
    for a reason NOT grounded in biology, is sex discrimination. -/
theorem SE1_sex_equality_with_its_premise
    (BurdensOnlyWomen GroundedInBiology Discriminatory : Act -> Prop) (ban : Act)
    (rule : forall a, BurdensOnlyWomen a -> Not (GroundedInBiology a) -> Discriminatory a)
    (only : BurdensOnlyWomen ban) (notBiological : Not (GroundedInBiology ban)) :
    Discriminatory ban :=
  rule ban only notBiological

-- SE2_incidence_alone_is_not_discrimination (INVALID): the theorem states that the inference does NOT hold for all
-- cases, by exhibiting a countermodel (premises true, conclusion false).
/-- SE2 (INVALID) Without that premise it does not follow: a burden falling only on women
    because only women gestate (biology) is not shown discriminatory by its incidence
    alone (countermodel). Whether the burden is "grounded in biology" is the contested
    premise (critics: Girgis 2022). -/
theorem SE2_incidence_alone_is_not_discrimination :
    Not (forall (Act : Type) (BurdensOnlyWomen Discriminatory : Act -> Prop) (a : Act),
      BurdensOnlyWomen a -> Discriminatory a) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial

end Phase2Additional

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Additional.SE1_sex_equality_with_its_premise
#print axioms Phase2Additional.SE2_incidence_alone_is_not_discrimination
