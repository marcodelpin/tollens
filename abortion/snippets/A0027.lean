/-
  A0027 (was C18) - Withdrawal of support after rape (Thomson, TR1) and self-defence against an innocent threat (McDonough, DR7); Little's role-based duty (1999) is not formalized
  Verdict: VALID for the withdrawal of support after rape, given Thomson's principle, the
  premise that without consent to the act there is no responsibility for the dependence, no
  consent to the act, and that the abortion withdraws support (TR1); INCONSISTENT with an absolute ban when self-defence is a justification and the
  life-saving abortion counts as self-defence (DR7)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0027.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Thomson

variable {Act : Type}

-- TR1_rape_case (VALID). One line per hypothesis, what it means:
--   noConsentNoResponsibility [moral premise]: without consent to the act there is no responsibility for the dependence
--   thomson [moral premise]: Thomson's principle: withdrawing support is permissible when one is not responsible for the dependence
--   rape [fact]: the woman did not consent to the act (rape)
--   withdraws [fact]: the abortion withdraws support
/-- TR1 (VALID) Rape: no consent to the act, hence no responsibility for the
    dependence. With Thomson's principle, disconnecting is permissible. This is the
    case most pro-life authors concede (Abortion.repairedPositionModel). -/
theorem TR1_rape_case
    (ConsentedToTheAct ResponsibleForDependence Withdraws Permissible : Act -> Prop) (a : Act)
    (noConsentNoResponsibility : forall b, Not (ConsentedToTheAct b) -> Not (ResponsibleForDependence b))
    (thomson : forall b, Withdraws b -> Not (ResponsibleForDependence b) -> Permissible b)
    (rape : Not (ConsentedToTheAct a)) (withdraws : Withdraws a) :
    Permissible a :=
  thomson a withdraws (noConsentNoResponsibility a rape)

end Phase2Thomson

namespace Phase2Rights

variable {Act : Type}

-- DR7_in_no_case_vs_self_defence (INCONSISTENT). One line per hypothesis, what it means:
--   inNoCase [moral premise]: the life-saving abortion is not permissible (no exception at all)
--   selfDefenceJustified [moral premise]: killing in self-defence is justified (permissible)
--   countsAsSelfDefence [moral premise]: the life-saving abortion counts as self-defence (contested: the fetus is an innocent threat)
/-- DR7 (INCONSISTENT) "In NO case" clashes with the premise
    ("killing in self-defence is a fully justified homicide") when the
    pregnancy threatens the woman's life and that case is counted as self-defence.
    One of three must go: "in no case" (say: no case WITHOUT a threat to her life),
    or self-defence as justification, or counting this as self-defence (the fetus is
    an innocent threat, not an aggressor: whether self-defence covers innocent
    threats is debated). -/
theorem DR7_in_no_case_vs_self_defence
    (SelfDefence Permissible : Act -> Prop) (lifeSavingAbortion : Act)
    (inNoCase : Not (Permissible lifeSavingAbortion))
    (selfDefenceJustified : forall b, SelfDefence b -> Permissible b)
    (countsAsSelfDefence : SelfDefence lifeSavingAbortion) :
    False :=
  inNoCase (selfDefenceJustified lifeSavingAbortion countsAsSelfDefence)

end Phase2Rights

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Thomson.TR1_rape_case
#print axioms Phase2Rights.DR7_in_no_case_vs_self_defence
