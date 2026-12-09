/-
  A0002 (was L2) - Absolute ban, no exception even for the mother's life
  Verdict: CONDITIONAL: INCONSISTENT when two premises are added together, self-defence is a full
  justification and the life-saving abortion counts as self-defence against an innocent threat
  (DR7); no joint model of the ban alone is given

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0002.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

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
#print axioms Phase2Rights.DR7_in_no_case_vs_self_defence
