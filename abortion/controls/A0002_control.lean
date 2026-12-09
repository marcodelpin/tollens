/-
  NEGATIVE CONTROL for A0002 (was L2) - Absolute ban, no exception even for the mother's life

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Rights

variable {Act : Type}

theorem DR7_in_no_case_vs_self_defence_twin
    (SelfDefence Permissible : Act -> Prop)
    (lifeSavingAbortion : Act)
    (inNoCase : Not (Permissible lifeSavingAbortion))
    (selfDefenceJustified : forall b, SelfDefence b -> Permissible b)
    (countsAsSelfDefence : SelfDefence lifeSavingAbortion) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL L2.1 DR7_in_no_case_vs_self_defence: drop premise "countsAsSelfDefence"
theorem DR7_in_no_case_vs_self_defence_control
    (SelfDefence Permissible : Act -> Prop)
    (lifeSavingAbortion : Act)
    (inNoCase : Not (Permissible lifeSavingAbortion))
    (selfDefenceJustified : forall b, SelfDefence b -> Permissible b) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Rights
