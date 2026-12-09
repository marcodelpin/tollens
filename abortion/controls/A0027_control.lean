/-
  NEGATIVE CONTROL for A0027 (was C18) - Withdrawal of support after rape (Thomson, TR1) and self-defence against an innocent threat (McDonough, DR7); Little's role-based duty (1999) is not formalized

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Thomson

variable {Act : Type}

theorem TR1_rape_case_twin
    (ConsentedToTheAct ResponsibleForDependence Withdraws Permissible : Act -> Prop)
    (a : Act)
    (noConsentNoResponsibility : forall b, Not (ConsentedToTheAct b) -> Not (ResponsibleForDependence b))
    (thomson : forall b, Withdraws b -> Not (ResponsibleForDependence b) -> Permissible b)
    (rape : Not (ConsentedToTheAct a))
    (withdraws : Withdraws a) :
    Permissible a := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Thomson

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

end Phase2Rights

namespace Phase2Thomson

variable {Act : Type}

-- CONTROL C18.1 TR1_rape_case: drop premise "thomson"
theorem TR1_rape_case_control
    (ConsentedToTheAct ResponsibleForDependence Withdraws Permissible : Act -> Prop)
    (a : Act)
    (noConsentNoResponsibility : forall b, Not (ConsentedToTheAct b) -> Not (ResponsibleForDependence b))
    (rape : Not (ConsentedToTheAct a))
    (withdraws : Withdraws a) :
    Permissible a := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Thomson

namespace Phase2Rights

variable {Act : Type}

-- CONTROL C18.2 DR7_in_no_case_vs_self_defence: drop premise "countsAsSelfDefence"
theorem DR7_in_no_case_vs_self_defence_control
    (SelfDefence Permissible : Act -> Prop)
    (lifeSavingAbortion : Act)
    (inNoCase : Not (Permissible lifeSavingAbortion))
    (selfDefenceJustified : forall b, SelfDefence b -> Permissible b) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Rights
