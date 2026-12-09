/-
  NEGATIVE CONTROL for A0004 (was L4) - Root capacity plus IVF that discards embryos

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Remaining

variable {Act : Type}

theorem IVF1_ivf_with_discarding_twin
    (KillsAnInnocent Permissible : Act -> Prop)
    (discardSpareEmbryos : Act)
    (noKillingInnocents : forall b, KillsAnInnocent b -> Not (Permissible b))
    (kills : KillsAnInnocent discardSpareEmbryos)
    (accepted : Permissible discardSpareEmbryos) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL L4.1 IVF1_ivf_with_discarding: drop premise "accepted"
theorem IVF1_ivf_with_discarding_control
    (KillsAnInnocent Permissible : Act -> Prop)
    (discardSpareEmbryos : Act)
    (noKillingInnocents : forall b, KillsAnInnocent b -> Not (Permissible b))
    (kills : KillsAnInnocent discardSpareEmbryos) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Remaining
