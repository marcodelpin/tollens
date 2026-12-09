/-
  A0120 - withdrawing life-sustaining treatment at the patient's request
  Verdict: VALID (the refusal permission, in the form of Thomson's T2, permits it); INCONSISTENT (the categorical ban, the permission and "withdrawal kills"); CONSISTENT (ban and permission when withdrawal is letting die)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/Abortion.lean, Proofs/Abortion/Phase2Remaining.lean and
  Proofs/EndOfLife/EndOfLife.lean of the repository (same statements, same proofs). The
  end-of-life theorems are proved by APPLYING the abortion theorems to the withdrawal.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean end-of-life/snippets/A0120.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

-- B2_thomson (VALID), abortion domain (Thomson 1971, F0006). One line per hypothesis:
--   T1 [moral premise]: the one whose support is withdrawn is a person (granted, unused)
--   T2 [moral premise]: withdrawing bodily support with consent is permissible
--   T3 [fact]: the act withdraws support
--   T4 [fact]: the required consent is given
/-- B2 Bodily autonomy, Thomson 1971 (VALID). -/
theorem B2_thomson
    (Person : Being -> Prop) (WithdrawsBodilySupport Consent Permissible : Act -> Prop)
    (T1 : Person (victim abortion))
    (T2 : forall a, WithdrawsBodilySupport a -> Consent a -> Permissible a)
    (T3 : WithdrawsBodilySupport abortion)
    (T4 : Consent abortion) :
    Permissible abortion :=
  T2 abortion T3 T4

end Arguments

end Abortion

namespace Phase2Remaining

variable {Act : Type}

-- IVF1_ivf_with_discarding (INCONSISTENT), abortion domain (row A0004). One line per hypothesis:
--   noKillingInnocents [moral premise]: killing an innocent is never permissible
--   kills [moral premise]: the act kills an innocent
--   accepted [moral premise]: the act is permissible
/-- IVF1 A categorical ban + a permission for an act it covers: INCONSISTENT. -/
theorem IVF1_ivf_with_discarding
    (KillsAnInnocent Permissible : Act -> Prop) (discardSpareEmbryos : Act)
    (noKillingInnocents : forall b, KillsAnInnocent b -> Not (Permissible b))
    (kills : KillsAnInnocent discardSpareEmbryos)
    (accepted : Permissible discardSpareEmbryos) :
    False :=
  noKillingInnocents discardSpareEmbryos kills accepted

end Phase2Remaining

namespace EndOfLife

/-- The acts of the models (two from the abortion domain, four from end of life). -/
inductive Case where
  | abortionWithdrawal
  | feticide
  | treatmentWithdrawal
  | sedation
  | vae
  | assistedSuicide
  deriving DecidableEq

section General

variable {Being Act : Type}

-- EL2_withdrawal_permitted (VALID). One line per hypothesis, what it means:
--   T1 [moral premise]: the patient is a person (granted, unused, as in B2)
--   refusal [moral premise]: withdrawing treatment at the patient's request is permissible (T2 read for treatment; SEP "Voluntary Euthanasia", F0155)
--   withdraws [fact]: the act withdraws treatment
--   requested [fact]: the patient requests it
/-- A0120 (VALID) The refusal permission, by `Abortion.B2_thomson`. -/
theorem EL2_withdrawal_permitted (victim : Act -> Being) (withdrawal : Act)
    (Person : Being -> Prop) (WithdrawsTreatment Requested Permissible : Act -> Prop)
    (T1 : Person (victim withdrawal))
    (refusal : forall a, WithdrawsTreatment a -> Requested a -> Permissible a)
    (withdraws : WithdrawsTreatment withdrawal)
    (requested : Requested withdrawal) :
    Permissible withdrawal :=
  Abortion.B2_thomson victim withdrawal Person WithdrawsTreatment Requested Permissible T1
    refusal withdraws requested

-- EL2_ban_refusal_killing_inconsistent (INCONSISTENT). One line per hypothesis, what it means:
--   noKillingInnocents [moral premise]: killing an innocent is never permissible (IVF1, row A0004)
--   refusal [moral premise]: withdrawing treatment at the patient's request is permissible
--   withdrawalKills [interpretive premise]: withdrawing treatment at request kills an innocent (rejects the doing/allowing distinction here; SEP "Doing vs. Allowing Harm", F0103)
--   withdraws [fact]: the act withdraws treatment
--   requested [fact]: the patient requests it
/-- A0120 (INCONSISTENT) Ban + refusal + "withdrawal kills", by `IVF1_ivf_with_discarding`. -/
theorem EL2_ban_refusal_killing_inconsistent (withdrawal : Act)
    (KillsAnInnocent WithdrawsTreatment Requested Permissible : Act -> Prop)
    (noKillingInnocents : forall b, KillsAnInnocent b -> Not (Permissible b))
    (refusal : forall a, WithdrawsTreatment a -> Requested a -> Permissible a)
    (withdrawalKills : KillsAnInnocent withdrawal)
    (withdraws : WithdrawsTreatment withdrawal) (requested : Requested withdrawal) :
    False :=
  Phase2Remaining.IVF1_ivf_with_discarding KillsAnInnocent Permissible withdrawal
    noKillingInnocents withdrawalKills (refusal withdrawal withdraws requested)

end General

-- EL2_letting_die_model (CONSISTENT): the ban and the refusal permission hold, withdrawal is not
-- a killing (it lets the patient die of the illness), euthanasia is; withdrawal is permitted,
-- euthanasia is not.
/-- A0120 (CONSISTENT) Ban + refusal when withdrawal is letting die. -/
theorem EL2_letting_die_model :
    let KillsAnInnocent := fun (c : Case) => c = Case.vae
    let WithdrawsTreatment := fun (c : Case) => c = Case.treatmentWithdrawal
    let Requested := fun (c : Case) => c = Case.treatmentWithdrawal \/ c = Case.vae
    let Permissible := fun (c : Case) => c = Case.treatmentWithdrawal
    (forall b, KillsAnInnocent b -> Not (Permissible b)) /\
    (forall a, WithdrawsTreatment a -> Requested a -> Permissible a) /\
    Not (KillsAnInnocent Case.treatmentWithdrawal) /\ KillsAnInnocent Case.vae /\
    Permissible Case.treatmentWithdrawal /\ Not (Permissible Case.vae) := by
  dsimp only
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  all_goals first | (intro a; cases a <;> decide) | decide

end EndOfLife

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Abortion.B2_thomson
#print axioms Phase2Remaining.IVF1_ivf_with_discarding
#print axioms EndOfLife.EL2_withdrawal_permitted
#print axioms EndOfLife.EL2_ban_refusal_killing_inconsistent
#print axioms EndOfLife.EL2_letting_die_model
