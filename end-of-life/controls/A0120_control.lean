/-
  NEGATIVE CONTROL for A0120 - withdrawing life-sustaining treatment at the patient's request

  Part 1 (before the first "-- CONTROL" marker): the declarations the blocks use and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  or the positive form of a countermodel. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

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

variable {Act : Type}

theorem EL2_ban_refusal_killing_inconsistent_twin (withdrawal : Act)
    (KillsAnInnocent WithdrawsTreatment Requested Permissible : Act -> Prop)
    (noKillingInnocents : forall b, KillsAnInnocent b -> Not (Permissible b))
    (refusal : forall a, WithdrawsTreatment a -> Requested a -> Permissible a)
    (withdrawalKills : KillsAnInnocent withdrawal)
    (withdraws : WithdrawsTreatment withdrawal) (requested : Requested withdrawal) :
    False := by
  exact noKillingInnocents withdrawal (by assumption) (refusal withdrawal withdraws requested)

-- CONTROL A0120.1 EL2_ban_refusal_killing_inconsistent: drop premise withdrawalKills (withdrawal at request kills an innocent)
theorem EL2_ban_refusal_killing_inconsistent_control (withdrawal : Act)
    (KillsAnInnocent WithdrawsTreatment Requested Permissible : Act -> Prop)
    (noKillingInnocents : forall b, KillsAnInnocent b -> Not (Permissible b))
    (refusal : forall a, WithdrawsTreatment a -> Requested a -> Permissible a)
    (withdraws : WithdrawsTreatment withdrawal) (requested : Requested withdrawal) :
    False := by
  exact noKillingInnocents withdrawal (by assumption) (refusal withdrawal withdraws requested)

end General

-- CONTROL A0120.2 EL2_letting_die_model: claim that in the model withdrawing treatment kills an innocent
theorem EL2_letting_die_model_control :
    (fun (c : Case) => c = Case.vae) Case.treatmentWithdrawal := by decide

end EndOfLife
