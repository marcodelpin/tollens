/-
  NEGATIVE CONTROL for A0123 - one premise set across the abortion and the end-of-life domains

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

theorem EL5_equivalence_inconsistent_twin (withdrawal vae : Act)
    (KillsAnInnocent WithdrawsTreatment Requested Permissible : Act -> Prop)
    (Counterpart : Act -> Act -> Prop)
    (noKillingInnocents : forall b, KillsAnInnocent b -> Not (Permissible b))
    (refusal : forall a, WithdrawsTreatment a -> Requested a -> Permissible a)
    (equivalence : forall a b, Counterpart a b -> Permissible a -> Permissible b)
    (withdraws : WithdrawsTreatment withdrawal) (requested : Requested withdrawal)
    (counterpart : Counterpart withdrawal vae)
    (vaeKills : KillsAnInnocent vae) :
    False := by
  exact noKillingInnocents vae vaeKills
    (equivalence withdrawal vae (by assumption) (refusal withdrawal withdraws requested))

-- CONTROL A0123.1 EL5_equivalence_inconsistent: drop premise counterpart (euthanasia is the killing counterpart of the withdrawal)
theorem EL5_equivalence_inconsistent_control (withdrawal vae : Act)
    (KillsAnInnocent WithdrawsTreatment Requested Permissible : Act -> Prop)
    (Counterpart : Act -> Act -> Prop)
    (noKillingInnocents : forall b, KillsAnInnocent b -> Not (Permissible b))
    (refusal : forall a, WithdrawsTreatment a -> Requested a -> Permissible a)
    (equivalence : forall a b, Counterpart a b -> Permissible a -> Permissible b)
    (withdraws : WithdrawsTreatment withdrawal) (requested : Requested withdrawal)
    (vaeKills : KillsAnInnocent vae) :
    False := by
  exact noKillingInnocents vae vaeKills
    (equivalence withdrawal vae (by assumption) (refusal withdrawal withdraws requested))

end General

-- CONTROL A0123.2 EL5_two_domain_model: claim that in the model euthanasia is permissible
theorem EL5_two_domain_model_control :
    (fun (c : Case) => c = Case.abortionWithdrawal \/ c = Case.treatmentWithdrawal
      \/ c = Case.sedation) Case.vae := by decide

end EndOfLife
