/-
  NEGATIVE CONTROL for A0119 - voluntary active euthanasia under the premises of the abortion domain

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

variable {Being Act : Type}

theorem EL1_vae_ban_from_future_twin (victim : Act -> Being) (vae : Act)
    (HasValuableFuture : Being -> Prop) (Kills Permissible : Act -> Prop)
    (M1 : forall a, Kills a -> HasValuableFuture (victim a) -> Not (Permissible a))
    (M2 : HasValuableFuture (victim vae))
    (M3 : Kills vae) :
    Not (Permissible vae) := by
  intro hp; exact M1 vae M3 (by assumption) hp

-- CONTROL A0119.1 EL1_vae_ban_from_future: drop premise M2 (the patient's future is valuable)
theorem EL1_vae_ban_from_future_control (victim : Act -> Being) (vae : Act)
    (HasValuableFuture : Being -> Prop) (Kills Permissible : Act -> Prop)
    (M1 : forall a, Kills a -> HasValuableFuture (victim a) -> Not (Permissible a))
    (M3 : Kills vae) :
    Not (Permissible vae) := by
  intro hp; exact M1 vae M3 (by assumption) hp

end General

-- CONTROL A0119.2 EL1_future_account_model: claim that in the model the patient's future is valuable
theorem EL1_future_model_control : (fun (_ : Case) => False) Case.vae := by decide

end EndOfLife
