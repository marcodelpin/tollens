/-
  NEGATIVE CONTROL for A0121 - palliative sedation with a foreseen hastening of death (double effect)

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

theorem EL3_sedation_permitted_twin (sedation : Act)
    (GoodOrIndifferent BadEffectIntended IntendedAsMeans Proportionate Permissible : Act -> Prop)
    (ddeSide : forall a, GoodOrIndifferent a -> Not (BadEffectIntended a) ->
      Not (IntendedAsMeans a) -> Proportionate a -> Permissible a)
    (goodAct : GoodOrIndifferent sedation)
    (notIntended : Not (BadEffectIntended sedation))
    (notMeans : Not (IntendedAsMeans sedation))
    (proportionate : Proportionate sedation) :
    Permissible sedation := by
  exact ddeSide sedation goodAct notIntended (by assumption) proportionate

-- CONTROL A0121.1 EL3_sedation_permitted: drop premise notMeans (the death is not the means)
theorem EL3_sedation_permitted_control (sedation : Act)
    (GoodOrIndifferent BadEffectIntended IntendedAsMeans Proportionate Permissible : Act -> Prop)
    (ddeSide : forall a, GoodOrIndifferent a -> Not (BadEffectIntended a) ->
      Not (IntendedAsMeans a) -> Proportionate a -> Permissible a)
    (goodAct : GoodOrIndifferent sedation)
    (notIntended : Not (BadEffectIntended sedation))
    (proportionate : Proportionate sedation) :
    Permissible sedation := by
  exact ddeSide sedation goodAct notIntended (by assumption) proportionate

end General

-- CONTROL A0121.2 EL3_double_effect_model: claim that in the model euthanasia is permissible
theorem EL3_double_effect_model_control :
    (fun (c : Case) => c = Case.sedation) Case.vae := by decide

end EndOfLife
