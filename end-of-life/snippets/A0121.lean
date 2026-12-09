/-
  A0121 - palliative sedation with a foreseen hastening of death (double effect)
  Verdict: VALID (the side-effect clause permits the sedation); VALID (the means clause forbids euthanasia); INCONSISTENT (the side-effect clause with a ban on every hastening); CONSISTENT (both clauses, sedation permitted, euthanasia forbidden)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/Phase2Remaining.lean and Proofs/EndOfLife/EndOfLife.lean of
  the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean end-of-life/snippets/A0121.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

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

-- EL3_sedation_permitted (VALID). One line per hypothesis, what it means:
--   ddeSide [moral premise]: an act good or indifferent in itself, whose bad effect is not intended, is not intended as the means of the good effect and is outweighed, is permissible (side-effect clause, four conditions modelled on Mangan's formulation in SEP "Doctrine of Double Effect", F0101; unlike his, they do not require that the good effect be intended, and the third is about the means, not about causation)
--   goodAct [moral premise]: sedation to relieve suffering is, in itself, a good or indifferent act
--   notIntended [interpretive premise]: the hastening of death is not intended, neither as an end nor otherwise
--   notMeans [interpretive premise]: the death is foreseen, not intended as the means by which the suffering is relieved
--   proportionate [moral premise]: the relief outweighs the hastening of death
/-- A0121 (VALID) The side-effect clause permits the sedation. -/
theorem EL3_sedation_permitted (sedation : Act)
    (GoodOrIndifferent BadEffectIntended IntendedAsMeans Proportionate Permissible : Act -> Prop)
    (ddeSide : forall a, GoodOrIndifferent a -> Not (BadEffectIntended a) ->
      Not (IntendedAsMeans a) -> Proportionate a -> Permissible a)
    (goodAct : GoodOrIndifferent sedation)
    (notIntended : Not (BadEffectIntended sedation))
    (notMeans : Not (IntendedAsMeans sedation))
    (proportionate : Proportionate sedation) :
    Permissible sedation :=
  ddeSide sedation goodAct notIntended notMeans proportionate

-- EL3_vae_forbidden_as_means (VALID). One line per hypothesis, what it means:
--   doubleEffect [moral premise]: a death intended as a means is never permissible (DE1, row A0020; F0101)
--   deathIsMeans [interpretive premise]: in euthanasia the death is the means by which the suffering ends
/-- A0121 (VALID) The means clause forbids euthanasia. -/
theorem EL3_vae_forbidden_as_means (vae : Act)
    (IntendedAsMeans Permissible : Act -> Prop)
    (doubleEffect : forall a, IntendedAsMeans a -> Not (Permissible a))
    (deathIsMeans : IntendedAsMeans vae) :
    Not (Permissible vae) :=
  doubleEffect vae deathIsMeans

-- EL3_side_effect_vs_hastening_ban_inconsistent (INCONSISTENT). One line per hypothesis:
--   hasteningBan [moral premise]: no act that hastens the death of an innocent, foreseen or intended, is permissible
--   ddeSide [moral premise]: the side-effect clause of double effect, with the four conditions modelled on Mangan's formulation
--   hastens [case premise]: the case considered is one in which the sedation hastens the death of an innocent (whether it does in practice is an empirical question, not settled here)
--   goodAct [moral premise]: the sedation is, in itself, a good or indifferent act
--   notIntended [interpretive premise]: the hastening of death is not intended
--   notMeans [interpretive premise]: the death is not intended as the means
--   proportionate [moral premise]: the relief outweighs the hastening
/-- A0121 (INCONSISTENT) Side-effect clause + hastening ban, by `IVF1_ivf_with_discarding`. -/
theorem EL3_side_effect_vs_hastening_ban_inconsistent (sedation : Act)
    (HastensDeathOfInnocent GoodOrIndifferent BadEffectIntended IntendedAsMeans Proportionate
      Permissible : Act -> Prop)
    (hasteningBan : forall b, HastensDeathOfInnocent b -> Not (Permissible b))
    (ddeSide : forall a, GoodOrIndifferent a -> Not (BadEffectIntended a) ->
      Not (IntendedAsMeans a) -> Proportionate a -> Permissible a)
    (hastens : HastensDeathOfInnocent sedation)
    (goodAct : GoodOrIndifferent sedation)
    (notIntended : Not (BadEffectIntended sedation))
    (notMeans : Not (IntendedAsMeans sedation))
    (proportionate : Proportionate sedation) :
    False :=
  Phase2Remaining.IVF1_ivf_with_discarding HastensDeathOfInnocent Permissible sedation
    hasteningBan hastens (ddeSide sedation goodAct notIntended notMeans proportionate)

end General

-- EL3_double_effect_model (CONSISTENT): both clauses of double effect; sedation permitted,
-- euthanasia forbidden.
/-- A0121 (CONSISTENT) Both clauses of double effect. -/
theorem EL3_double_effect_model :
    let GoodOrIndifferent := fun (c : Case) => c = Case.sedation
    let BadEffectIntended := fun (c : Case) => c = Case.vae
    let IntendedAsMeans := fun (c : Case) => c = Case.vae
    let Proportionate := fun (c : Case) => c = Case.sedation
    let Permissible := fun (c : Case) => c = Case.sedation
    (forall a, IntendedAsMeans a -> Not (Permissible a)) /\
    (forall a, GoodOrIndifferent a -> Not (BadEffectIntended a) -> Not (IntendedAsMeans a) ->
      Proportionate a -> Permissible a) /\
    Permissible Case.sedation /\ Not (Permissible Case.vae) := by
  dsimp only
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  all_goals first | (intro a; cases a <;> decide) | decide

end EndOfLife

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Phase2Remaining.IVF1_ivf_with_discarding
#print axioms EndOfLife.EL3_sedation_permitted
#print axioms EndOfLife.EL3_vae_forbidden_as_means
#print axioms EndOfLife.EL3_side_effect_vs_hastening_ban_inconsistent
#print axioms EndOfLife.EL3_double_effect_model
