/-
  A0123 - one premise set across the abortion and the end-of-life domains
  Verdict: INCONSISTENT (the equivalence of killing and letting die with the ban, the refusal permission and the counterpart premise); INCONSISTENT ("it will die anyway" with the ban on killing a terminal patient); CONSISTENT (T2, ME1, DR8, A0120 and A0121 in both domains)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/Phase2Remaining.lean and Proofs/EndOfLife/EndOfLife.lean of
  the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean end-of-life/snippets/A0123.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Phase2Remaining

variable {Act : Type}

-- LA1_will_die_anyway (INCONSISTENT), abortion domain. One line per hypothesis:
--   principle [moral premise]: a being that will die soon anyway may be killed
--   terminal [fact]: the patient will die soon anyway
--   forbidden [moral premise]: the terminally ill patient may not be killed by another
/-- LA1 "It will die anyway, so it may be killed" + a terminal patient: INCONSISTENT. -/
theorem LA1_will_die_anyway
    (WillDieSoonAnyway MayBeKilled : Act -> Prop) (killTerminalPatient : Act)
    (principle : forall b, WillDieSoonAnyway b -> MayBeKilled b)
    (terminal : WillDieSoonAnyway killTerminalPatient)
    (forbidden : Not (MayBeKilled killTerminalPatient)) :
    False :=
  forbidden (principle killTerminalPatient terminal)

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

-- EL5_equivalence_inconsistent (INCONSISTENT). One line per hypothesis, what it means:
--   noKillingInnocents [moral premise]: killing an innocent is never permissible (IVF1, row A0004)
--   refusal [moral premise]: withdrawing treatment at the patient's request is permissible (A0120)
--   equivalence [moral premise]: if letting a patient die at request is permissible, so is killing the same patient at request in the same circumstances (Rachels 1975, F0153)
--   withdraws [fact]: the act withdraws treatment
--   requested [fact]: the patient requests it
--   counterpart [case premise]: euthanasia is the killing counterpart of that withdrawal (the same patient, the circumstances otherwise alike, as in Rachels 1975, F0153)
--   vaeKills [fact]: euthanasia kills an innocent
/-- A0123 (INCONSISTENT) Equivalence + refusal + ban, by `IVF1_ivf_with_discarding`. -/
theorem EL5_equivalence_inconsistent (withdrawal vae : Act)
    (KillsAnInnocent WithdrawsTreatment Requested Permissible : Act -> Prop)
    (Counterpart : Act -> Act -> Prop)
    (noKillingInnocents : forall b, KillsAnInnocent b -> Not (Permissible b))
    (refusal : forall a, WithdrawsTreatment a -> Requested a -> Permissible a)
    (equivalence : forall a b, Counterpart a b -> Permissible a -> Permissible b)
    (withdraws : WithdrawsTreatment withdrawal) (requested : Requested withdrawal)
    (counterpart : Counterpart withdrawal vae)
    (vaeKills : KillsAnInnocent vae) :
    False :=
  Phase2Remaining.IVF1_ivf_with_discarding KillsAnInnocent Permissible vae noKillingInnocents
    vaeKills (equivalence withdrawal vae counterpart (refusal withdrawal withdraws requested))

-- EL5_will_die_anyway_link (INCONSISTENT). One line per hypothesis, what it means:
--   principle [moral premise]: a being that will die soon anyway may be killed (lethal-anomaly argument, abortion domain)
--   terminal [fact]: the patient will die soon anyway
--   forbidden [moral premise]: a terminally ill patient may not be killed by another
/-- A0123 (INCONSISTENT) The abortion argument LA1 applied to a terminal patient. -/
theorem EL5_will_die_anyway_link (killTerminalPatient : Act)
    (WillDieSoonAnyway MayBeKilled : Act -> Prop)
    (principle : forall b, WillDieSoonAnyway b -> MayBeKilled b)
    (terminal : WillDieSoonAnyway killTerminalPatient)
    (forbidden : Not (MayBeKilled killTerminalPatient)) :
    False :=
  Phase2Remaining.LA1_will_die_anyway WillDieSoonAnyway MayBeKilled killTerminalPatient
    principle terminal forbidden

end General

-- EL5_two_domain_model (CONSISTENT): T2 in the form of B2 (A0013's own premises TR1, KS3, V4
-- are not modelled), ensuring death is killing (ME1), the qualified norm DR8, the refusal
-- permission (A0120), both clauses of double effect (A0121); withdrawal of support, withdrawal
-- of treatment and sedation permitted; feticide, euthanasia and assisted suicide not; withdrawal
-- of treatment and euthanasia are counterparts, and the equivalence fails for that pair.
/-- A0123 (CONSISTENT) One premise set over both domains. -/
theorem EL5_two_domain_model :
    let WithdrawsSupport := fun (c : Case) => c = Case.abortionWithdrawal
    let WithdrawsTreatment := fun (c : Case) => c = Case.treatmentWithdrawal
    let Consent := fun (c : Case) => c = Case.abortionWithdrawal \/ c = Case.treatmentWithdrawal
      \/ c = Case.vae \/ c = Case.assistedSuicide
    let EnsuresDeath := fun (c : Case) => c = Case.feticide \/ c = Case.vae
      \/ c = Case.assistedSuicide
    let KillsAnInnocent := fun (c : Case) => c = Case.feticide \/ c = Case.vae
      \/ c = Case.assistedSuicide
    let NecessaryToSaveALife := fun (_ : Case) => False
    let GoodOrIndifferent := fun (c : Case) => c = Case.sedation
    let BadEffectIntended := fun (c : Case) => c = Case.vae \/ c = Case.assistedSuicide
    let IntendedAsMeans := fun (c : Case) => c = Case.vae \/ c = Case.assistedSuicide
    let Proportionate := fun (c : Case) => c = Case.sedation
    let Permissible := fun (c : Case) => c = Case.abortionWithdrawal
      \/ c = Case.treatmentWithdrawal \/ c = Case.sedation
    let Counterpart := fun (a b : Case) => a = Case.treatmentWithdrawal /\ b = Case.vae
    (forall a, WithdrawsSupport a -> Consent a -> Permissible a) /\
    (forall b, EnsuresDeath b -> KillsAnInnocent b) /\
    (forall b, KillsAnInnocent b -> Not (NecessaryToSaveALife b) -> Not (Permissible b)) /\
    (forall a, WithdrawsTreatment a -> Consent a -> Permissible a) /\
    (forall a, IntendedAsMeans a -> Not (Permissible a)) /\
    (forall a, GoodOrIndifferent a -> Not (BadEffectIntended a) -> Not (IntendedAsMeans a) ->
      Proportionate a -> Permissible a) /\
    Permissible Case.abortionWithdrawal /\ Not (Permissible Case.feticide) /\
    Permissible Case.treatmentWithdrawal /\ Permissible Case.sedation /\
    Not (Permissible Case.vae) /\ Not (Permissible Case.assistedSuicide) /\
    Counterpart Case.treatmentWithdrawal Case.vae /\
    Not (forall a b, Counterpart a b -> Permissible a -> Permissible b) := by
  dsimp only
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ ?equivalenceFails))))))))))))
  case equivalenceFails =>
    intro h
    have hv := h Case.treatmentWithdrawal Case.vae (And.intro rfl rfl) (Or.inr (Or.inl rfl))
    revert hv
    decide
  all_goals first | (intro a; cases a <;> decide) | decide

end EndOfLife

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Phase2Remaining.LA1_will_die_anyway
#print axioms Phase2Remaining.IVF1_ivf_with_discarding
#print axioms EndOfLife.EL5_equivalence_inconsistent
#print axioms EndOfLife.EL5_will_die_anyway_link
#print axioms EndOfLife.EL5_two_domain_model
