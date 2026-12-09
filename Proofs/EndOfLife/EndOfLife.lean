import Proofs.Abortion.Abortion
import Proofs.Abortion.Phase2Remaining

/-
  End of life - the premises of the abortion domain applied to four end-of-life questions:
  voluntary active euthanasia (A0119), withdrawing life-sustaining treatment at the patient's
  request (A0120), palliative sedation with a foreseen hastening of death (A0121), assisted
  suicide (A0122), and the consistency of one premise set across the two domains (A0123).

  REUSE. Where a premise of the abortion domain applies unchanged, the theorem here does not
  restate the argument: its proof APPLIES the abortion theorem (`Abortion.A1_substance`,
  `Abortion.A2_future_like_ours`, `Abortion.B2_thomson`, `Abortion.C1_rape_exception_inconsistent`,
  `Phase2Remaining.IVF1_ivf_with_discarding`, `Phase2Remaining.LA1_will_die_anyway`) to an
  end-of-life act. Those theorems are stated for any type of acts and beings; the act variable
  named `abortion` or `rapeCase` there is a bound name, here instantiated with the end-of-life
  act. Where a premise had to be restated, the doc comment of the theorem says why.

  As everywhere in this repository, a verdict says what FOLLOWS from which premises, never
  which premise is true. Moral claims are all-or-nothing (no degrees, no weighing).
-/

namespace EndOfLife

/-- The acts of the models below: two from the abortion domain (withdrawal of bodily support,
    feticide, as in A0013 and ME1) and four from end of life. Used only in the CONSISTENT
    theorems; every VALID or INCONSISTENT theorem is stated for any type of acts. -/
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

/-! ### A0119 - voluntary active euthanasia -/

/-- A0119 (VALID) The ban on killing an innocent person (premise P5 of the abortion domain, A1)
    applied to voluntary active euthanasia: the proof is `Abortion.A1_substance` itself, with
    the euthanasia act in place of the abortion. P1 is the universal premise of A1 (every human
    organism is a person); agreement that this patient is a person does not establish it. -/
theorem EL1_vae_ban_from_substance (victim : Act -> Being) (vae : Act)
    (HumanOrganism Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop)
    (P1 : forall x, HumanOrganism x -> Person x)
    (P2 : HumanOrganism (victim vae))
    (P3 : Innocent (victim vae))
    (P4 : Kills vae)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a)) :
    Not (Permissible vae) :=
  Abortion.A1_substance victim vae HumanOrganism Person Innocent Kills Permissible P1 P2 P3 P4 P5

/-- A0119 (VALID) The value-of-a-future premise (Marquis 1989, M1 of A2) applied to voluntary
    active euthanasia: the proof is `Abortion.A2_future_like_ours`. It needs M2, that the
    patient's future is valuable; that is the premise the other side denies (below). -/
theorem EL1_vae_ban_from_future (victim : Act -> Being) (vae : Act)
    (HasValuableFuture : Being -> Prop) (Kills Permissible : Act -> Prop)
    (M1 : forall a, Kills a -> HasValuableFuture (victim a) -> Not (Permissible a))
    (M2 : HasValuableFuture (victim vae))
    (M3 : Kills vae) :
    Not (Permissible vae) :=
  Abortion.A2_future_like_ours victim vae HasValuableFuture Kills Permissible M1 M2 M3

/-- A0119 (VALID) The other side: killing at the request of the one killed, whose future is
    not a good to them, is permissible. Restated, not imported: the consent premise of the
    abortion domain (Q3 of B1) requires that the one killed is NOT a person, and Thomson's (T2
    of B2) is the consent of the one who withdraws support; here the one killed is a person and
    the request is their own. -/
theorem EL1_vae_permitted_by_request (victim : Act -> Being) (vae : Act)
    (HasValuableFuture : Being -> Prop) (Kills Requested Permissible : Act -> Prop)
    (request : forall a, Kills a -> Requested a -> Not (HasValuableFuture (victim a)) ->
      Permissible a)
    (kills : Kills vae) (requested : Requested vae)
    (noGoodFuture : Not (HasValuableFuture (victim vae))) :
    Permissible vae :=
  request vae kills requested noGoodFuture

/-- A0119 (INCONSISTENT) The ban P5 with the verdict that the requested killing is permissible:
    the proof is `Abortion.C1_rape_exception_inconsistent`, the same shape as an absolute ban
    with a rape exception. A position that holds P5 without exception and permits voluntary
    euthanasia must drop one of the two. -/
theorem EL1_ban_vs_permission_inconsistent (victim : Act -> Being) (vae : Act)
    (Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (hP : Person (victim vae)) (hI : Innocent (victim vae)) (hK : Kills vae)
    (permitted : Permissible vae) :
    False :=
  Abortion.C1_rape_exception_inconsistent victim Person Innocent Kills Permissible vae P5 hP hI hK
    permitted

/-! ### A0120 - withdrawing life-sustaining treatment at the patient's request -/

/-- A0120 (VALID) A permission to withdraw treatment at the patient's request, in the form of
    Thomson's T2 (`Abortion.B2_thomson`, the proof used here): an act of withdrawal with the
    required consent is permissible. Same formula, another reading: "withdraws bodily support"
    is read as "withdraws treatment", and the consent is the patient's request. Whether a holder
    of T2 holds this reading too is not decided by logic. As in B2, personhood (T1) is unused. -/
theorem EL2_withdrawal_permitted (victim : Act -> Being) (withdrawal : Act)
    (Person : Being -> Prop) (WithdrawsTreatment Requested Permissible : Act -> Prop)
    (T1 : Person (victim withdrawal))
    (refusal : forall a, WithdrawsTreatment a -> Requested a -> Permissible a)
    (withdraws : WithdrawsTreatment withdrawal)
    (requested : Requested withdrawal) :
    Permissible withdrawal :=
  Abortion.B2_thomson victim withdrawal Person WithdrawsTreatment Requested Permissible T1
    refusal withdraws requested

/-- A0120 (INCONSISTENT) The categorical ban on killing innocents (`noKillingInnocents` of IVF1,
    abortion row A0004) + the refusal permission + the premise that withdrawing treatment at
    request KILLS an innocent: the proof is `Phase2Remaining.IVF1_ivf_with_discarding`. -/
theorem EL2_ban_refusal_killing_inconsistent (withdrawal : Act)
    (KillsAnInnocent WithdrawsTreatment Requested Permissible : Act -> Prop)
    (noKillingInnocents : forall b, KillsAnInnocent b -> Not (Permissible b))
    (refusal : forall a, WithdrawsTreatment a -> Requested a -> Permissible a)
    (withdrawalKills : KillsAnInnocent withdrawal)
    (withdraws : WithdrawsTreatment withdrawal) (requested : Requested withdrawal) :
    False :=
  Phase2Remaining.IVF1_ivf_with_discarding KillsAnInnocent Permissible withdrawal
    noKillingInnocents withdrawalKills (refusal withdrawal withdraws requested)

/-! ### A0121 - palliative sedation with a foreseen hastening of death -/

/-- A0121 (VALID) The side-effect clause of double effect, with four conditions modelled on the
    formulation reported in the SEP entry (Mangan); unlike his, they do not require that the good
    effect be intended, and the third says the bad effect is not intended as a means: an act that
    is good or indifferent in itself, whose bad effect is not intended (neither as an end nor
    otherwise), is not intended as the means of the good effect, and is outweighed
    (proportionality), is permissible. Restated, not imported: the
    abortion row DE1 states only the means clause, and `dde_side` of the trolley row A0074 is
    stated over the fixed trolley cases. -/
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

/-- A0121 (VALID) The means clause of double effect (`doubleEffect` of DE1, abortion row A0020)
    applied to voluntary euthanasia, with the premise that the death is the means by which the
    suffering ends. -/
theorem EL3_vae_forbidden_as_means (vae : Act)
    (IntendedAsMeans Permissible : Act -> Prop)
    (doubleEffect : forall a, IntendedAsMeans a -> Not (Permissible a))
    (deathIsMeans : IntendedAsMeans vae) :
    Not (Permissible vae) :=
  doubleEffect vae deathIsMeans

/-- A0121 (INCONSISTENT) The side-effect clause with a ban that covers every act that hastens
    the death of an innocent, foreseen or intended, given that the sedation hastens the death of an innocent: the
    proof is `Phase2Remaining.IVF1_ivf_with_discarding` with "hastens the death of an innocent"
    in place of "kills an innocent". -/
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

/-! ### A0122 - assisted suicide -/

/-- A0122 (VALID) Against: the ban P5 applied to the suicide, and a complicity premise (to
    assist an impermissible act is impermissible). In Lean `selfKilling` says only that the
    suicide is a killing (`Kills suicide`), of a victim who is a person and innocent; the
    statement has a victim function and no agent function, so that the victim is the agent is
    the reading of the page, not part of the theorem. -/
theorem EL4_assistance_forbidden (victim : Act -> Being) (suicide assistance : Act)
    (Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop)
    (Assists : Act -> Act -> Prop)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (selfKilling : Kills suicide) (hP : Person (victim suicide)) (hI : Innocent (victim suicide))
    (complicity : forall a b, Assists a b -> Not (Permissible b) -> Not (Permissible a))
    (assists : Assists assistance suicide) :
    Not (Permissible assistance) :=
  complicity assistance suicide assists (P5 suicide selfKilling hP hI)

/-- A0122 (VALID) For: a competent person's self-regarding choice is permissible, and to assist
    a permissible act at the request of the one who does it is permissible. Restated, not
    imported: no premise of the abortion domain speaks of an act whose agent and victim are the
    same person. -/
theorem EL4_assistance_permitted (suicide assistance : Act)
    (SelfRegardingChoice Requested Permissible : Act -> Prop) (Assists : Act -> Act -> Prop)
    (autonomy : forall b, SelfRegardingChoice b -> Permissible b)
    (assistPermitted : forall a b, Assists a b -> Requested a -> Permissible b -> Permissible a)
    (choice : SelfRegardingChoice suicide)
    (assists : Assists assistance suicide) (requested : Requested assistance) :
    Permissible assistance :=
  assistPermitted assistance suicide assists requested (autonomy suicide choice)

/-- A0122 (INCONSISTENT) P5 read as covering self-killing, with the autonomy premise on the
    suicide: the proof is `Abortion.C1_rape_exception_inconsistent` again (a ban with an
    exception that the ban does not allow). -/
theorem EL4_self_killing_ban_vs_autonomy_inconsistent (victim : Act -> Being) (suicide : Act)
    (Person Innocent : Being -> Prop) (Kills SelfRegardingChoice Permissible : Act -> Prop)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (selfKilling : Kills suicide) (hP : Person (victim suicide)) (hI : Innocent (victim suicide))
    (autonomy : forall b, SelfRegardingChoice b -> Permissible b)
    (choice : SelfRegardingChoice suicide) :
    False :=
  Abortion.C1_rape_exception_inconsistent victim Person Innocent Kills Permissible suicide P5 hP hI
    selfKilling (autonomy suicide choice)

/-! ### A0123 - one premise set across the two domains -/

/-- A0123 (INCONSISTENT) The equivalence of killing and letting die (Rachels 1975, read as a
    premise: if letting a patient die at their request is permissible, so is killing the same
    patient at their request in the same circumstances) + the refusal permission of A0120 + the
    categorical ban on killing innocents (IVF1, abortion row A0004) + "euthanasia kills an
    innocent" + the premise that this euthanasia is the counterpart of this withdrawal (the same
    patient, the circumstances otherwise alike, on which Rachels's comparison turns): the proof is
    `Phase2Remaining.IVF1_ivf_with_discarding`. With an empty counterpart relation the other
    premises are compatible. -/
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

/-- A0123 (INCONSISTENT) The link the abortion domain already has: "it will die anyway, so it may
    be killed" (the lethal-anomaly argument) with "a terminally ill patient may not be killed by
    another": the proof is `Phase2Remaining.LA1_will_die_anyway` itself, applied to the killing
    of a terminally ill patient on request. -/
theorem EL5_will_die_anyway_link (killTerminalPatient : Act)
    (WillDieSoonAnyway MayBeKilled : Act -> Prop)
    (principle : forall b, WillDieSoonAnyway b -> MayBeKilled b)
    (terminal : WillDieSoonAnyway killTerminalPatient)
    (forbidden : Not (MayBeKilled killTerminalPatient)) :
    False :=
  Phase2Remaining.LA1_will_die_anyway WillDieSoonAnyway MayBeKilled killTerminalPatient
    principle terminal forbidden

end General

/-- A0119 (CONSISTENT) The value-of-a-future premise M1 together with the request premise and
    a permitted euthanasia: a model in which the patient's future is not a good to them. M1
    forbids a killing only where the future is valuable, so on its own it does not forbid
    every voluntary euthanasia; the ban of `EL1_vae_ban_from_future` needs M2. -/
theorem EL1_future_account_model :
    let HasValuableFuture := fun (_ : Case) => False
    let Kills := fun (c : Case) => c = Case.vae
    let Requested := fun (c : Case) => c = Case.vae
    let Permissible := fun (c : Case) => c = Case.vae
    (forall a, Kills a -> HasValuableFuture a -> Not (Permissible a)) /\
    (forall a, Kills a -> Requested a -> Not (HasValuableFuture a) -> Permissible a) /\
    Kills Case.vae /\ Requested Case.vae /\ Permissible Case.vae := by
  dsimp only
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  all_goals first | (intro a; cases a <;> decide) | decide

/-- A0120 (CONSISTENT) The categorical ban on killing innocents + the refusal permission, when
    withdrawing treatment at request is NOT a killing (the doing/allowing distinction: it lets
    the patient die of the illness) and euthanasia is. In the model withdrawal is permitted and
    euthanasia forbidden. -/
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

/-- A0121 (CONSISTENT) Both clauses of double effect, with sedation (a good act, death foreseen,
    neither intended nor a means, proportionate) permitted and euthanasia (death intended, the
    means) forbidden. -/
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

/-- A0123 (CONSISTENT) One premise set over both domains: Thomson's T2 in the form of B2
    (withdrawal of support with consent is permissible; the rape-case position A0013 relies on
    it, but its own premises TR1, KS3 and V4 are not in the model), the limit ME1 (ensuring death
    is killing), the qualified norm DR8 (killing an innocent not necessary to save a life is not
    permissible), the refusal permission (A0120) and both clauses of double effect (A0121). In
    the model, withdrawal of bodily support, withdrawal of treatment and palliative sedation are
    permitted; feticide, euthanasia and assisted suicide are not. The model also makes the
    withdrawal of treatment and euthanasia counterparts (the same patient, the circumstances
    otherwise alike), and the equivalence of killing and letting die fails for that pair: a
    holder of these premises gives consistent verdicts in both domains by rejecting that
    equivalence. -/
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
