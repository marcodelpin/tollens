/-
  PHASE 2 - Thomson's violinist, a reply ("two wrongs do not cancel,
  they add up"), harm accounting and killing versus letting die.
  Lean 4, core only.
-/

namespace Phase2Thomson

variable {Act : Type}

/- ============ the reply, first form ============ -/

/-- TW1 (INVALID) "A wrong was done first (the rape), so a second act is
    permissible": a prior wrong licenses nothing. The theorem shows the inference fails.
    NOTE: Thomson does not argue this way: she claims disconnecting is permissible
    IN ITSELF (no one may use your body without your consent), not because of the
    rape. So TW1 refutes a weaker argument than hers. -/
theorem TW1_a_prior_wrong_licenses_nothing :
    Not (forall (Act : Type) (Wrong Permissible : Act -> Prop) (first second : Act),
      Wrong first -> Permissible second) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () () trivial

/-- TW2 (VALID) Two harms add up: the second does not cancel the first, the total is
    larger. Needs the second act to BE a harm (premise `secondHarms`). -/
theorem TW2_harms_add_up
    (harmFirst harmSecond total : Nat)
    (adds : total = harmFirst + harmSecond)
    (secondHarms : 0 < harmSecond) :
    harmFirst < total := by
  omega

/- ============ the reply, strongest form ============ -/

/-- TW3 (VALID) The strongest form of the reply: the pregnancy is an ongoing burden,
    and ending it does relieve a harm; but the harm CAUSED (the death of an innocent)
    is greater than the harm AVOIDED (the rest of the pregnancy). With the rule "do
    not cause a greater harm to avoid a lesser one", abortion is not permissible. -/
theorem TW3_greater_harm_to_avoid_a_lesser_one
    (harmCaused harmAvoided : Act -> Nat) (Permissible : Act -> Prop) (abortion : Act)
    (rule : forall a, harmAvoided a < harmCaused a -> Not (Permissible a))
    (deathOutweighs : harmAvoided abortion < harmCaused abortion) :
    Not (Permissible abortion) :=
  rule abortion deathOutweighs

/-- TW4 (INCONSISTENT) Thomson's reply to TW3: the same rule condemns refusing to
    donate a kidney to someone who will die without it (the death caused outweighs
    the kidney kept), and almost everyone, the law included, holds that refusal
    permissible. Whoever holds TW3's rule as stated must drop one of the two. The
    usual way out is KL below: refusing is LETTING die, abortion may be KILLING. -/
theorem TW4_harm_rule_vs_kidney_refusal
    (harmCaused harmAvoided : Act -> Nat) (Permissible : Act -> Prop) (refuseKidney : Act)
    (rule : forall a, harmAvoided a < harmCaused a -> Not (Permissible a))
    (deathOutweighs : harmAvoided refuseKidney < harmCaused refuseKidney)
    (refusalIsPermissible : Permissible refuseKidney) :
    False :=
  rule refuseKidney deathOutweighs refusalIsPermissible

/- ============ the responsibility principle (Abortion.C5) ============ -/

/-- TR1 (VALID) Rape: no consent to the act, hence no responsibility for the
    dependence. With Thomson's principle, disconnecting is permissible. This is the
    case most pro-life authors concede (Abortion.repairedPositionModel). -/
theorem TR1_rape_case
    (ConsentedToTheAct ResponsibleForDependence Withdraws Permissible : Act -> Prop) (a : Act)
    (noConsentNoResponsibility : forall b, Not (ConsentedToTheAct b) -> Not (ResponsibleForDependence b))
    (thomson : forall b, Withdraws b -> Not (ResponsibleForDependence b) -> Permissible b)
    (rape : Not (ConsentedToTheAct a)) (withdraws : Withdraws a) :
    Permissible a :=
  thomson a withdraws (noConsentNoResponsibility a rape)

/-- TR2 (VALID) Consensual act: if consenting to an act whose foreseeable consequence
    is the dependence makes one responsible for it (the responsibility principle),
    withdrawing is not permissible. The contested premise is `foreseeable`: Thomson's
    "open window" and "people-seeds" analogies deny it, her critics affirm it
    (conception is the natural consequence of the act, not an intrusion from outside). -/
theorem TR2_consensual_case
    (ConsentedToTheAct ResponsibleForDependence Withdraws Permissible : Act -> Prop) (a : Act)
    (foreseeable : forall b, ConsentedToTheAct b -> ResponsibleForDependence b)
    (responsibility : forall b, Withdraws b -> ResponsibleForDependence b -> Not (Permissible b))
    (consented : ConsentedToTheAct a) (withdraws : Withdraws a) :
    Not (Permissible a) :=
  responsibility a withdraws (foreseeable a consented)

/- ============ killing versus letting die ============ -/

/-- KL1 (VALID) Even granting Thomson's right to refuse support: if an abortion
    KILLS rather than merely withdraws support, the right to refuse does not cover
    it, and killing an innocent is not permissible. -/
theorem KL1_if_it_kills
    (Kills InnocentVictim Permissible : Act -> Prop) (abortion : Act)
    (noKillingInnocents : forall a, Kills a -> InnocentVictim a -> Not (Permissible a))
    (kills : Kills abortion) (innocent : InnocentVictim abortion) :
    Not (Permissible abortion) :=
  noKillingInnocents abortion kills innocent

/-- KL2 (VALID) If an abortion only withdraws support (the being dies of its own
    dependence, as the violinist does), Thomson's right to refuse covers it. -/
theorem KL2_if_it_merely_withdraws
    (MerelyWithdraws Consent Permissible : Act -> Prop) (abortion : Act)
    (rightToRefuse : forall a, MerelyWithdraws a -> Consent a -> Permissible a)
    (withdraws : MerelyWithdraws abortion) (consent : Consent abortion) :
    Permissible abortion :=
  rightToRefuse abortion withdraws consent

/-- KL3 (INCONSISTENT) Both principles together, applied to one act classified both
    ways. So the question "does this abortion kill or let die?" decides between KL1
    and KL2, and it is a FACTUAL question about each method: back to phase 1. -/
theorem KL3_the_method_decides
    (Kills MerelyWithdraws InnocentVictim Consent Permissible : Act -> Prop) (abortion : Act)
    (noKillingInnocents : forall a, Kills a -> InnocentVictim a -> Not (Permissible a))
    (rightToRefuse : forall a, MerelyWithdraws a -> Consent a -> Permissible a)
    (kills : Kills abortion) (innocent : InnocentVictim abortion)
    (withdraws : MerelyWithdraws abortion) (consent : Consent abortion) :
    False :=
  noKillingInnocents abortion kills innocent (rightToRefuse abortion withdraws consent)

/- ============ the stolen kidney ============ -/

/-- KS1 (VALID) My kidney was taken WITHOUT my consent and transplanted into someone
    who needed it and took no part in the theft. Taking it back would kill that
    innocent. With "no one may kill an innocent to undo a wrong the innocent did not
    commit", taking it back is not permissible. -/
theorem KS1_stolen_kidney_is_not_taken_back
    (KillsAnInnocent Permissible : Act -> Prop) (reclaimKidney : Act)
    (noKillingInnocents : forall a, KillsAnInnocent a -> Not (Permissible a))
    (reclaimKills : KillsAnInnocent reclaimKidney) :
    Not (Permissible reclaimKidney) :=
  noKillingInnocents reclaimKidney reclaimKills

/-- KS2 (VALID) The application: pregnancy after rape is the same shape
    (a wrong done to the woman, an innocent who did not commit it). IF ending the
    pregnancy kills that innocent, the same principle forbids it. -/
theorem KS2_same_shape_after_rape
    (KillsAnInnocent Permissible : Act -> Prop) (abortionAfterRape : Act)
    (noKillingInnocents : forall a, KillsAnInnocent a -> Not (Permissible a))
    (killsTheInnocent : KillsAnInnocent abortionAfterRape) :
    Not (Permissible abortionAfterRape) :=
  noKillingInnocents abortionAfterRape killsTheInnocent

/-- KS3 Thomson's reply, shown CONSISTENT by a model: she can ACCEPT the kidney
    verdict and still allow disconnecting the violinist. The difference she draws:
    the kidney is now part of the other's body, and taking it back invades THEIR body
    and kills; disconnecting ends an ONGOING use of MY body and, on her reading, lets
    the other die rather than kills. So KS1 does not refute her by itself: it moves
    the question back to Thomson.KL - does this act kill, or end a use of my body? -/
structure KidneyAndViolinist (Act : Type) where
  reclaimKidney : Act
  disconnect : Act
  KillsAnInnocent : Act -> Prop
  EndsUseOfOwnBody : Act -> Prop
  Permissible : Act -> Prop
  noKillingInnocents : forall a, KillsAnInnocent a -> Not (Permissible a)
  thomson : forall a, EndsUseOfOwnBody a -> Not (KillsAnInnocent a) -> Permissible a
  reclaimKills : KillsAnInnocent reclaimKidney
  disconnectEndsUse : EndsUseOfOwnBody disconnect
  disconnectLetsDieRatherThanKills : Not (KillsAnInnocent disconnect)
  reclaimForbidden : Not (Permissible reclaimKidney)
  disconnectAllowed : Permissible disconnect

/-- The model: `true` = take the kidney back, `false` = disconnect. -/
def KS3_thomson_accepts_the_kidney_verdict : KidneyAndViolinist Bool where
  reclaimKidney := true
  disconnect := false
  KillsAnInnocent := fun a => a = true
  EndsUseOfOwnBody := fun a => a = false
  Permissible := fun a => a = false
  noKillingInnocents := by
    intro a h1 h2
    cases a with
    | false => cases h1
    | true => cases h2
  thomson := by
    intro a h1 _
    exact h1
  reclaimKills := rfl
  disconnectEndsUse := rfl
  disconnectLetsDieRatherThanKills := by intro h; cases h
  reclaimForbidden := by intro h; cases h
  disconnectAllowed := rfl

/- ============ started vs already there ============ -/

/-- SK1 (VALID) Forcing a woman to BECOME pregnant because a birth is a greater good
    is the forced kidney donation: with the parity premise and "forced donation is
    not permissible", it is not permissible either. (No side in the debate holds the
    opposite.) -/
theorem SK1_forcing_a_pregnancy_to_start
    (ForcedBodilyGift Permissible : Act -> Prop) (forcePregnancy : Act)
    (noForcedGifts : forall a, ForcedBodilyGift a -> Not (Permissible a))
    (parity : ForcedBodilyGift forcePregnancy) :
    Not (Permissible forcePregnancy) :=
  noForcedGifts forcePregnancy parity

/-- SK2 (VALID) The argument: after a rape the "transfer" has already
    happened, as with the kidney already in the recipient; undoing a completed
    transfer kills an innocent, so it is not permissible. -/
theorem SK2_completed_transfer_is_not_undone
    (CompletedTransfer UndoingKillsAnInnocent Permissible : Act -> Prop) (endPregnancy : Act)
    (rule : forall a, CompletedTransfer a -> UndoingKillsAnInnocent a -> Not (Permissible a))
    (completed : CompletedTransfer endPregnancy) (kills : UndoingKillsAnInnocent endPregnancy) :
    Not (Permissible endPregnancy) :=
  rule endPregnancy completed kills

/-- SK3 (VALID) The biological premise that decides SK2: a completed transfer needs
    nothing more from the donor (after the transplant, the donor gives nothing),
    while a pregnancy needs the woman's body every day for months (oxygen, nutrients,
    circulation, physical risk). Then a pregnancy is NOT a completed transfer. That is
    all the theorem concludes. Using it against SK2's premise `completed` needs a further
    premise, not stated here, that SK2's act `endPregnancy` is this `pregnancy`. It says
    nothing about the violinist, and it does not compare a pregnancy with any other
    case. -/
theorem SK3_pregnancy_is_not_a_completed_transfer
    (CompletedTransfer NeedsTheGiverEveryDay : Act -> Prop) (pregnancy : Act)
    (completedNeedsNothing : forall a, CompletedTransfer a -> Not (NeedsTheGiverEveryDay a))
    (biology : NeedsTheGiverEveryDay pregnancy) :
    Not (CompletedTransfer pregnancy) :=
  fun h => completedNeedsNothing pregnancy h biology

/-- SK4 (VALID) Where the intuition still bites: a BORN child conceived in
    a rape also needs its parent every day (feeding, care), and no one holds that the
    parent may kill it. If ongoing need never licenses killing an innocent, ending
    the pregnancy by killing is forbidden too. Thomson's reply is that bodily support
    differs from care (care can be handed over, by adoption; a pregnancy cannot):
    whether that difference matters morally is the open premise. -/
theorem SK4_ongoing_need_does_not_license_killing
    (OngoingNeed KillsAnInnocent Permissible : Act -> Prop) (endPregnancyByKilling : Act)
    (rule : forall a, OngoingNeed a -> KillsAnInnocent a -> Not (Permissible a))
    (need : OngoingNeed endPregnancyByKilling) (kills : KillsAnInnocent endPregnancyByKilling) :
    Not (Permissible endPregnancyByKilling) :=
  rule endPregnancyByKilling need kills

/- ============ consensual sex with contraception ============ -/

/-- CR1 (VALID) The premise: contraception is not fully reliable and
    everyone knows it; acting with that knowledge is accepting the residual risk, and
    who accepts a risk is responsible for its outcome. -/
theorem CR1_accepting_a_known_risk
    (KnowsResidualRisk ActsAnyway ResponsibleForOutcome : Act -> Prop) (sex : Act)
    (rule : forall a, KnowsResidualRisk a -> ActsAnyway a -> ResponsibleForOutcome a)
    (knows : KnowsResidualRisk sex) (acts : ActsAnyway sex) :
    ResponsibleForOutcome sex :=
  rule sex knows acts

/-- CR2 (INCONSISTENT) Stated BROADLY - "who accepted a risk may not remedy its
    outcome" - it proves too much: a driver accepts the known risk of an accident and
    may still have his own injuries treated. -/
theorem CR2_broad_form_proves_too_much
    (AcceptedTheRisk RemediesOutcome Permissible : Act -> Prop) (treatInjuries : Act)
    (broad : forall a, AcceptedTheRisk a -> RemediesOutcome a -> Not (Permissible a))
    (accepted : AcceptedTheRisk treatInjuries) (remedy : RemediesOutcome treatInjuries)
    (treatmentIsPermissible : Permissible treatInjuries) :
    False :=
  broad treatInjuries accepted remedy treatmentIsPermissible

/-- CR3 (VALID) The NARROW form, which is the actual claim ("creating a
    harm to remedy a choice"): who, by a freely accepted risk, put an innocent in
    need may not remedy it by killing that innocent. The driver's treatment kills no
    one, so CR2 does not touch it; an abortion that kills falls under it. -/
theorem CR3_narrow_form
    (AcceptedTheRisk PutAnInnocentInNeed KillsThatInnocent Permissible : Act -> Prop)
    (abortion : Act)
    (narrow : forall a, AcceptedTheRisk a -> PutAnInnocentInNeed a -> KillsThatInnocent a ->
      Not (Permissible a))
    (accepted : AcceptedTheRisk abortion) (need : PutAnInnocentInNeed abortion)
    (kills : KillsThatInnocent abortion) :
    Not (Permissible abortion) :=
  narrow abortion accepted need kills

/-- CR4 (INVALID) Thomson's burglar: "I may expel an intruder who came in through a
    window I left open, so I may expel the fetus". The burglar is CULPABLE; the fetus
    is innocent and did not come in, it was brought into being by the act itself.
    From "culpable intruders may be expelled" nothing follows for an innocent:
    countermodel. -/
theorem CR4_burglar_analogy_invalid :
    Not (forall (Being : Type) (Culpable MayExpel : Being -> Prop) (fetus : Being),
      (forall x, Culpable x -> MayExpel x) -> MayExpel fetus) := by
  intro h
  exact h Unit (fun _ => False) (fun _ => False) () (fun _ hc => hc)

/-- CR5 (INCONSISTENT) What is left of the dispute: Thomson's "people-seeds" (an
    innocent seed takes root despite the window screens) rests on "reasonable
    precautions remove responsibility"; CR1 says "a known residual risk
    accepted keeps it". On a couple using contraception both cannot hold: ONE of the
    two premises has to go, and that choice is the open moral premise. -/
theorem CR5_precautions_vs_accepted_risk
    (TookPrecautions AcceptedResidualRisk Responsible : Act -> Prop) (sex : Act)
    (thomson : forall a, TookPrecautions a -> Not (Responsible a))
    (acceptedRisk : forall a, AcceptedResidualRisk a -> Responsible a)
    (precautions : TookPrecautions sex) (residual : AcceptedResidualRisk sex) :
    False :=
  thomson sex precautions (acceptedRisk sex residual)

/- ============ civil liability as a consistency test ============ -/

/-- CL1 (INCONSISTENT) The consistency argument: whoever holds that a
    PRUDENT driver who still hits someone is liable cannot also hold, universally,
    "whoever took precautions is not responsible" (Thomson's people-seeds premise).
    This is logic, not taste: the two premises contradict on the driver. -/
theorem CL1_prudent_driver_vs_precautions_principle
    (TookPrecautions Responsible : Act -> Prop) (prudentDriverHitsSomeone : Act)
    (thomson : forall a, TookPrecautions a -> Not (Responsible a))
    (prudent : TookPrecautions prudentDriverHitsSomeone)
    (driverLiable : Responsible prudentDriverHitsSomeone) :
    False :=
  thomson prudentDriverHitsSomeone prudent driverLiable

/-- CL2 (VALID) But the Italian law on road traffic is NOT the accepted-risk principle.
    Art. 2054 c.c.: the driver pays "se non prova di aver fatto tutto il possibile per
    evitare il danno" - presumed fault, escaped by proof of every possible precaution
    (Cass. ord. 4130/2017: not strict liability). Under THAT rule, if using
    contraception counts as "everything possible" within the activity (as driving
    carefully does: the law does not demand that one stop driving), the analogy gives
    Thomson's verdict. Strict-liability rules (art. 2052, animals: only "caso
    fortuito" frees the owner) would give the accepted-risk principle. So the law contains both
    principles, and which domain pregnancy resembles is the open premise. -/
theorem CL2_art_2054_exempts_who_did_everything_possible
    (DidEverythingPossible Liable : Act -> Prop) (a : Act)
    (art2054 : forall b, DidEverythingPossible b -> Not (Liable b))
    (everything : DidEverythingPossible a) :
    Not (Liable a) :=
  art2054 a everything

/-- CL3 (VALID) Where liability does NOT matter: a driver found not liable may still
    not kill the injured pedestrian to be rid of him. The ban on killing an innocent
    does not depend on being responsible for the innocent's need. So responsibility
    decides only whether one must PROVIDE bodily support (Thomson's "withdrawing");
    for an abortion that KILLS (KL1) it is not needed at all. -/
theorem CL3_not_liable_still_may_not_kill
    (Liable KillsAnInnocent Permissible : Act -> Prop) (killThePedestrian : Act)
    (noKillingInnocents : forall a, KillsAnInnocent a -> Not (Permissible a))
    (notLiable : Not (Liable killThePedestrian))
    (kills : KillsAnInnocent killThePedestrian) :
    Not (Permissible killThePedestrian) :=
  noKillingInnocents killThePedestrian kills

end Phase2Thomson
