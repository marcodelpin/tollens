/-
  PHASE 2 - a right to abortion, or at most an unavoidable evil not punished?
  Lean 4, core only.

  Thesis examined: abortion can never be a RIGHT; at most, in some
  cases, an unavoidable evil that is not punished.
  Distinctions used: an EXCUSE removes punishment and leaves the act wrong; a
  JUSTIFICATION makes the act permissible; a (moral) RIGHT to do X entails that X is
  permissible. A LEGAL right (a claim that the state must not interfere) is a
  further notion, see DR5-DR6.
-/

namespace Phase2Rights

variable {Act : Type}

/-- DR1 (VALID) A moral right to do something entails that doing it is permissible;
    so what is not permissible is not a moral right. -/
theorem DR1_no_right_without_permissibility
    (MoralRight Permissible : Act -> Prop) (a : Act)
    (rightImpliesPermissible : forall b, MoralRight b -> Permissible b)
    (notPermissible : Not (Permissible a)) :
    Not (MoralRight a) :=
  fun h => notPermissible (rightImpliesPermissible a h)

/-- DR2 (VALID) The full chain, from phase 1 to the thesis: the fetus is a human
    being and innocent (phase 1), the abortion kills it (Thomson.KL1: a premise to
    check method by method), killing an innocent human being is never permissible
    (the moral premise of A1). Then there is no moral right to that abortion. -/
theorem DR2_from_phase_one_to_no_right
    (KillsAnInnocentHumanBeing MoralRight Permissible : Act -> Prop) (abortion : Act)
    (noKillingInnocents : forall b, KillsAnInnocentHumanBeing b -> Not (Permissible b))
    (rightImpliesPermissible : forall b, MoralRight b -> Permissible b)
    (kills : KillsAnInnocentHumanBeing abortion) :
    Not (MoralRight abortion) :=
  DR1_no_right_without_permissibility MoralRight Permissible abortion
    rightImpliesPermissible (noKillingInnocents abortion kills)

/-- DR3 (CONSISTENT, model) "Wrong but not punished" is a coherent position: an act
    can be not permissible and not punishable at once (an excuse). -/
structure ExcusedButWrong (Act : Type) where
  act : Act
  Permissible : Act -> Prop
  Punishable : Act -> Prop
  wrong : Not (Permissible act)
  notPunished : Not (Punishable act)

def DR3_excuse_model : ExcusedButWrong Unit where
  act := ()
  Permissible := fun _ => False
  Punishable := fun _ => False
  wrong := fun h => h
  notPunished := fun h => h

/-- DR4 (INVALID) "Not punishable, so it is a right": countermodel = DR3. -/
theorem DR4_not_punishable_is_not_a_right :
    Not (forall (Act : Type) (Punishable MoralRight : Act -> Prop) (a : Act),
      Not (Punishable a) -> MoralRight a) := by
  intro h
  exact h Unit (fun _ => False) (fun _ => False) () (fun x => x)

/-- DR5 (INVALID) "It is a LEGAL right, so it is morally permissible." Law does protect
    some wrong acts (free speech covers many lies: a "right to do wrong"). So the step
    from DR2 (no MORAL right) to "no LEGAL right" needs a further premise: DR6. -/
theorem DR5_legal_right_does_not_imply_permissible :
    Not (forall (Act : Type) (LegalRight Permissible : Act -> Prop) (a : Act),
      LegalRight a -> Permissible a) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial

/-- DR6 (INCONSISTENT) The further premise that closes the legal side: the state has a
    duty to protect every innocent human life from being killed (it must intervene),
    while a legal right to kill would bind it NOT to intervene. Both on one act:
    contradiction. With this premise, the thesis holds for legal rights too. -/
theorem DR6_state_duty_vs_legal_right_to_kill
    (StateMustIntervene StateMustNotIntervene : Act -> Prop) (abortion : Act)
    (protectLife : StateMustIntervene abortion)
    (legalRight : StateMustNotIntervene abortion)
    (exclusive : forall b, StateMustIntervene b -> StateMustNotIntervene b -> False) :
    False :=
  exclusive abortion protectLife legalRight

/-- DR7 (INCONSISTENT) "In NO case" clashes with the premise
    ("killing in self-defence is a fully justified homicide") when the
    pregnancy threatens the woman's life and that case is counted as self-defence.
    One of three must go: "in no case" (say: no case WITHOUT a threat to her life),
    or self-defence as justification, or counting this as self-defence (the fetus is
    an innocent threat, not an aggressor: whether self-defence covers innocent
    threats is debated). -/
theorem DR7_in_no_case_vs_self_defence
    (SelfDefence Permissible : Act -> Prop) (lifeSavingAbortion : Act)
    (inNoCase : Not (Permissible lifeSavingAbortion))
    (selfDefenceJustified : forall b, SelfDefence b -> Permissible b)
    (countsAsSelfDefence : SelfDefence lifeSavingAbortion) :
    False :=
  inNoCase (selfDefenceJustified lifeSavingAbortion countsAsSelfDefence)

/-- DR8 (VALID) An answer to DR7: when the pregnancy threatens
    the woman's life, her right to life prevails. So the absolute norm of DR2 is
    QUALIFIED: killing an innocent is never permissible UNLESS it is necessary to save
    a life. Under the qualified norm, an abortion that is not necessary to save a life
    is not permissible, hence not a moral right (DR1). -/
theorem DR8_qualified_norm_no_right_outside_necessity
    (KillsAnInnocent NecessaryToSaveALife MoralRight Permissible : Act -> Prop) (abortion : Act)
    (qualifiedNorm : forall b, KillsAnInnocent b -> Not (NecessaryToSaveALife b) ->
      Not (Permissible b))
    (rightImpliesPermissible : forall b, MoralRight b -> Permissible b)
    (kills : KillsAnInnocent abortion) (notNecessary : Not (NecessaryToSaveALife abortion)) :
    Not (MoralRight abortion) :=
  DR1_no_right_without_permissibility MoralRight Permissible abortion
    rightImpliesPermissible (qualifiedNorm abortion kills notNecessary)

/-- DR9 (CONSISTENT, model) The refined thesis as a whole: the life-saving abortion is
    permissible, the abortion without that necessity is not, and the qualified norm
    holds. In the life-saving case the right exercised is the woman's RIGHT TO LIFE;
    the abortion is its means, not a "right to abortion" of its own. -/
structure RefinedThesis (Act : Type) where
  lifeSaving : Act
  elective : Act
  KillsAnInnocent : Act -> Prop
  NecessaryToSaveALife : Act -> Prop
  Permissible : Act -> Prop
  qualifiedNorm : forall b, KillsAnInnocent b -> Not (NecessaryToSaveALife b) ->
    Not (Permissible b)
  bothKill : KillsAnInnocent lifeSaving /\ KillsAnInnocent elective
  lifeSavingIsNecessary : NecessaryToSaveALife lifeSaving
  electiveIsNot : Not (NecessaryToSaveALife elective)
  lifeSavingPermissible : Permissible lifeSaving
  electiveNotPermissible : Not (Permissible elective)

/-- The model: `true` = life-saving case, `false` = elective case. -/
def DR9_refined_thesis_model : RefinedThesis Bool where
  lifeSaving := true
  elective := false
  KillsAnInnocent := fun _ => True
  NecessaryToSaveALife := fun b => b = true
  Permissible := fun b => b = true
  qualifiedNorm := by
    intro b _ hn hp
    exact hn hp
  bothKill := And.intro trivial trivial
  lifeSavingIsNecessary := rfl
  electiveIsNot := by intro h; cases h
  lifeSavingPermissible := rfl
  electiveNotPermissible := by intro h; cases h

/- ============ the violinist under the neutral definitions ============ -/

/-- V1 (VALID) Under the neutral definition (homicide = causing the death of a human
    being), disconnecting from the violinist is a homicide, whatever its moral
    status: the death is caused, the violinist is a human being. -/
theorem V1_disconnecting_is_homicide
    (CausesDeathOfAHumanBeing Homicide : Act -> Prop) (disconnect : Act)
    (definition : forall b, CausesDeathOfAHumanBeing b -> Homicide b)
    (causes : CausesDeathOfAHumanBeing disconnect) :
    Homicide disconnect :=
  definition disconnect causes

/-- V2 (CONSISTENT, model) "A homicide that is justified" is coherent under that
    definition, as self-defence is. -/
structure JustifiedHomicide (Act : Type) where
  act : Act
  Homicide : Act -> Prop
  Permissible : Act -> Prop
  isHomicide : Homicide act
  isPermissible : Permissible act

def V2_justified_homicide_model : JustifiedHomicide Unit where
  act := ()
  Homicide := fun _ => True
  Permissible := fun _ => True
  isHomicide := trivial
  isPermissible := trivial

/-- V3 (INCONSISTENT) Suppose one says the disconnection is JUSTIFIED (not only
    unpunished), because the person never took on the situation, not even by an
    accepted risk. That contradicts the qualified norm of DR8, whose ONLY exception is
    the necessity to save a life: the disconnection kills an innocent and saves no
    life. Choose: (a) "excused" - wrong, not punished (DR3), and DR8 stands; or (b)
    "justified" - then DR8 needs a second exception, see V4. -/
theorem V3_justified_disconnection_vs_DR8
    (KillsAnInnocent NecessaryToSaveALife Permissible : Act -> Prop) (disconnect : Act)
    (qualifiedNorm : forall b, KillsAnInnocent b -> Not (NecessaryToSaveALife b) ->
      Not (Permissible b))
    (kills : KillsAnInnocent disconnect) (savesNoLife : Not (NecessaryToSaveALife disconnect))
    (justified : Permissible disconnect) :
    False :=
  qualifiedNorm disconnect kills savesNoLife justified

/-- V4 (VALID) Option (b) spelled out: a norm with a SECOND exception - who never
    voluntarily took on the situation (not even by an accepted risk) may withdraw
    their own bodily support. It covers the violinist, and by the same words the
    abortion after RAPE that only withdraws support (Thomson.KL2): permissible
    there, hence possibly a right in that case (DR1 no longer blocks it). Abortion
    after consensual sex stays excluded (Thomson.CR1: the risk was accepted). -/
theorem V4_second_exception_covers_rape_case
    (NeverTookItOn MerelyWithdrawsOwnSupport Permissible : Act -> Prop) (abortionAfterRape : Act)
    (secondException : forall b, NeverTookItOn b -> MerelyWithdrawsOwnSupport b -> Permissible b)
    (rape : NeverTookItOn abortionAfterRape)
    (withdraws : MerelyWithdrawsOwnSupport abortionAfterRape) :
    Permissible abortionAfterRape :=
  secondException abortionAfterRape rape withdraws

/- ============ the qualified-norm position ============ -/

/-- L1 The qualified-norm position takes option (a) for the violinist: disconnecting is wrong but
    excused from punishment - wrong, excused, not justified. Its act-level claims (not root capacity, which the
    model does not contain), shown CONSISTENT by a model, over three acts:
      lifeSaving       - abortion necessary to save the mother's life: permissible
      afterRape        - abortion after rape: not permissible, not punishable (excused)
      ordinary         - any other abortion: not permissible
    with the qualified norm of DR8 (only the necessity to save a life) and no moral
    right where there is no permissibility (DR1). V4's second exception is NOT adopted. -/
structure QualifiedNormPosition (Act : Type) where
  lifeSaving : Act
  afterRape : Act
  ordinary : Act
  KillsAnInnocent : Act -> Prop
  NecessaryToSaveALife : Act -> Prop
  Permissible : Act -> Prop
  Punishable : Act -> Prop
  MoralRight : Act -> Prop
  qualifiedNorm : forall b, KillsAnInnocent b -> Not (NecessaryToSaveALife b) ->
    Not (Permissible b)
  rightImpliesPermissible : forall b, MoralRight b -> Permissible b
  allKill : KillsAnInnocent lifeSaving /\ KillsAnInnocent afterRape /\ KillsAnInnocent ordinary
  onlyLifeSavingIsNecessary : NecessaryToSaveALife lifeSaving /\
    Not (NecessaryToSaveALife afterRape) /\ Not (NecessaryToSaveALife ordinary)
  lifeSavingPermissible : Permissible lifeSaving
  afterRapeExcused : Not (Permissible afterRape) /\ Not (Punishable afterRape)
  noRightAfterRape : Not (MoralRight afterRape)
  noRightOrdinary : Not (MoralRight ordinary)

inductive Three where
  | lifeSaving
  | afterRape
  | ordinary

def L1_qualified_norm_position_model : QualifiedNormPosition Three where
  lifeSaving := Three.lifeSaving
  afterRape := Three.afterRape
  ordinary := Three.ordinary
  KillsAnInnocent := fun _ => True
  NecessaryToSaveALife := fun b => match b with
    | Three.lifeSaving => True
    | _ => False
  Permissible := fun b => match b with
    | Three.lifeSaving => True
    | _ => False
  Punishable := fun b => match b with
    | Three.ordinary => True
    | _ => False
  MoralRight := fun _ => False
  qualifiedNorm := by
    intro b _ hn hp
    cases b with
    | lifeSaving => exact hn trivial
    | afterRape => exact hp
    | ordinary => exact hp
  rightImpliesPermissible := fun _ h => False.elim h
  allKill := And.intro trivial (And.intro trivial trivial)
  onlyLifeSavingIsNecessary := And.intro trivial (And.intro (fun h => h) (fun h => h))
  lifeSavingPermissible := trivial
  afterRapeExcused := And.intro (fun h => h) (fun h => h)
  noRightAfterRape := fun h => h
  noRightOrdinary := fun h => h

end Phase2Rights
