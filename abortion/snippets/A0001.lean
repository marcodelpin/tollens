/-
  A0001 (was L1) - Root capacity; killing an innocent only to save a life; after rape: wrong but excused
  Verdict: CONSISTENT for the act-level claims (norm, life-saving permission, rape case, no right
  where not permissible), shown by a model; root capacity is not in that model, so the verdict
  does not cover it (M5 and EQ4 are separate VALID steps)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0001.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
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

-- DR8_qualified_norm_no_right_outside_necessity (VALID). One line per hypothesis, what it means:
--   qualifiedNorm [moral premise]: killing an innocent is not permissible unless necessary to save a life
--   rightImpliesPermissible [definition]: a moral right entails permissibility
--   kills [fact]: the abortion kills an innocent
--   notNecessary [fact]: this abortion is not necessary to save a life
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

-- L1_qualified_norm_position_model (MODEL). One line per field, what it means:
--   qualifiedNorm [moral premise]: killing an innocent is never permissible unless it is necessary to save a life
--   rightImpliesPermissible [definition]: a moral right to do X entails that X is permissible
--   allKill [fact]: all three abortions kill an innocent (factual premise about the method)
--   onlyLifeSavingIsNecessary [fact]: only the life-saving abortion is necessary to save a life
--   lifeSavingPermissible [moral premise]: the life-saving abortion is permissible
--   afterRapeExcused [moral premise]: abortion after rape is not permissible and not punishable (an excuse)
--   noRightAfterRape [moral premise]: there is no moral right to abortion after rape
--   noRightOrdinary [moral premise]: there is no moral right to an ordinary abortion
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

namespace Phase2Criteria

variable {Being : Type}

-- M5_root_capacity_protects_every_marginal_case (VALID). One line per hypothesis, what it means:
--   kind [moral premise]: every human organism has the root capacity for P (rooted in its kind)
--   rule [moral premise]: whoever has the root capacity for P has the right to life
--   organism [fact]: x is a human organism
/-- M5 (VALID) Root-capacity view (the pro-life reply): what counts is the capacity
    for P rooted in the kind of being, which every human organism has from its
    beginning, asleep, sedated, newborn or ill. It passes objection (1): every
    marginal case is a human organism, so it is protected. And by Definitions.C3 its
    boundary is fertilization, an event: it passes objection (2) too. -/
theorem M5_root_capacity_protects_every_marginal_case
    (HumanOrganism RootCapacityForP RightToLife : Being -> Prop) (x : Being)
    (kind : forall y, HumanOrganism y -> RootCapacityForP y)
    (rule : forall y, RootCapacityForP y -> RightToLife y)
    (organism : HumanOrganism x) :
    RightToLife x :=
  rule x (kind x organism)

end Phase2Criteria

namespace Phase2Equality

variable {Being : Type}

-- EQ4_equality_for_every_human_being_protects_the_embryo (VALID). One line per hypothesis, what it means:
--   equality [moral premise]: every human being has the right to life
--   phaseOne [fact]: the embryo is a human being (phase 1: Phase1Errors.P1)
/-- EQ4 (VALID) A position that closes that gap: equality promised to every
    HUMAN BEING, with phase 1 (the embryo is a living human being, Phase1Errors.P1),
    protects the embryo, and no definition of Person can take it out. -/
theorem EQ4_equality_for_every_human_being_protects_the_embryo
    (HumanBeing RightToLife : Being -> Prop) (embryo : Being)
    (equality : forall x, HumanBeing x -> RightToLife x)
    (phaseOne : HumanBeing embryo) :
    RightToLife embryo :=
  equality embryo phaseOne

end Phase2Equality

namespace Phase2Remaining

variable {Act : Type}

-- ME1_feticide_is_outside_thomson (VALID). One line per hypothesis, what it means:
--   ensuringDeathIsKilling [moral premise]: an act that ensures death kills an innocent
--   qualifiedNorm [moral premise]: killing an innocent is not permissible unless necessary to save a life
--   ensures [fact]: feticide ensures death (a clinical premise taken from outside)
--   notNecessary [fact]: feticide is not necessary to save a life
/-- ME1 (VALID) Thomson's OWN limit: the right she defends is a right to withdraw
    support, NOT a right to secure the death of the fetus. Feticide (late abortions,
    see sources) is done precisely to ensure death: outside her principle, so killing
    an innocent - not permissible unless necessary to save a life (DR8). -/
theorem ME1_feticide_is_outside_thomson
    (EnsuresDeath KillsAnInnocent NecessaryToSaveALife Permissible : Act -> Prop)
    (feticide : Act)
    (ensuringDeathIsKilling : forall b, EnsuresDeath b -> KillsAnInnocent b)
    (qualifiedNorm : forall b, KillsAnInnocent b -> Not (NecessaryToSaveALife b) ->
      Not (Permissible b))
    (ensures : EnsuresDeath feticide) (notNecessary : Not (NecessaryToSaveALife feticide)) :
    Not (Permissible feticide) :=
  qualifiedNorm feticide (ensuringDeathIsKilling feticide ensures) notNecessary

end Phase2Remaining

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Rights.L1_qualified_norm_position_model
#print axioms Phase2Rights.DR8_qualified_norm_no_right_outside_necessity
#print axioms Phase2Criteria.M5_root_capacity_protects_every_marginal_case
#print axioms Phase2Equality.EQ4_equality_for_every_human_being_protects_the_embryo
#print axioms Phase2Remaining.ME1_feticide_is_outside_thomson
