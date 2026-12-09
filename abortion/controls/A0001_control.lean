/-
  NEGATIVE CONTROL for A0001 (was L1) - Root capacity; killing an innocent only to save a life; after rape: wrong but excused

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Rights

variable {Act : Type}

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

theorem DR8_qualified_norm_no_right_outside_necessity_twin
    (KillsAnInnocent NecessaryToSaveALife MoralRight Permissible : Act -> Prop)
    (abortion : Act)
    (qualifiedNorm : forall b, KillsAnInnocent b -> Not (NecessaryToSaveALife b) ->
      Not (Permissible b))
    (rightImpliesPermissible : forall b, MoralRight b -> Permissible b)
    (kills : KillsAnInnocent abortion)
    (notNecessary : Not (NecessaryToSaveALife abortion)) :
    Not (MoralRight abortion) := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Rights

namespace Phase2Criteria

variable {Being : Type}

theorem M5_root_capacity_protects_every_marginal_case_twin
    (HumanOrganism RootCapacityForP RightToLife : Being -> Prop)
    (x : Being)
    (kind : forall y, HumanOrganism y -> RootCapacityForP y)
    (rule : forall y, RootCapacityForP y -> RightToLife y)
    (organism : HumanOrganism x) :
    RightToLife x := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Criteria

namespace Phase2Equality

variable {Being : Type}

theorem EQ4_equality_for_every_human_being_protects_the_embryo_twin
    (HumanBeing RightToLife : Being -> Prop)
    (embryo : Being)
    (equality : forall x, HumanBeing x -> RightToLife x)
    (phaseOne : HumanBeing embryo) :
    RightToLife embryo := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Equality

namespace Phase2Rights

variable {Act : Type}

-- CONTROL L1.1 L1_qualified_norm_position_model: add a premise the model violates (afterRapePermissible)
structure QualifiedNormPositionPlus (Act : Type) extends QualifiedNormPosition Act where
  afterRapePermissible : Permissible afterRape

def L1_qualified_norm_position_model_control : QualifiedNormPositionPlus Three :=
  { L1_qualified_norm_position_model with afterRapePermissible := by first | assumption | trivial | simp }

-- CONTROL L1.2 DR8_qualified_norm_no_right_outside_necessity: drop premise "qualifiedNorm"
theorem DR8_qualified_norm_no_right_outside_necessity_control
    (KillsAnInnocent NecessaryToSaveALife MoralRight Permissible : Act -> Prop)
    (abortion : Act)
    (rightImpliesPermissible : forall b, MoralRight b -> Permissible b)
    (kills : KillsAnInnocent abortion)
    (notNecessary : Not (NecessaryToSaveALife abortion)) :
    Not (MoralRight abortion) := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Rights

namespace Phase2Criteria

variable {Being : Type}

-- CONTROL L1.3 M5_root_capacity_protects_every_marginal_case: drop premise "rule"
theorem M5_root_capacity_protects_every_marginal_case_control
    (HumanOrganism RootCapacityForP RightToLife : Being -> Prop)
    (x : Being)
    (kind : forall y, HumanOrganism y -> RootCapacityForP y)
    (organism : HumanOrganism x) :
    RightToLife x := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Criteria

namespace Phase2Equality

variable {Being : Type}

-- CONTROL L1.4 EQ4_equality_for_every_human_being_protects_the_embryo: drop premise "equality"
theorem EQ4_equality_for_every_human_being_protects_the_embryo_control
    (HumanBeing RightToLife : Being -> Prop)
    (embryo : Being)
    (phaseOne : HumanBeing embryo) :
    RightToLife embryo := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Equality
