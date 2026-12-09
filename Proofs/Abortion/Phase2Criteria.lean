/-
  PHASE 2 - "it lacks property P, so killing it is justified".
  Lean 4, core only.

  P = consciousness, heartbeat, sentience, viability, rationality, self-awareness...
  Two objections:
    (1) born human beings who lack P (illness, sleep, anaesthesia) would lose their
        right to life too  -> "marginal cases";
    (2) the line drawn by P is arbitrary, unlike fertilization -> "arbitrariness".
  And the strongest replies to each criterion, so that the verdict is fair.
-/

namespace Phase2Criteria

variable {Being : Type}

/- ============ 1. P as a property the being has NOW (occurrent) ============ -/

/-- M1 (INCONSISTENT) "Whoever lacks P now has no right to life" + one born human
    who lacks P now and has the right to life. Instances, all real:
      consciousness  -> a sleeping person, a patient under general anaesthesia, coma
      heartbeat      -> a patient with a total artificial heart (heart removed)
      sentience      -> general anaesthesia
      viability      -> a patient alive only on a ventilator or on dialysis
      rationality    -> a newborn, advanced dementia, profound cognitive disability
    Objection (1) refutes an occurrent criterion P whenever some born human who lacks P
    now has the right to life (the witness `bornHuman`); the list above names a candidate
    witness for each criterion, and that witness is a premise, not a theorem. -/
theorem M1_marginal_case
    (P RightToLife : Being -> Prop) (bornHuman : Being)
    (criterion : forall x, Not (P x) -> Not (RightToLife x))
    (lacksP : Not (P bornHuman)) (hasRight : RightToLife bornHuman) :
    False :=
  criterion bornHuman lacksP hasRight

/- ============ 2. the reply: P as a capacity ALREADY DEVELOPED ============ -/

/-- The usual reply (developed-capacity view, e.g. McMahan, Boonin): what counts is
    having HAD P (a sleeper has been conscious and will be again); the embryo never
    has. M2: this position is CONSISTENT with the sleeper case - a model where all
    of it holds. So objection (1) does not refute the refined version. -/
structure DevelopedCapacityPosition (Being : Type) where
  embryo : Being
  sleeper : Being
  ConsciousNow : Being -> Prop
  HasBeenConscious : Being -> Prop
  RightToLife : Being -> Prop
  rule : forall x, RightToLife x <-> HasBeenConscious x
  sleeperNotConsciousNow : Not (ConsciousNow sleeper)
  sleeperProtected : RightToLife sleeper
  embryoNotProtected : Not (RightToLife embryo)

inductive Who
  | embryo
  | sleeper
  | awakeAdult

def M2_developed_capacity_model : DevelopedCapacityPosition Who where
  embryo := Who.embryo
  sleeper := Who.sleeper
  ConsciousNow := fun w => match w with
    | Who.awakeAdult => True
    | _ => False
  HasBeenConscious := fun w => match w with
    | Who.embryo => False
    | _ => True
  RightToLife := fun w => match w with
    | Who.embryo => False
    | _ => True
  rule := by intro x; cases x <;> exact Iff.rfl
  sleeperNotConsciousNow := fun h => h
  sleeperProtected := trivial
  embryoNotProtected := fun h => h

/-- M3 (INCONSISTENT) The refined version still fails when P is a capacity that some
    born humans have NEVER had: with P = rationality or self-awareness, a newborn has
    never had it. (With P = consciousness the newborn passes: it has been conscious.) -/
theorem M3_developed_capacity_and_the_newborn
    (HasHadP RightToLife : Being -> Prop) (newborn : Being)
    (rule : forall x, RightToLife x <-> HasHadP x)
    (neverHad : Not (HasHadP newborn)) (hasRight : RightToLife newborn) :
    False :=
  neverHad ((rule newborn).mp hasRight)

/- ============ 3. arbitrariness: who fixes the line ============ -/

/-- M4 (VALID) A graded property (cortical maturity, here a measure growing one unit a
    day) becomes a yes/no criterion only through a threshold `theta`. The boundary
    then falls exactly at `theta`: it is FIXED BY THE CHOSEN NUMBER, and no biological
    fact chooses it. Compare Definitions.C3: there the boundary is `tf`, an EVENT (the
    end of fertilization) that the facts fix with no number to choose. -/
theorem M4_the_threshold_sets_the_boundary
    (maturity : Nat -> Nat) (theta k : Nat)
    (grows : forall t, maturity t = t)
    (hk : Not (theta <= maturity k)) (hk1 : theta <= maturity (k + 1)) :
    k + 1 = theta := by
  rw [grows] at hk hk1
  omega

/- ============ 4. root capacity against both objections ============ -/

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
