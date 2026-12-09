/-
  A0009 (was C4) - Has HAD consciousness (McMahan, Boonin)
  Verdict: CONSISTENT

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0009.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Criteria

variable {Being : Type}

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

-- M2_developed_capacity_model (MODEL). One line per field, what it means:
--   rule [moral premise]: the right to life holds exactly for those who have been conscious
--   sleeperNotConsciousNow [fact]: the sleeper is not conscious now
--   sleeperProtected [moral premise]: the sleeper has the right to life
--   embryoNotProtected [moral premise]: the embryo does not have the right to life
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

-- M4_the_threshold_sets_the_boundary (VALID). One line per hypothesis, what it means:
--   grows [fact]: the graded property (maturity) grows one unit a day
--   hk [fact]: on day k the threshold theta is not reached
--   hk1 [fact]: on day k + 1 it is reached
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

end Phase2Criteria

namespace Phase2AdHoc

variable {Being : Type}

-- L2_has_had_consciousness_protects_that_child (VALID). One line per hypothesis, what it means:
--   criterion [moral premise]: the right to life holds exactly for those who have been conscious
--   wasConscious [fact]: the child has been conscious
/-- L2 (VALID) Its limit: it does NOT reach the has-had-CONSCIOUSNESS criterion (M2):
    that child has been conscious, so that criterion protects it. The results that
    bear on that criterion are F2 (the never-conscious) and M4 (its boundary). -/
theorem L2_has_had_consciousness_protects_that_child
    (HasBeenConscious RightToLife : Being -> Prop) (childAtThree : Being)
    (criterion : forall y, RightToLife y <-> HasBeenConscious y)
    (wasConscious : HasBeenConscious childAtThree) :
    RightToLife childAtThree :=
  (criterion childAtThree).mpr wasConscious

-- F2_has_had_criterion_reaches_the_never_conscious (VALID). One line per hypothesis, what it means:
--   criterion [moral premise]: only those who have been conscious have the right to life
--   neverConscious [fact]: x has never been conscious
/-- F2 (VALID) The reach of the "dangerous" worry. The OCCURRENT
    criterion (lacks consciousness now) denies the right to every unconscious person
    (Phase2Criteria M1). The premise here is one direction of the HAS-HAD criterion:
    a right to life requires having been conscious. From it, every human being who
    was NEVER conscious lacks the right: the early fetus, and any born human never
    conscious. It does not say that everyone who has been conscious has the right
    (the converse direction, assumed in L2 and M2). A smaller class, but not empty
    in principle: that consequence is its price. -/
theorem F2_has_had_criterion_reaches_the_never_conscious
    (HasBeenConscious RightToLife : Being -> Prop) (x : Being)
    (criterion : forall y, RightToLife y -> HasBeenConscious y)
    (neverConscious : Not (HasBeenConscious x)) :
    Not (RightToLife x) :=
  fun h => neverConscious (criterion x h)

end Phase2AdHoc

namespace Phase2UniversalRights

variable {Being : Type}

-- U5_conscious_reading_has_no_birth_problem (VALID). One line per hypothesis, what it means:
--   reading [moral premise]: the right to life holds exactly for those who have been conscious
--   wasConscious [fact]: the 30-week preterm baby has been conscious
/-- U5 (CONSISTENT is still possible) The limit of the internal critique: U4 refutes
    the BIRTH reading, not every reading. Whoever reads "human being" in those texts
    as "being that has been conscious" makes the right depend on an intrinsic property
    (no U4 contradiction) - but then uses "human being" in a non-biological sense, the
    move of NotYetHuman.N3, and slides into the equivocation N5 if they also use it in
    the biological sense. So the critique leaves them two exits, both with a price:
    redefine "human being" against biology, or give up the texts' literal reading. -/
theorem U5_conscious_reading_has_no_birth_problem
    (RightToLife HasBeenConscious : Being -> Prop) (preterm30w : Being)
    (reading : forall x, RightToLife x <-> HasBeenConscious x)
    (wasConscious : HasBeenConscious preterm30w) :
    RightToLife preterm30w :=
  (reading preterm30w).mpr wasConscious

-- U2_every_human_being_vs_no_right_for_the_fetus (INCONSISTENT). One line per hypothesis, what it means:
--   iccpr6 [legal premise]: every human being has the right to life (ICCPR 6.1 read literally)
--   phaseOne [fact]: the fetus is a human being (phase 1: Phase1Errors.P1)
--   claim [moral premise]: the fetus has no right to life
/-- U2 (INCONSISTENT) The internal critique, strongest form: whoever accepts ICCPR 6.1
    as written ("every human being has the inherent right to life") and phase 1 (the
    fetus is a living human being: Phase1Errors.P1) cannot also hold that the fetus has
    no right to life. -/
theorem U2_every_human_being_vs_no_right_for_the_fetus
    (HumanBeing RightToLife : Being -> Prop) (fetus : Being)
    (iccpr6 : forall x, HumanBeing x -> RightToLife x)
    (phaseOne : HumanBeing fetus)
    (claim : Not (RightToLife fetus)) :
    False :=
  claim (iccpr6 fetus phaseOne)

end Phase2UniversalRights

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Criteria.M2_developed_capacity_model
#print axioms Phase2AdHoc.L2_has_had_consciousness_protects_that_child
#print axioms Phase2UniversalRights.U5_conscious_reading_has_no_birth_problem
#print axioms Phase2Criteria.M4_the_threshold_sets_the_boundary
#print axioms Phase2AdHoc.F2_has_had_criterion_reaches_the_never_conscious
#print axioms Phase2UniversalRights.U2_every_human_being_vs_no_right_for_the_fetus
