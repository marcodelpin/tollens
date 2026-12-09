/-
  NEGATIVE CONTROL for A0137 - the kind-based (species-norm) view

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorem, with ALL its premises and the same proof. They must compile: they show
  the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the conclusion claimed for the beings of a countermodel. Each one MUST FAIL to compile.
  Run: `bash verify.sh`.
-/

namespace Phase2Criteria

variable {Being : Type}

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

namespace AnimalEthics.Kind

/-- A0137 (VALID) The reply of the kind-based view (Cohen 1986, as reported in F0168 sec. 5.4:
    rights for members of a kind whose members are capable of moral judgment; possibly Scanlon
    1998): a being has the status if its own degree of P reaches t OR the norm of its kind (the
    degree typical of its species, `norm x`) does (`routes`, the sufficient condition the source
    reports). To deny the status to the animal the proof also needs that these two routes are the
    ONLY ones (`onlyRoutes`), a RECONSTRUCTED premise of this formalization, not a claim the source
    attributes to Cohen. Then a human below t whose species norm reaches t has the status, and an
    animal of the same degree whose species norm is below t has not. -/
theorem kind_view_splits_equal_degree {Being : Type} (Status : Being -> Prop)
    (deg norm : Being -> Nat) (t : Nat) (human animal : Being)
    -- [Cohen's premise] status if the being's own degree of P or the norm of its kind reaches t (F0168 sec. 5.4)
    (routes : forall y, t <= deg y \/ t <= norm y -> Status y)
    -- [moral premise] RECONSTRUCTED: these are the only routes to the status (exhaustiveness, added here)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ t <= norm y)
    -- [fact] the norm of the human species reaches the threshold (F0168 sec. 5.4)
    (humanNorm : t <= norm human)
    -- [fact] the norm of the animal's species is below the threshold (F0168 sec. 5.4: "most animals still lack FMS")
    (animalNorm : norm animal < t)
    -- [fact] the human has P to the same degree as the animal (F0167 sec. 1.3.1)
    (sameDegree : deg human = deg animal)
    -- [fact] that degree is below the threshold (F0167 sec. 1.3.1)
    (lowDegree : deg human < t) :
    Status human /\ Not (Status animal) := by
  refine And.intro (routes human (by omega)) (fun h => ?_)
  have hr := onlyRoutes animal h
  omega

/-- A0137 (VALID) The same premises, the exhaustiveness premise `onlyRoutes` included, contradict
    the consistency premise of the argument from marginal cases (`amc_dilemma`, A0136): the
    kind-based view, so completed, answers the argument by rejecting consistency on the individual
    degree of P. -/
theorem kind_view_rejects_consistency {Being : Type} (Status : Being -> Prop)
    (deg norm : Being -> Nat) (t : Nat) (human animal : Being)
    -- [Cohen's premise] status if the being's own degree of P or the norm of its kind reaches t (F0168 sec. 5.4)
    (routes : forall y, t <= deg y \/ t <= norm y -> Status y)
    -- [moral premise] RECONSTRUCTED: these are the only routes to the status (exhaustiveness, added here)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ t <= norm y)
    -- [fact] the norm of the human species reaches the threshold (F0168 sec. 5.4)
    (humanNorm : t <= norm human)
    -- [fact] the norm of the animal's species is below the threshold (F0168 sec. 5.4)
    (animalNorm : norm animal < t)
    -- [fact] equal degree of P, below the threshold (F0167 sec. 1.3.1)
    (sameDegree : deg human = deg animal) (lowDegree : deg human < t) :
    Not (forall x y, deg x = deg y -> (Status x <-> Status y)) := by
  intro consistency
  have split := kind_view_splits_equal_degree Status deg norm t human animal routes onlyRoutes
    humanNorm animalNorm sameDegree lowDegree
  exact split.2 (Iff.mp (consistency human animal sameDegree) split.1)

/-- A0137 (VALID) The kind-based rule is the root-capacity view of the abortion domain (M5,
    imported): the capacity for P rooted in the kind protects every member of the human kind,
    whatever its own degree of P. Only the sufficient condition `routes` is used. -/
theorem kind_view_protects_every_human {Being : Type} (Status : Being -> Prop)
    (deg norm : Being -> Nat) (t : Nat) (Human : Being -> Prop) (x : Being)
    -- [Cohen's premise] status if the being's own degree of P or the norm of its kind reaches t (F0168 sec. 5.4)
    (routes : forall y, t <= deg y \/ t <= norm y -> Status y)
    -- [fact] the norm of the human species reaches the threshold (F0168 sec. 5.4)
    (humanNorm : forall y, Human y -> t <= norm y)
    -- [definition] x is a member of the human species
    (human : Human x) :
    Status x :=
  Phase2Criteria.M5_root_capacity_protects_every_marginal_case Human (fun y => t <= norm y)
    Status x humanNorm (fun y hy => routes y (Or.inr hy)) human

/-- A0137 model data: a human (`true`) and an animal (`false`), both of degree 0, species norms
    1 and 0, threshold 1. -/
abbrev kDeg (_ : Bool) : Nat := 0
abbrev kNorm (b : Bool) : Nat := if b then 1 else 0
abbrev kStatus (b : Bool) : Prop := 1 <= kDeg b \/ 1 <= kNorm b

/-- A0137 (model) The premises of `kind_view_splits_equal_degree`, `onlyRoutes` included, hold
    together: the kind-based view is CONSISTENT with a human and an animal of equal degree. -/
theorem kind_view_model :
    (forall y, 1 <= kDeg y \/ 1 <= kNorm y -> kStatus y) /\
      (forall y, kStatus y -> 1 <= kDeg y \/ 1 <= kNorm y) /\ 1 <= kNorm true /\
      kNorm false < 1 /\ kDeg true = kDeg false /\ kDeg true < 1 :=
  And.intro (fun _ h => h) (And.intro (fun _ h => h) (by decide))

end AnimalEthics.Kind

namespace AnimalEthics.Kind

/-- Twin: the statement with all its premises and the proof of the control below. -/
theorem kind_view_splits_equal_degree_twin {Being : Type} (Status : Being -> Prop)
    (deg norm : Being -> Nat) (t : Nat) (human animal : Being)
    (routes : forall y, t <= deg y \/ t <= norm y -> Status y)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ t <= norm y)
    (humanNorm : t <= norm human) (animalNorm : norm animal < t)
    (sameDegree : deg human = deg animal) (lowDegree : deg human < t) :
    Status human /\ Not (Status animal) := by
  refine And.intro (routes human (by omega)) (fun h => ?_)
  have hr := onlyRoutes animal h
  omega

-- CONTROL A0137.1 kind_view_splits_equal_degree without the premise that the norm of the animal's species is below the threshold
theorem kind_view_splits_equal_degree_control {Being : Type} (Status : Being -> Prop)
    (deg norm : Being -> Nat) (t : Nat) (human animal : Being)
    (routes : forall y, t <= deg y \/ t <= norm y -> Status y)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ t <= norm y)
    (humanNorm : t <= norm human)
    (sameDegree : deg human = deg animal) (lowDegree : deg human < t) :
    Status human /\ Not (Status animal) := by
  refine And.intro (routes human (by omega)) (fun h => ?_)
  have hr := onlyRoutes animal h
  omega

end AnimalEthics.Kind
