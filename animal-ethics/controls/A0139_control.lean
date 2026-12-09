/-
  NEGATIVE CONTROL for A0139 - the relational view

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorem, with ALL its premises and the same proof. They must compile: they show
  the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the conclusion claimed for the beings of a countermodel. Each one MUST FAIL to compile.
  Run: `bash verify.sh`.
-/

namespace AnimalEthics.Relational

/-- A0139 (VALID) The relational reply (Kittay 2005, as reported in F0168 sec. 5.5: the biosocial
    relation of being someone's child suffices; a community of the same species, Nozick 1997 and
    possibly Scanlon 1998): a being has the status if its degree of P reaches t OR it stands in
    the relation (`routes`, the sufficient condition the source reports). To deny the status to
    the animal the proof also needs that these two routes are the ONLY ones (`onlyRoutes`), a
    RECONSTRUCTED premise of this formalization, not a claim the source attributes to Kittay. A
    human and an animal of equal degree below t then differ in status when only the human stands
    in the relation. -/
theorem relational_view_splits_equal_degree {Being : Type} (Status Related : Being -> Prop)
    (deg : Being -> Nat) (t : Nat) (human animal : Being)
    -- [Kittay's premise] status if the degree of P reaches t or the being stands in the relation (F0168 sec. 5.5 attributes the relation to Kittay; the capacity route is the other disjunct of the accounts of that section)
    (routes : forall y, t <= deg y \/ Related y -> Status y)
    -- [moral premise] RECONSTRUCTED: these are the only routes to the status (exhaustiveness, added here)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ Related y)
    -- [fact, stipulated] the human stands in the relation (is someone's child)
    (humanRelated : Related human)
    -- [fact, stipulated] the animal does not stand in it
    (animalUnrelated : Not (Related animal))
    -- [fact] equal degree of P, below the threshold (F0167 sec. 1.3.1)
    (sameDegree : deg human = deg animal) (lowDegree : deg human < t) :
    Status human /\ Not (Status animal) := by
  constructor
  . exact routes human (Or.inr humanRelated)
  . intro h
    cases onlyRoutes animal h with
    | inl d => omega
    | inr r => exact animalUnrelated r

/-- A0139 (VALID) So the relational view, completed with the exhaustiveness premise `onlyRoutes`,
    like the kind-based one (A0137), answers the argument of A0136 by rejecting consistency on the
    individual degree of P. -/
theorem relational_view_rejects_consistency {Being : Type} (Status Related : Being -> Prop)
    (deg : Being -> Nat) (t : Nat) (human animal : Being)
    -- [Kittay's premise] status if the degree of P reaches t or the being stands in the relation (F0168 sec. 5.5 attributes the relation to Kittay; the capacity route is the other disjunct of the accounts of that section)
    (routes : forall y, t <= deg y \/ Related y -> Status y)
    -- [moral premise] RECONSTRUCTED: these are the only routes to the status (exhaustiveness, added here)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ Related y)
    -- [fact, stipulated] only the human stands in the relation
    (humanRelated : Related human) (animalUnrelated : Not (Related animal))
    -- [fact] equal degree of P, below the threshold (F0167 sec. 1.3.1)
    (sameDegree : deg human = deg animal) (lowDegree : deg human < t) :
    Not (forall x y, deg x = deg y -> (Status x <-> Status y)) := by
  intro consistency
  have split := relational_view_splits_equal_degree Status Related deg t human animal routes
    onlyRoutes humanRelated animalUnrelated sameDegree lowDegree
  exact split.2 (Iff.mp (consistency human animal sameDegree) split.1)

end AnimalEthics.Relational

namespace AnimalEthics.Relational

/-- Twin: the statement with all its premises and the proof of the control below. -/
theorem relational_view_splits_equal_degree_twin {Being : Type} (Status Related : Being -> Prop)
    (deg : Being -> Nat) (t : Nat) (human animal : Being)
    (routes : forall y, t <= deg y \/ Related y -> Status y)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ Related y)
    (humanRelated : Related human) (animalUnrelated : Not (Related animal))
    (sameDegree : deg human = deg animal) (lowDegree : deg human < t) :
    Status human /\ Not (Status animal) := by
  constructor
  . exact routes human (Or.inr humanRelated)
  . intro h
    cases onlyRoutes animal h with
    | inl d => omega
    | inr r => exact animalUnrelated r

-- CONTROL A0139.1 relational_view_splits_equal_degree without the premise that the common degree is below the threshold
theorem relational_view_splits_equal_degree_control {Being : Type} (Status Related : Being -> Prop)
    (deg : Being -> Nat) (t : Nat) (human animal : Being)
    (routes : forall y, t <= deg y \/ Related y -> Status y)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ Related y)
    (humanRelated : Related human) (animalUnrelated : Not (Related animal))
    (sameDegree : deg human = deg animal) :
    Status human /\ Not (Status animal) := by
  constructor
  . exact routes human (Or.inr humanRelated)
  . intro h
    cases onlyRoutes animal h with
    | inl d => omega
    | inr r => exact animalUnrelated r

end AnimalEthics.Relational
