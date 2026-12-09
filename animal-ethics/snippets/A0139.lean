/-
  A0139 - the relational view
  Verdict: VALID (equal degree, split status; consistency rejected)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/AnimalEthics/MarginalCases.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean animal-ethics/snippets/A0139.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms AnimalEthics.Relational.relational_view_splits_equal_degree
#print axioms AnimalEthics.Relational.relational_view_rejects_consistency
