/-
  A0140 - the potentiality reply and its limit
  Verdict: VALID (the infant is covered); INCONSISTENT (with every human having the status, for a permanent impairment)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/AnimalEthics/MarginalCases.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean animal-ethics/snippets/A0140.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace AnimalEthics.Potentiality

/-- A0140 (VALID) The potentiality reply (the "potential" account, F0168 sec. 5.2): a being has
    the status if its degree of P reaches t OR the degree it can develop without losing its
    identity (`pot x`) does. An infant below t with that potential has the status; an animal of
    the same degree without it has not. -/
theorem potentiality_covers_infant {Being : Type} (Status : Being -> Prop)
    (deg pot : Being -> Nat) (t : Nat) (infant animal : Being)
    -- [moral premise] status by actual or potential degree of P (F0168 sec. 5.2)
    (rule : forall y, Status y <-> t <= deg y \/ t <= pot y)
    -- [fact] the infant will develop P to the threshold (F0168 sec. 5.2)
    (infantPotential : t <= pot infant)
    -- [fact] the animal will not (F0168 sec. 5.2)
    (animalPotential : pot animal < t)
    -- [fact] equal degree now, below the threshold (F0167 sec. 1.3.1)
    (sameDegree : deg infant = deg animal) (lowDegree : deg infant < t) :
    Status infant /\ Not (Status animal) := by
  rw [rule infant, rule animal]
  omega

/-- A0140 (INCONSISTENT) The objection (F0168 sec. 5.2: the potentiality accounts are
    "underinclusive"): a human with severe and permanent cognitive impairment has no potential
    beyond its present degree; with that degree below t, the potentiality rule and "every human
    has the status" cannot both hold. -/
theorem potentiality_vs_every_human {Being : Type} (Status : Being -> Prop)
    (deg pot : Being -> Nat) (t : Nat) (p : Being)
    -- [moral premise] status by actual or potential degree of P (F0168 sec. 5.2)
    (rule : forall y, Status y <-> t <= deg y \/ t <= pot y)
    -- [fact] the impairment is permanent: no potential beyond the present degree (F0168 sec. 5.2)
    (permanent : pot p <= deg p)
    -- [fact] the present degree is below the threshold (F0168 sec. 5.2)
    (lowDegree : deg p < t)
    -- [moral premise] every human, so this one, has the status
    (everyHuman : Status p) :
    False := by
  rw [rule p] at everyHuman
  omega

end AnimalEthics.Potentiality

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms AnimalEthics.Potentiality.potentiality_covers_infant
#print axioms AnimalEthics.Potentiality.potentiality_vs_every_human
