/-
  A0141 - Singer's reply
  Verdict: INCONSISTENT (own capacities and the split verdicts)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/AnimalEthics/MarginalCases.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean animal-ethics/snippets/A0141.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace AnimalEthics.Singer

/-- A0141 (INCONSISTENT) Singer's reply to the kind-based and relational views (Singer 1974 as
    quoted in F0167; Singer 1993 as reported in F0168): species membership, and any relation that
    is not a difference in the being's own capacities, is not a morally relevant difference, so
    status follows the being's own capacities. With that premise the split verdicts of A0137 and
    A0139 (the human has the status, the animal of equal degree has not) are INCONSISTENT. -/
theorem singer_reply_vs_split_verdicts {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (human animal : Being)
    -- [Singer's premise] status follows the being's own capacities: equal degree, equal status
    (ownCapacities : forall x y, deg x = deg y -> (Status x <-> Status y))
    -- [fact] equal degree of P (F0167 sec. 1.3.1)
    (sameDegree : deg human = deg animal)
    -- [moral premise] the verdict of the kind-based and relational views: the human has the status
    (humanStatus : Status human)
    -- [moral premise] and the animal has not
    (animalNoStatus : Not (Status animal)) :
    False :=
  animalNoStatus (Iff.mp (ownCapacities human animal sameDegree) humanStatus)

end AnimalEthics.Singer

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms AnimalEthics.Singer.singer_reply_vs_split_verdicts
