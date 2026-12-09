/-
  A0141 - a reply reconstructed from Singer
  Verdict: INCONSISTENT (own capacities and the split verdicts)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/AnimalEthics/MarginalCases.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean animal-ethics/snippets/A0141.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace AnimalEthics.Singer

/-- A0141 (INCONSISTENT) A reply RECONSTRUCTED from Singer to the kind-based and relational views
    (Singer 1974, F0175; Singer 1993 as reported in F0168): species membership is not a morally
    relevant difference. Singer's own principle is equal consideration of interests, which he says
    "may lead to different treatment and different rights" (F0175); the premise used here is
    STRONGER and is this formalization's, not Singer's: equality on the one selected capacity P
    gives the same status (`ownCapacities`, the consistency premise of A0136). With that premise
    the split verdicts of A0137 and A0139 (the human has the status, the animal of equal degree has
    not) are INCONSISTENT. -/
theorem singer_reply_vs_split_verdicts {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (human animal : Being)
    -- [moral premise] RECONSTRUCTED, stronger than Singer's equal consideration (F0175): equal degree of P, equal status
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
