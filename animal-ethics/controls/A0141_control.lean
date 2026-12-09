/-
  NEGATIVE CONTROL for A0141 - a reply reconstructed from Singer

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorem, with ALL its premises and the same proof. They must compile: they show
  the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the conclusion claimed for the beings of a countermodel. Each one MUST FAIL to compile.
  Run: `bash verify.sh`.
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

namespace AnimalEthics.Singer

/-- Twin: the statement with all its premises and the proof of the control below. -/
theorem singer_reply_vs_split_verdicts_twin {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (human animal : Being)
    (ownCapacities : forall x y, deg x = deg y -> (Status x <-> Status y))
    (sameDegree : deg human = deg animal)
    (humanStatus : Status human) (animalNoStatus : Not (Status animal)) :
    False :=
  animalNoStatus (Iff.mp (ownCapacities human animal sameDegree) humanStatus)

-- CONTROL A0141.1 singer_reply_vs_split_verdicts with "equal degree" weakened to "the human's degree is at most the animal's"
theorem singer_reply_vs_split_verdicts_control {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (human animal : Being)
    (ownCapacities : forall x y, deg x = deg y -> (Status x <-> Status y))
    (sameDegree : deg human <= deg animal)
    (humanStatus : Status human) (animalNoStatus : Not (Status animal)) :
    False :=
  animalNoStatus (Iff.mp (ownCapacities human animal sameDegree) humanStatus)

end AnimalEthics.Singer
