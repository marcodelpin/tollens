/-
  NEGATIVE CONTROL for A0140 - the potentiality reply and its limit

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorem, with ALL its premises and the same proof. They must compile: they show
  the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the conclusion claimed for the beings of a countermodel. Each one MUST FAIL to compile.
  Run: `bash verify.sh`.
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

namespace AnimalEthics.Potentiality

/-- Twin: the statement with all its premises and the proof of the control below. -/
theorem potentiality_vs_every_human_twin {Being : Type} (Status : Being -> Prop)
    (deg pot : Being -> Nat) (t : Nat) (p : Being)
    (rule : forall y, Status y <-> t <= deg y \/ t <= pot y)
    (permanent : pot p <= deg p) (lowDegree : deg p < t) (everyHuman : Status p) :
    False := by
  rw [rule p] at everyHuman
  omega

-- CONTROL A0140.1 potentiality_vs_every_human without the premise that the impairment is permanent (no potential beyond the present degree)
theorem potentiality_vs_every_human_control {Being : Type} (Status : Being -> Prop)
    (deg pot : Being -> Nat) (t : Nat) (p : Being)
    (rule : forall y, Status y <-> t <= deg y \/ t <= pot y)
    (lowDegree : deg p < t) (everyHuman : Status p) :
    False := by
  rw [rule p] at everyHuman
  omega

end AnimalEthics.Potentiality
