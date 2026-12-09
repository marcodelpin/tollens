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
    identity (`pot x`) does (`routes`). To deny the status to the animal the proof also needs that
    these are the ONLY routes (`onlyRoutes`), the necessary half of the account as F0168 sec. 5.2
    states it (necessary and sufficient). An
    infant below t with that potential has the status; an animal of the same degree without it
    has not. -/
theorem potentiality_covers_infant {Being : Type} (Status : Being -> Prop)
    (deg pot : Being -> Nat) (t : Nat) (infant animal : Being)
    -- [moral premise] status if the actual or the potential degree of P reaches t (F0168 sec. 5.2)
    (routes : forall y, t <= deg y \/ t <= pot y -> Status y)
    -- [moral premise] these are the only routes to the status: the necessary half of the potentiality account, which F0168 sec. 5.2 states as necessary and sufficient
    (onlyRoutes : forall y, Status y -> t <= deg y \/ t <= pot y)
    -- [fact] the infant will develop P to the threshold (F0168 sec. 5.2)
    (infantPotential : t <= pot infant)
    -- [fact] the animal will not (F0168 sec. 5.2)
    (animalPotential : pot animal < t)
    -- [fact] equal degree now, below the threshold (F0167 sec. 1.3.1)
    (sameDegree : deg infant = deg animal) (lowDegree : deg infant < t) :
    Status infant /\ Not (Status animal) := by
  refine And.intro (routes infant (by omega)) (fun h => ?_)
  have hr := onlyRoutes animal h
  omega

/-- A0140 (INCONSISTENT) The objection (F0168 sec. 5.2: the potentiality accounts are
    "underinclusive"): a human with severe and permanent cognitive impairment has no potential
    beyond its present degree; with that degree below t, the premise that actual and potential P
    are the ONLY routes to the status (`onlyRoutes`, the necessary half of the account) and "every human has the
    status" cannot both hold. The sufficient condition of the potentiality account alone does not
    exclude another route for this human. -/
theorem potentiality_vs_every_human {Being : Type} (Status : Being -> Prop)
    (deg pot : Being -> Nat) (t : Nat) (p : Being)
    -- [moral premise] actual or potential P reaching t are the only routes to the status: the necessary half of the potentiality account, which F0168 sec. 5.2 states as necessary and sufficient
    (onlyRoutes : forall y, Status y -> t <= deg y \/ t <= pot y)
    -- [fact] the impairment is permanent: no potential beyond the present degree (F0168 sec. 5.2)
    (permanent : pot p <= deg p)
    -- [fact] the present degree is below the threshold (F0168 sec. 5.2)
    (lowDegree : deg p < t)
    -- [moral premise] every human, so this one, has the status
    (everyHuman : Status p) :
    False := by
  have hr := onlyRoutes p everyHuman
  omega

end AnimalEthics.Potentiality

namespace AnimalEthics.Potentiality

/-- Twin: the statement with all its premises and the proof of the control below. -/
theorem potentiality_vs_every_human_twin {Being : Type} (Status : Being -> Prop)
    (deg pot : Being -> Nat) (t : Nat) (p : Being)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ t <= pot y)
    (permanent : pot p <= deg p) (lowDegree : deg p < t) (everyHuman : Status p) :
    False := by
  have hr := onlyRoutes p everyHuman
  omega

-- CONTROL A0140.1 potentiality_vs_every_human without the premise that the impairment is permanent (no potential beyond the present degree)
theorem potentiality_vs_every_human_control {Being : Type} (Status : Being -> Prop)
    (deg pot : Being -> Nat) (t : Nat) (p : Being)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ t <= pot y)
    (lowDegree : deg p < t) (everyHuman : Status p) :
    False := by
  have hr := onlyRoutes p everyHuman
  omega

end AnimalEthics.Potentiality
