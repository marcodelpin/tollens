/-
  NEGATIVE CONTROL for A0136 - the argument from marginal cases

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorem, with ALL its premises and the same proof. They must compile: they show
  the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the conclusion claimed for the beings of a countermodel. Each one MUST FAIL to compile.
  Run: `bash verify.sh`.
-/

namespace AnimalEthics.Marginal

/-- A0136 (VALID) The argument from marginal cases in its standard form (Singer 1975 and 1993;
    the name is Narveson's, 1977): if beings with P to the same degree have the same moral
    status, and some human has P to the same degree as some animal, then EITHER that human lacks
    the status OR that animal has it. The theorem covers EQUAL degrees only: for a human with a
    lower degree than the animal it says nothing, and extending it needs a further premise (status
    is monotone in P) not formalized here. The disjunction uses excluded middle
    (`Classical.choice` in the axiom report). -/
theorem amc_dilemma {Being : Type} (Status : Being -> Prop) (deg : Being -> Nat)
    (human animal : Being)
    -- [moral premise] consistency: equal degree of P, equal moral status
    (consistency : forall x y, deg x = deg y -> (Status x <-> Status y))
    -- [fact] some human has P to the same degree as some animal (F0167 sec. 1.3.1, F0168: the argument's premise as they state it, not measured here)
    (sameDegree : deg human = deg animal) :
    Not (Status human) \/ Status animal :=
  match Classical.em (Status human) with
  | Or.inl h => Or.inr (Iff.mp (consistency human animal sameDegree) h)
  | Or.inr h => Or.inl h

/-- A0136 (VALID) Where moral status depends on P alone, through a threshold t on its degree, the
    consistency premise of `amc_dilemma` follows: a criterion of this kind cannot grant the status
    to the human and deny it to the animal of equal degree. -/
theorem amc_threshold_gives_consistency {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (t : Nat)
    -- [moral premise] status depends on P alone: x has it exactly when its degree of P reaches t
    (dependsOnP : forall x, Status x <-> t <= deg x) :
    forall x y, deg x = deg y -> (Status x <-> Status y) := by
  intro x y h
  constructor
  . intro hx
    exact Iff.mpr (dependsOnP y) (by rw [<- h]; exact Iff.mp (dependsOnP x) hx)
  . intro hy
    exact Iff.mpr (dependsOnP x) (by rw [h]; exact Iff.mp (dependsOnP y) hy)

/-- A0136 model data: a human (`true`) and an animal (`false`) with P to the same degree 0; the
    human has the status, the animal does not. -/
abbrev amcStatus (b : Bool) : Prop := b = true
abbrev amcDeg (_ : Bool) : Nat := 0

/-- A0136 (countermodel) Without the consistency premise the dilemma does not follow: in the model
    the same-degree premise holds and the conclusion of `amc_dilemma` fails. -/
theorem amc_without_consistency_model :
    amcDeg true = amcDeg false /\ Not (Not (amcStatus true) \/ amcStatus false) := by
  refine And.intro rfl ?_
  decide

end AnimalEthics.Marginal

namespace AnimalEthics.Marginal

/-- Twin: the statement with all its premises and the proof of the control below. -/
theorem amc_threshold_gives_consistency_twin {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (t : Nat)
    (dependsOnP : forall x, Status x <-> t <= deg x) :
    forall x y, deg x = deg y -> (Status x <-> Status y) := by
  intro x y h
  constructor
  . intro hx
    exact Iff.mpr (dependsOnP y) (by rw [<- h]; exact Iff.mp (dependsOnP x) hx)
  . intro hy
    exact Iff.mpr (dependsOnP x) (by rw [h]; exact Iff.mp (dependsOnP y) hy)

-- CONTROL A0136.1 the conclusion of amc_dilemma for the two beings of amc_without_consistency_model, where consistency fails (amc_without_consistency_model is a countermodel)
theorem amc_dilemma_control : Not (amcStatus true) \/ amcStatus false := by
  decide

-- CONTROL A0136.2 amc_threshold_gives_consistency with "status exactly when P reaches t" weakened to "status only if P reaches t"
theorem amc_threshold_gives_consistency_control {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (t : Nat)
    (dependsOnP : forall x, Status x -> t <= deg x) :
    forall x y, deg x = deg y -> (Status x <-> Status y) := by
  intro x y h
  constructor
  . intro hx
    exact Iff.mpr (dependsOnP y) (by rw [<- h]; exact Iff.mp (dependsOnP x) hx)
  . intro hy
    exact Iff.mpr (dependsOnP x) (by rw [h]; exact Iff.mp (dependsOnP y) hy)

end AnimalEthics.Marginal
