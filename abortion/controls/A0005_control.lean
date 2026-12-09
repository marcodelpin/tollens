/-
  NEGATIVE CONTROL for A0005 (was L5) - Arguments: "life begins at conception" (literal), "unique DNA", "union of gametes", "if your mother had aborted you"

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase1Errors

variable {Being : Type}

theorem E6_life_begins_at_conception_twin
    (AliveAt : Nat -> Prop)
    (conception t : Nat)
    (before : t < conception)
    (claim : forall s, s < conception -> Not (AliveAt s))
    (gameteAlive : AliveAt t) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

theorem E6b_the_life_of_this_organism_begins_at_conception_twin
    (OrganismAt LifeOfThisOrganismAt : Nat -> Prop)
    (tf : Nat)
    (biology : forall t, OrganismAt t <-> tf <= t)
    (aliveWhileItExists : forall t, LifeOfThisOrganismAt t <-> OrganismAt t) :
    forall t, LifeOfThisOrganismAt t <-> tf <= t := by
  intro t; first | exact (aliveWhileItExists t).trans (biology t) | simp_all

theorem E7_unique_dna_makes_the_individual_twin
    (SameGenome : Being -> Being -> Prop)
    (twinA twinB : Being)
    (claim : forall x y, SameGenome x y -> x = y)
    (twins : SameGenome twinA twinB)
    (two : Not (twinA = twinB)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

theorem E8_union_of_gametes_criterion_twin
    (FromUnionOfGametes Organism HumanBeing : Being -> Prop)
    (mole : Being)
    (claim : forall x, FromUnionOfGametes x -> HumanBeing x)
    (beingIsOrganism : forall x, HumanBeing x -> Organism x)
    (fromUnion : FromUnionOfGametes mole)
    (notOrganism : Not (Organism mole)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase1Errors

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

theorem A8_your_mother_proves_too_much_twin
    (PreventsAValuedExistence Permissible : Act -> Prop)
    (contraception : Act)
    (G : forall a, PreventsAValuedExistence a -> Not (Permissible a))
    (hC : PreventsAValuedExistence contraception)
    (hCP : Permissible contraception) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Arguments

end Abortion

namespace Phase1Errors

variable {Being : Type}

-- CONTROL L5.1 E6_life_begins_at_conception: drop premise "gameteAlive"
theorem E6_life_begins_at_conception_control
    (AliveAt : Nat -> Prop)
    (conception t : Nat)
    (before : t < conception)
    (claim : forall s, s < conception -> Not (AliveAt s)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL L5.2 E6b_the_life_of_this_organism_begins_at_conception: drop premise "biology"
theorem E6b_the_life_of_this_organism_begins_at_conception_control
    (OrganismAt LifeOfThisOrganismAt : Nat -> Prop)
    (tf : Nat)
    (aliveWhileItExists : forall t, LifeOfThisOrganismAt t <-> OrganismAt t) :
    forall t, LifeOfThisOrganismAt t <-> tf <= t := by
  intro t; first | exact (aliveWhileItExists t).trans (biology t) | simp_all

-- CONTROL L5.3 E7_unique_dna_makes_the_individual: drop premise "twins"
theorem E7_unique_dna_makes_the_individual_control
    (SameGenome : Being -> Being -> Prop)
    (twinA twinB : Being)
    (claim : forall x y, SameGenome x y -> x = y)
    (two : Not (twinA = twinB)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL L5.4 E8_union_of_gametes_criterion: drop premise "beingIsOrganism"
theorem E8_union_of_gametes_criterion_control
    (FromUnionOfGametes Organism HumanBeing : Being -> Prop)
    (mole : Being)
    (claim : forall x, FromUnionOfGametes x -> HumanBeing x)
    (fromUnion : FromUnionOfGametes mole)
    (notOrganism : Not (Organism mole)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Phase1Errors

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

-- CONTROL L5.5 A8_your_mother_proves_too_much: drop premise "hCP"
theorem A8_your_mother_proves_too_much_control
    (PreventsAValuedExistence Permissible : Act -> Prop)
    (contraception : Act)
    (G : forall a, PreventsAValuedExistence a -> Not (Permissible a))
    (hC : PreventsAValuedExistence contraception) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Arguments

end Abortion
