/-
  NEGATIVE CONTROL for A0006 (was C1) - "Not a human being", "cluster of cells", "part of her body", "potential life", "parasite"

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Definitions

variable {Being Act : Type}

/-- The definition used here: homicide is the killing of a human
    being, with no moral judgement inside it. Whether it is justified (self-defence,
    war, a lawful sentence) is a SEPARATE predicate. Same structure as the Italian
    penal code: art. 575 defines the fact, arts. 51-52 the justifications. -/
def Homicide (Kills : Act -> Prop) (HumanBeing : Being -> Prop) (victim : Act -> Being)
    (a : Act) : Prop :=
  Kills a /\ HumanBeing (victim a)

end Definitions

namespace Phase1Errors

variable {Being : Type}

theorem E1_just_a_cluster_of_cells_twin
    (ClusterOfCells HumanBeing : Being -> Prop)
    (adult : Being)
    (claim : forall x, ClusterOfCells x -> Not (HumanBeing x))
    (adultIsCells : ClusterOfCells adult)
    (adultIsHuman : HumanBeing adult) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

theorem E2_part_of_her_body_twin
    (Organism : Being -> Prop)
    (PartOf : Being -> Being -> Prop)
    (embryo woman : Being)
    (organismNotPart : forall x y, Organism x -> Organism y -> Not (x = y) -> Not (PartOf x y))
    (embryoOrganism : Organism embryo)
    (womanOrganism : Organism woman)
    (distinct : Not (embryo = woman))
    (claim : PartOf embryo woman) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

theorem E3_potential_life_twin
    (Alive : Being -> Prop)
    (embryo : Being)
    (alive : Alive embryo)
    (claim : Not (Alive embryo)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

theorem E4_life_begins_at_birth_twin
    (AliveAt : Nat -> Prop)
    (birth t : Nat)
    (before : t < birth)
    (claim : forall s, s < birth -> Not (AliveAt s))
    (fetusAlive : AliveAt t) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

theorem E5_parasite_twin
    (Species : Type)
    (speciesOf : Being -> Species)
    (Parasite : Being -> Being -> Prop)
    (embryo mother : Being)
    (definition : forall x h, Parasite x h -> Not (speciesOf x = speciesOf h))
    (sameSpecies : speciesOf embryo = speciesOf mother) :
    Not (Parasite embryo mother) := by
  first | assumption | trivial | grind | simp_all | omega

end Phase1Errors

namespace NotYetHuman

variable {Being Act : Type}

open Definitions (Homicide)

theorem N2_claim_vs_biological_definition_twin
    (Kills : Act -> Prop)
    (HumanOrganism P : Being -> Prop)
    (victim : Act -> Being)
    (a : Act)
    (claim : forall b, Kills b -> Not (P (victim b)) -> Not (Homicide Kills HumanOrganism victim b))
    (kills : Kills a)
    (organism : HumanOrganism (victim a))
    (lacksP : Not (P (victim a))) :
    False := by
  first | grind | simp_all [Homicide]

theorem N4_not_yet_human_as_biology_twin
    (Species : Type)
    (human : Species)
    (speciesAt : Being -> Nat -> Species)
    (individual : Being)
    (early late : Nat)
    (speciesFixed : forall x t s, speciesAt x t = speciesAt x s)
    (notYet : Not (speciesAt individual early = human))
    (laterHuman : speciesAt individual late = human) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end NotYetHuman

namespace Phase1Errors

variable {Being : Type}

-- CONTROL C1.1 E1_just_a_cluster_of_cells: drop premise "adultIsCells"
theorem E1_just_a_cluster_of_cells_control
    (ClusterOfCells HumanBeing : Being -> Prop)
    (adult : Being)
    (claim : forall x, ClusterOfCells x -> Not (HumanBeing x))
    (adultIsHuman : HumanBeing adult) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C1.2 E2_part_of_her_body: drop premise "organismNotPart"
theorem E2_part_of_her_body_control
    (Organism : Being -> Prop)
    (PartOf : Being -> Being -> Prop)
    (embryo woman : Being)
    (embryoOrganism : Organism embryo)
    (womanOrganism : Organism woman)
    (distinct : Not (embryo = woman))
    (claim : PartOf embryo woman) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C1.3 E3_potential_life: drop premise "alive"
theorem E3_potential_life_control
    (Alive : Being -> Prop)
    (embryo : Being)
    (claim : Not (Alive embryo)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C1.4 E4_life_begins_at_birth: drop premise "fetusAlive"
theorem E4_life_begins_at_birth_control
    (AliveAt : Nat -> Prop)
    (birth t : Nat)
    (before : t < birth)
    (claim : forall s, s < birth -> Not (AliveAt s)) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C1.5 E5_parasite: drop premise "sameSpecies"
theorem E5_parasite_control
    (Species : Type)
    (speciesOf : Being -> Species)
    (Parasite : Being -> Being -> Prop)
    (embryo mother : Being)
    (definition : forall x h, Parasite x h -> Not (speciesOf x = speciesOf h)) :
    Not (Parasite embryo mother) := by
  first | assumption | trivial | grind | simp_all | omega

end Phase1Errors

namespace NotYetHuman

variable {Being Act : Type}

open Definitions (Homicide)

-- CONTROL C1.6 N2_claim_vs_biological_definition: drop premise "organism"
theorem N2_claim_vs_biological_definition_control
    (Kills : Act -> Prop)
    (HumanOrganism P : Being -> Prop)
    (victim : Act -> Being)
    (a : Act)
    (claim : forall b, Kills b -> Not (P (victim b)) -> Not (Homicide Kills HumanOrganism victim b))
    (kills : Kills a)
    (lacksP : Not (P (victim a))) :
    False := by
  first | grind | simp_all [Homicide]

-- CONTROL C1.7 N4_not_yet_human_as_biology: drop premise "speciesFixed"
theorem N4_not_yet_human_as_biology_control
    (Species : Type)
    (human : Species)
    (speciesAt : Being -> Nat -> Species)
    (individual : Being)
    (early late : Nat)
    (notYet : Not (speciesAt individual early = human))
    (laterHuman : speciesAt individual late = human) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end NotYetHuman
