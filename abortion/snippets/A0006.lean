/-
  A0006 (was C1) - "Not a human being", "cluster of cells", "part of her body", "potential life", "parasite"
  Verdict: INCONSISTENT with phase-1 facts

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0006.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase1Errors

variable {Being : Type}

-- E1_just_a_cluster_of_cells (INCONSISTENT). One line per hypothesis, what it means:
--   claim [fact]: the claim: whatever is a cluster of cells is not a human being
--   adultIsCells [fact]: an adult is a cluster of cells too
--   adultIsHuman [fact]: an adult is a human being
/-- E1 "It is just a cluster of cells, so it is not a human being": INCONSISTENT.
    An adult is a cluster of cells too. Being made of cells does not exclude being
    an organism. Correct: the embryo is a human organism made of few cells. -/
theorem E1_just_a_cluster_of_cells
    (ClusterOfCells HumanBeing : Being -> Prop) (adult : Being)
    (claim : forall x, ClusterOfCells x -> Not (HumanBeing x))
    (adultIsCells : ClusterOfCells adult) (adultIsHuman : HumanBeing adult) :
    False :=
  claim adult adultIsCells adultIsHuman

-- E2_part_of_her_body (INCONSISTENT). One line per hypothesis, what it means:
--   organismNotPart [fact]: no organism is a part of another distinct organism
--   embryoOrganism [fact]: the embryo is an organism
--   womanOrganism [fact]: the woman is an organism
--   distinct [fact]: embryo and woman are distinct
--   claim [fact]: the claim: the embryo is a part of the woman
/-- E2 "It is part of the woman's body": INCONSISTENT with two biological premises:
    the embryo is an organism (Definitions.C3), and no organism is a part (an organ)
    of another organism. It lives INSIDE her body and depends on it: location and
    dependence are not parthood. -/
theorem E2_part_of_her_body
    (Organism : Being -> Prop) (PartOf : Being -> Being -> Prop) (embryo woman : Being)
    (organismNotPart : forall x y, Organism x -> Organism y -> Not (x = y) -> Not (PartOf x y))
    (embryoOrganism : Organism embryo) (womanOrganism : Organism woman)
    (distinct : Not (embryo = woman))
    (claim : PartOf embryo woman) :
    False :=
  organismNotPart embryo woman embryoOrganism womanOrganism distinct claim

-- E3_potential_life (INCONSISTENT). One line per hypothesis, what it means:
--   alive [fact]: the embryo is alive
--   claim [fact]: the claim: the embryo is not (yet) alive
/-- E3 "It is a potential life": INCONSISTENT with the embryo being alive. A potential
    X is something that is NOT yet X. Correct: an ACTUAL human life, a potential
    adult (as a child is a potential adult). -/
theorem E3_potential_life
    (Alive : Being -> Prop) (embryo : Being)
    (alive : Alive embryo)
    (claim : Not (Alive embryo)) :
    False :=
  claim alive

-- E4_life_begins_at_birth (INCONSISTENT). One line per hypothesis, what it means:
--   before [fact]: day t is before birth
--   claim [fact]: the claim: nothing is alive before birth
--   fetusAlive [fact]: the fetus is alive at day t (it grows, metabolises, moves)
/-- E4 "Life begins at birth": INCONSISTENT. The fetus is alive before birth (it
    grows, metabolises, moves). Correct: birth changes where it lives and how it
    breathes, not whether it lives. Time in days, birth at `birth`. -/
theorem E4_life_begins_at_birth
    (AliveAt : Nat -> Prop) (birth t : Nat) (before : t < birth)
    (claim : forall s, s < birth -> Not (AliveAt s))
    (fetusAlive : AliveAt t) :
    False :=
  claim t before fetusAlive

-- E5_parasite (VALID). One line per hypothesis, what it means:
--   definition [definition]: a parasite is an organism of ANOTHER species than its host
--   sameSpecies [fact]: embryo and mother are of the same species
/-- E5 "It is a parasite": FALSE by the biological definition. A parasite is an
    organism of ANOTHER species living at a host's expense; mother and embryo are of
    the same species. (VALID derivation of the negation.) -/
theorem E5_parasite
    (Species : Type) (speciesOf : Being -> Species) (Parasite : Being -> Being -> Prop)
    (embryo mother : Being)
    (definition : forall x h, Parasite x h -> Not (speciesOf x = speciesOf h))
    (sameSpecies : speciesOf embryo = speciesOf mother) :
    Not (Parasite embryo mother) :=
  fun hp => definition embryo mother hp sameSpecies

end Phase1Errors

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

namespace NotYetHuman

variable {Being Act : Type}

/- Homicide is the definition of Definitions.lean (`Definitions.Homicide`): the killing of a
   human being, here with a human being = a living human organism (`HumanOrganism`). -/
open Definitions (Homicide)

-- N2_claim_vs_biological_definition (INCONSISTENT). One line per hypothesis, what it means:
--   claim [definition]: the claim: killing a being that lacks P is not homicide
--   kills [fact]: the act kills
--   organism [fact]: the victim is a human organism (so a human being by the biological definition)
--   lacksP [fact]: the victim lacks P
/-- N2 (INCONSISTENT) "Lacking P, it is not homicide" + the biological definition +
    the facts (it kills a human organism lacking P). -/
theorem N2_claim_vs_biological_definition
    (Kills : Act -> Prop) (HumanOrganism P : Being -> Prop) (victim : Act -> Being) (a : Act)
    (claim : forall b, Kills b -> Not (P (victim b)) -> Not (Homicide Kills HumanOrganism victim b))
    (kills : Kills a) (organism : HumanOrganism (victim a)) (lacksP : Not (P (victim a))) :
    False :=
  claim a kills lacksP (And.intro kills organism)

-- N4_not_yet_human_as_biology (INCONSISTENT). One line per hypothesis, what it means:
--   speciesFixed [fact]: an individual keeps its species at every time
--   notYet [fact]: the claim: early on the individual is not of the human species
--   laterHuman [fact]: later the same individual is of the human species
/-- N4 (INCONSISTENT) Read as a BIOLOGICAL claim ("not yet of the human species"),
    it contradicts two premises: the individual is the same throughout (the
    sameness premise) and an organism does not change species during its life. -/
theorem N4_not_yet_human_as_biology
    (Species : Type) (human : Species) (speciesAt : Being -> Nat -> Species)
    (individual : Being) (early late : Nat)
    (speciesFixed : forall x t s, speciesAt x t = speciesAt x s)
    (notYet : Not (speciesAt individual early = human))
    (laterHuman : speciesAt individual late = human) :
    False :=
  notYet ((speciesFixed individual early late).trans laterHuman)

end NotYetHuman

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase1Errors.E1_just_a_cluster_of_cells
#print axioms Phase1Errors.E2_part_of_her_body
#print axioms Phase1Errors.E3_potential_life
#print axioms Phase1Errors.E4_life_begins_at_birth
#print axioms Phase1Errors.E5_parasite
#print axioms NotYetHuman.N2_claim_vs_biological_definition
#print axioms NotYetHuman.N4_not_yet_human_as_biology
