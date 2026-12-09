/-
  PHASE 1 errors: mistakes about FACTS and TERMS, made before any moral question.
  Lean 4, core only.

  Phase 1 = what the being is (biology, definitions). Phase 2 = whether killing it
  is justified (Abortion.lean). An error in phase 1 makes every phase-2 argument
  built on it unsound, whichever side it serves.

  Every entry: the claim as people make it, the biological premises it collides
  with (declared, not proved: they come from standard biology and embryology),
  and the verdict. The correct phase-1 statement follows each error.
-/

namespace Phase1Errors

variable {Being : Type}

/- ===================== errors made on the pro-choice side ===================== -/

/-- E1 "It is just a cluster of cells, so it is not a human being": INCONSISTENT.
    An adult is a cluster of cells too. Being made of cells does not exclude being
    an organism. Correct: the embryo is a human organism made of few cells. -/
theorem E1_just_a_cluster_of_cells
    (ClusterOfCells HumanBeing : Being -> Prop) (adult : Being)
    (claim : forall x, ClusterOfCells x -> Not (HumanBeing x))
    (adultIsCells : ClusterOfCells adult) (adultIsHuman : HumanBeing adult) :
    False :=
  claim adult adultIsCells adultIsHuman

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

/-- E3 "It is a potential life": INCONSISTENT with the embryo being alive. A potential
    X is something that is NOT yet X. Correct: an ACTUAL human life, a potential
    adult (as a child is a potential adult). -/
theorem E3_potential_life
    (Alive : Being -> Prop) (embryo : Being)
    (alive : Alive embryo)
    (claim : Not (Alive embryo)) :
    False :=
  claim alive

/-- E4 "Life begins at birth": INCONSISTENT. The fetus is alive before birth (it
    grows, metabolises, moves). Correct: birth changes where it lives and how it
    breathes, not whether it lives. Time in days, birth at `birth`. -/
theorem E4_life_begins_at_birth
    (AliveAt : Nat -> Prop) (birth t : Nat) (before : t < birth)
    (claim : forall s, s < birth -> Not (AliveAt s))
    (fetusAlive : AliveAt t) :
    False :=
  claim t before fetusAlive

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

/- ===================== errors made on the pro-life side ===================== -/

/-- E6 "Life begins at conception" is AMBIGUOUS. Reading (a), "nothing in the line of
    descent is alive before conception", is INCONSISTENT: egg and sperm are alive
    cells. Reading (b), "the life of THIS new human being begins at conception", is
    VALID: see E6b. A refutation of (a) leaves (b) untouched. -/
theorem E6_life_begins_at_conception
    (AliveAt : Nat -> Prop) (conception t : Nat) (before : t < conception)
    (claim : forall s, s < conception -> Not (AliveAt s))
    (gameteAlive : AliveAt t) :
    False :=
  claim t before gameteAlive

/-- E6b (VALID) Reading (b), the argument: the organism exists exactly from
    fertilization `tf` on, and an organism is alive for as long as it exists; so the
    life of this organism begins exactly at `tf`. Scope: `biology` as encoded gives the
    organism no end, so the conclusion also says it is alive at every time after `tf`;
    only the start (not alive before `tf`, alive at `tf`) is the claim of reading (b),
    not that the organism remains alive. -/
theorem E6b_the_life_of_this_organism_begins_at_conception
    (OrganismAt LifeOfThisOrganismAt : Nat -> Prop) (tf : Nat)
    (biology : forall t, OrganismAt t <-> tf <= t)
    (aliveWhileItExists : forall t, LifeOfThisOrganismAt t <-> OrganismAt t) :
    forall t, LifeOfThisOrganismAt t <-> tf <= t :=
  fun t => (aliveWhileItExists t).trans (biology t)

/-- E7 "A unique DNA makes a new individual": INCONSISTENT. Identical twins share
    the same genome and are two individuals. Correct: the individual is the
    organism, not the genome (Definitions.B2, the skin cell, fails the same way). -/
theorem E7_unique_dna_makes_the_individual
    (SameGenome : Being -> Being -> Prop) (twinA twinB : Being)
    (claim : forall x y, SameGenome x y -> x = y)
    (twins : SameGenome twinA twinB) (two : Not (twinA = twinB)) :
    False :=
  two (claim twinA twinB twins)

/-- E8 "Every product of the union of gametes is a human being": INCONSISTENT, the
    complete hydatidiform mole (Definitions.B3). Correct: "a living human organism",
    which most products of fertilization are and a mole is not. -/
theorem E8_union_of_gametes_criterion
    (FromUnionOfGametes Organism HumanBeing : Being -> Prop) (mole : Being)
    (claim : forall x, FromUnionOfGametes x -> HumanBeing x)
    (beingIsOrganism : forall x, HumanBeing x -> Organism x)
    (fromUnion : FromUnionOfGametes mole) (notOrganism : Not (Organism mole)) :
    False :=
  notOrganism (beingIsOrganism mole (claim mole fromUnion))

/- ===================== what phase 1 establishes ===================== -/

/-- P1 (VALID) The phase-1 conclusion, from the declared biological premises:
    the embryo is a living organism of the human species, distinct from the mother.
    Premises: offspring of human parents are of the human species; the embryo is an
    organism; it is distinct from the mother. Nothing moral is assumed. -/
theorem P1_phase_one_conclusion
    (Species : Type) (human : Species) (speciesOf : Being -> Species)
    (Organism Alive : Being -> Prop) (OffspringOf : Being -> Being -> Being -> Prop)
    (embryo mother father : Being)
    (inheritance : forall x p q, OffspringOf x p q -> speciesOf p = human ->
      speciesOf q = human -> speciesOf x = human)
    (offspring : OffspringOf embryo mother father)
    (motherHuman : speciesOf mother = human) (fatherHuman : speciesOf father = human)
    (organism : Organism embryo) (alive : Alive embryo) (distinct : Not (embryo = mother)) :
    Organism embryo /\ Alive embryo /\ speciesOf embryo = human /\ Not (embryo = mother) :=
  And.intro organism (And.intro alive
    (And.intro (inheritance embryo mother father offspring motherHuman fatherHuman) distinct))

end Phase1Errors
