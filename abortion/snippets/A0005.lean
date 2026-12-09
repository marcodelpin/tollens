/-
  A0005 (was L5) - Arguments: "life begins at conception" (literal), "unique DNA", "union of gametes", "if your mother had aborted you"
  Verdict: INCONSISTENT as stated (A8 only together with the premise that contraception is
  permissible)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0005.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase1Errors

variable {Being : Type}

-- E6_life_begins_at_conception (INCONSISTENT). One line per hypothesis, what it means:
--   before [fact]: time t is before conception
--   claim [fact]: the claim: nothing in the line of descent is alive before conception
--   gameteAlive [fact]: the gametes are alive at time t (egg and sperm are living cells)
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

-- E6b_the_life_of_this_organism_begins_at_conception (VALID). One line per hypothesis, what it means:
--   biology [fact]: the organism exists exactly from fertilization on
--   aliveWhileItExists [fact]: an organism is alive for as long as it exists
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

-- E7_unique_dna_makes_the_individual (INCONSISTENT). One line per hypothesis, what it means:
--   claim [fact]: the claim: same genome implies same individual
--   twins [fact]: identical twins share the same genome
--   two [fact]: the twins are two different individuals
/-- E7 "A unique DNA makes a new individual": INCONSISTENT. Identical twins share
    the same genome and are two individuals. Correct: the individual is the
    organism, not the genome (Definitions.B2, the skin cell, fails the same way). -/
theorem E7_unique_dna_makes_the_individual
    (SameGenome : Being -> Being -> Prop) (twinA twinB : Being)
    (claim : forall x y, SameGenome x y -> x = y)
    (twins : SameGenome twinA twinB) (two : Not (twinA = twinB)) :
    False :=
  two (claim twinA twinB twins)

-- E8_union_of_gametes_criterion (INCONSISTENT). One line per hypothesis, what it means:
--   claim [fact]: the claim: every product of the union of gametes is a human being
--   beingIsOrganism [definition]: a human being is an organism
--   fromUnion [fact]: the mole comes from a union of gametes
--   notOrganism [fact]: the mole is not an organism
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

end Phase1Errors

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

-- A8_your_mother_proves_too_much (INCONSISTENT). One line per hypothesis, what it means:
--   G [moral premise]: an act that prevents a valued existence is not permissible
--   hC [fact]: contraception prevents a valued existence
--   hCP [moral premise]: contraception is permissible
/-- A8 (against-side) "If your mother had aborted you, you would not exist."
    The principle it needs, "an act that prevents a valued existence is wrong",
    condemns contraception too: holding it together with "contraception is
    permissible" is INCONSISTENT. -/
theorem A8_your_mother_proves_too_much
    (PreventsAValuedExistence Permissible : Act -> Prop) (contraception : Act)
    (G : forall a, PreventsAValuedExistence a -> Not (Permissible a))
    (hC : PreventsAValuedExistence contraception)
    (hCP : Permissible contraception) :
    False :=
  G contraception hC hCP

end Arguments

end Abortion

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase1Errors.E6_life_begins_at_conception
#print axioms Phase1Errors.E6b_the_life_of_this_organism_begins_at_conception
#print axioms Phase1Errors.E7_unique_dna_makes_the_individual
#print axioms Phase1Errors.E8_union_of_gametes_criterion
#print axioms Abortion.A8_your_mother_proves_too_much
