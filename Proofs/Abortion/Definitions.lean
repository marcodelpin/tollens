/-
  Definitions first: what "homicide" and "human being" mean, and what follows.
  Lean 4, core only.

  Lean PROVES only the logical steps. Biological facts and moral theses enter as
  declared PREMISES: Lean cannot prove them, it shows which ones carry the weight.
-/

namespace Definitions

section Homicide

variable {Being Act : Type}

/-- The definition used here: homicide is the killing of a human
    being, with no moral judgement inside it. Whether it is justified (self-defence,
    war, a lawful sentence) is a SEPARATE predicate. Same structure as the Italian
    penal code: art. 575 defines the fact, arts. 51-52 the justifications. -/
def Homicide (Kills : Act -> Prop) (HumanBeing : Being -> Prop) (victim : Act -> Being)
    (a : Act) : Prop :=
  Kills a /\ HumanBeing (victim a)

/-- H1 (VALID) Abortion is homicide in this sense, given the two premises: it kills,
    and what it kills is a human being (the biological premise, part B). -/
theorem H1_abortion_is_homicide
    (Kills : Act -> Prop) (HumanBeing : Being -> Prop) (victim : Act -> Being) (abortion : Act)
    (kills : Kills abortion) (human : HumanBeing (victim abortion)) :
    Homicide Kills HumanBeing victim abortion :=
  And.intro kills human

/-- H2 (INVALID) "It is homicide, so it is not justified." The neutral definition
    does NOT carry the condemnation: countermodel = a homicide that is justified,
    as self-defence is. So H1 settles the FACT; whether abortion is justified needs
    its own argument (A1, A2, A9 against; B2, B3 for). -/
theorem H2_homicide_does_not_imply_unjustified :
    Not (forall (Being Act : Type) (Kills : Act -> Prop) (HumanBeing : Being -> Prop)
      (victim : Act -> Being) (Justified : Act -> Prop) (a : Act),
      Homicide Kills HumanBeing victim a -> Not (Justified a)) := by
  intro h
  exact h Unit Unit (fun _ => True) (fun _ => True) (fun _ => ()) (fun _ => True) ()
    (And.intro trivial trivial) trivial

end Homicide

section Biology

variable {Being : Type}

/-- B1 (VALID) With the ORGANISM criterion (a human being = a living human organism
    developing by itself), a gamete is not a human being. Premise: a gamete is not
    an organism (biology). -/
theorem B1_gamete_is_not_a_human_being
    (HumanBeing LivingHumanOrganism : Being -> Prop) (gamete : Being)
    (criterion : forall x, HumanBeing x <-> LivingHumanOrganism x)
    (notOrganism : Not (LivingHumanOrganism gamete)) :
    Not (HumanBeing gamete) :=
  fun h => notOrganism ((criterion gamete).mp h)

/-- B2 (INCONSISTENT) "A full human genome makes a human being" cannot be the
    criterion: a skin cell has the full genome and is not an organism. -/
theorem B2_genome_criterion_fails
    (HumanBeing LivingHumanOrganism FullHumanGenome : Being -> Prop) (skinCell : Being)
    (genomeCriterion : forall x, FullHumanGenome x -> HumanBeing x)
    (beingIsOrganism : forall x, HumanBeing x -> LivingHumanOrganism x)
    (full : FullHumanGenome skinCell) (notOrganism : Not (LivingHumanOrganism skinCell)) :
    False :=
  notOrganism (beingIsOrganism skinCell (genomeCriterion skinCell full))

/-- B3 (INCONSISTENT) "Every product of the union of gametes is a human being" cannot
    be the criterion either: a complete hydatidiform mole comes from a fertilization
    and is not an organism. -/
theorem B3_union_not_sufficient
    (HumanBeing LivingHumanOrganism FromUnionOfGametes : Being -> Prop) (mole : Being)
    (unionCriterion : forall x, FromUnionOfGametes x -> HumanBeing x)
    (beingIsOrganism : forall x, HumanBeing x -> LivingHumanOrganism x)
    (fromUnion : FromUnionOfGametes mole) (notOrganism : Not (LivingHumanOrganism mole)) :
    False :=
  notOrganism (beingIsOrganism mole (unionCriterion mole fromUnion))

/-- B4 (INCONSISTENT, on a HYPOTHETICAL premise) "Only a product of the union of
    gametes is a human being" fails for a human clone (somatic nuclear transfer):
    an organism with no union of gametes. No human clone exists: the premise
    `cloneIsOrganism` is hypothetical, and shows what the criterion would imply. -/
theorem B4_union_not_necessary
    (HumanBeing LivingHumanOrganism FromUnionOfGametes : Being -> Prop) (clone : Being)
    (onlyUnion : forall x, HumanBeing x -> FromUnionOfGametes x)
    (criterion : forall x, HumanBeing x <-> LivingHumanOrganism x)
    (cloneIsOrganism : LivingHumanOrganism clone) (noUnion : Not (FromUnionOfGametes clone)) :
    False :=
  noUnion (onlyUnion clone ((criterion clone).mpr cloneIsOrganism))

end Biology

/- ===================================================================
   Part C - boundaries. OrganismAt t = "a living human organism exists at time t".
   =================================================================== -/

/-- C1 (VALID, pure logic) For ANY yes/no property that is false at the start and
    true later, there is a first step where it switches on. So "no line exists" is
    false for every predicate, personhood included: the question is never WHETHER
    a boundary exists but WHICH ONE and WHY. -/
theorem C1_a_transition_exists (P : Nat -> Prop) [DecidablePred P] (n : Nat)
    (start : Not (P 0)) (later : P n) :
    Exists (fun k => k < n /\ Not (P k) /\ P (k + 1)) := by
  induction n with
  | zero => exact absurd later start
  | succ m ih =>
    by_cases hm : P m
    case pos =>
      cases ih hm with
      | intro k hk => exact Exists.intro k (And.intro (Nat.lt_succ_of_lt hk.1) hk.2)
    case neg =>
      exact Exists.intro m (And.intro (Nat.lt_succ_self m) (And.intro hm later))

theorem upward_closed (P : Nat -> Prop) (stays : forall n, P n -> P (n + 1)) :
    forall d a, P a -> P (a + d) := by
  intro d
  induction d with
  | zero => intro a h; exact h
  | succ d ih => intro a h; exact stays (a + d) (ih a h)

/-- C2 (VALID) If the property never switches off again (an organism, once it
    exists, is the same organism until death), the switching step is UNIQUE: there
    is no zone where it is "partly" there. -/
theorem C2_transition_is_unique (P : Nat -> Prop) (stays : forall n, P n -> P (n + 1))
    (k j : Nat) (hk : Not (P k)) (hk1 : P (k + 1)) (hj : Not (P j)) (hj1 : P (j + 1)) :
    k = j := by
  have up := upward_closed P stays
  by_cases hlt : k < j
  case pos =>
    have e : j = (k + 1) + (j - (k + 1)) := by omega
    have pj : P j := by rw [e]; exact up (j - (k + 1)) (k + 1) hk1
    exact absurd pj hj
  case neg =>
    by_cases hgt : j < k
    case pos =>
      have e : k = (j + 1) + (k - (j + 1)) := by omega
      have pk : P k := by rw [e]; exact up (k - (j + 1)) (j + 1) hj1
      exact absurd pk hk
    case neg => omega

/-- C3 (VALID) The biological premise: the organism exists exactly from
    the completion of fertilization `tf` on. Then the ONE transition is at `tf`. -/
theorem C3_the_boundary_is_fertilization (OrganismAt : Nat -> Prop) (tf : Nat)
    (biology : forall t, OrganismAt t <-> tf <= t)
    (k : Nat) (hk : Not (OrganismAt k)) (hk1 : OrganismAt (k + 1)) :
    k + 1 = tf := by
  have a : Not (tf <= k) := fun h => hk ((biology k).mpr h)
  have b : tf <= k + 1 := (biology (k + 1)).mp hk1
  omega

/-- C4 (VALID) Add the MORAL premise of argument A1: "being a person = being a human
    organism". Then personhood begins at fertilization too: a non-arbitrary line.
    Without `personIsOrganism` the step is not available, and that premise is the
    contested one (one can accept C3 and reject C4's premise). -/
theorem C4_personhood_at_fertilization (OrganismAt PersonAt : Nat -> Prop) (tf : Nat)
    (biology : forall t, OrganismAt t <-> tf <= t)
    (personIsOrganism : forall t, PersonAt t <-> OrganismAt t)
    (k : Nat) (hk : Not (PersonAt k)) (hk1 : PersonAt (k + 1)) :
    k + 1 = tf :=
  C3_the_boundary_is_fertilization OrganismAt tf biology k
    (fun h => hk ((personIsOrganism k).mpr h)) ((personIsOrganism (k + 1)).mp hk1)

/-- C5 (INVALID) Biology alone does not fix personhood: a countermodel where the
    organism begins at fertilization (time 1) and personhood at a later time (5).
    C3 holds there and C4's conclusion fails: the gap is the moral premise. -/
theorem C5_biology_alone_does_not_fix_personhood :
    Not (forall (OrganismAt PersonAt : Nat -> Prop) (tf : Nat),
      (forall t, OrganismAt t <-> tf <= t) ->
      forall k, Not (PersonAt k) -> PersonAt (k + 1) -> k + 1 = tf) := by
  intro h
  have r := h (fun t => 1 <= t) (fun t => 5 <= t) 1 (fun _ => Iff.rfl) 4
    (by omega) (by omega)
  omega

end Definitions
