/-
  NEGATIVE CONTROL for A0100 (was S1) - Arrow's theorem, 2 voters and 3 alternatives

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed, or the
  positive form of a countermodel, or an added premise a model violates.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace SocialChoice.Arrow

/-! ## Premise shapes, generic in voters `V`, alternatives `A`, individual preferences `R`

  A profile is a function `V -> R` (one preference per voter). A social welfare function `F`
  maps a profile to a social relation: `F P x y = true` means "society strictly prefers x to y".
  `pref r x y = true` means "the voter with preference r strictly prefers x to y".
  `D` is the set of profiles the rule must handle (its domain). -/

section Premises
variable {V A R : Type}

/-- [definition] Unrestricted domain: the rule must handle every profile. -/
def Unrestricted (D : (V -> R) -> Prop) : Prop := forall P, D P

/-- [definition] Weak Pareto (unanimity): if every voter strictly prefers x to y, so does society. -/
def WeakPareto (pref : R -> A -> A -> Bool) (D : (V -> R) -> Prop)
    (F : (V -> R) -> A -> A -> Bool) : Prop :=
  forall P, D P -> forall x y, (forall i, pref (P i) x y = true) -> F P x y = true

/-- [definition] Independence of irrelevant alternatives: if every voter ranks x against y the
    same way in two profiles, society ranks x against y the same way in both. -/
def IIA (pref : R -> A -> A -> Bool) (D : (V -> R) -> Prop)
    (F : (V -> R) -> A -> A -> Bool) : Prop :=
  forall P Q, D P -> D Q -> forall x y,
    (forall i, pref (P i) x y = pref (Q i) x y) -> F P x y = F Q x y

/-- [definition] The social relation is complete: of two different alternatives, one is preferred. -/
def Complete (D : (V -> R) -> Prop) (F : (V -> R) -> A -> A -> Bool) : Prop :=
  forall P, D P -> forall x y, Not (x = y) -> F P x y = true \/ F P y x = true

/-- [definition] The social relation is asymmetric: x over y excludes y over x. -/
def Asymmetric (D : (V -> R) -> Prop) (F : (V -> R) -> A -> A -> Bool) : Prop :=
  forall P, D P -> forall x y, F P x y = true -> F P y x = false

/-- [definition] The social relation is transitive. -/
def Transitive (D : (V -> R) -> Prop) (F : (V -> R) -> A -> A -> Bool) : Prop :=
  forall P, D P -> forall x y z, F P x y = true -> F P y z = true -> F P x z = true

/-- [definition] Voter i is a dictator: every strict preference of i is the social preference. -/
def Dictator (pref : R -> A -> A -> Bool) (D : (V -> R) -> Prop)
    (F : (V -> R) -> A -> A -> Bool) (i : V) : Prop :=
  forall P, D P -> forall x y, pref (P i) x y = true -> F P x y = true

/-- [definition] Non-dictatorship: no voter is a dictator. -/
def NonDictatorship (pref : R -> A -> A -> Bool) (D : (V -> R) -> Prop)
    (F : (V -> R) -> A -> A -> Bool) : Prop :=
  forall i, Not (Dictator pref D F i)

end Premises

/-! ## Three alternatives, strict rankings, two voters -/

/-- Three alternatives. -/
inductive Alt where
  | a
  | b
  | c
  deriving DecidableEq

/-- The six strict rankings of three alternatives (strict linear orders), named by their order
    from first to last: `abc` is a > b > c. -/
inductive Ranking where
  | abc
  | acb
  | bac
  | bca
  | cab
  | cba
  deriving DecidableEq

/-- Two voters. -/
inductive Voter where
  | v1
  | v2
  deriving DecidableEq

/-- Position of an alternative in a ranking, 0 = first. -/
def Ranking.pos : Ranking -> Alt -> Nat
  | .abc, .a => 0 | .abc, .b => 1 | .abc, .c => 2
  | .acb, .a => 0 | .acb, .c => 1 | .acb, .b => 2
  | .bac, .b => 0 | .bac, .a => 1 | .bac, .c => 2
  | .bca, .b => 0 | .bca, .c => 1 | .bca, .a => 2
  | .cab, .c => 0 | .cab, .a => 1 | .cab, .b => 2
  | .cba, .c => 0 | .cba, .b => 1 | .cba, .a => 2

/-- A voter with ranking r strictly prefers x to y. -/
def Ranking.prefers (r : Ranking) (x y : Alt) : Bool := decide (r.pos x < r.pos y)

/-- Quantifiers over the finite types are decided by listing the cases. -/
instance (p : Alt -> Prop) [DecidablePred p] : Decidable (forall x, p x) :=
  decidable_of_iff (p .a /\ p .b /\ p .c)
    (Iff.intro (fun h x => by cases x <;> simp [h]) (fun h => And.intro (h _) (And.intro (h _) (h _))))

instance (p : Ranking -> Prop) [DecidablePred p] : Decidable (forall x, p x) :=
  decidable_of_iff (p .abc /\ p .acb /\ p .bac /\ p .bca /\ p .cab /\ p .cba)
    (Iff.intro (fun h x => by cases x <;> simp [h])
      (fun h => And.intro (h _) (And.intro (h _) (And.intro (h _) (And.intro (h _) (And.intro (h _) (h _)))))))

instance (p : Voter -> Prop) [DecidablePred p] : Decidable (forall x, p x) :=
  decidable_of_iff (p .v1 /\ p .v2)
    (Iff.intro (fun h x => by cases x <;> simp [h]) (fun h => And.intro (h _) (h _)))

/-- A profile of two voters. -/
abbrev Profile := Voter -> Ranking

/-- The profile in which voter 1 has ranking r1 and voter 2 has ranking r2. -/
def prof (r1 r2 : Ranking) : Profile
  | .v1 => r1
  | .v2 => r2

/-! ## The finite core: a rule with all five premises below is a table of six bits

  What is proved (`rule_eq_tab`): a rule on the unrestricted domain that is complete, asymmetric,
  weakly Paretian and satisfies IIA equals the table read off it at six profiles. Under IIA the
  social ranking of a pair depends only on the two voters' rankings of that pair. Under weak
  Pareto and asymmetry the unanimous cases are fixed, so for each of the pairs (a,b), (b,c), (a,c)
  only two values are free: `u` = society puts the first over the second when voter 1 does and
  voter 2 does not, `w` = the same when voter 2 does and voter 1 does not. Completeness is needed
  for the reverse direction of a pair (`social_flip`): IIA, weak Pareto and asymmetry alone do not
  fix it (the unanimity relation of A0109 satisfies those three and leaves a pair unranked when
  the voters disagree). -/

/-- The six free values of a pairwise rule for two voters and three alternatives. -/
structure Tab where
  uab : Bool
  wab : Bool
  ubc : Bool
  wbc : Bool
  uac : Bool
  wac : Bool

/-- Society on a pair, from the two voters' bits and the pair's free values u, w. -/
def pairVal (u w b1 b2 : Bool) : Bool :=
  match b1, b2 with
  | true, true => true
  | false, false => false
  | true, false => u
  | false, true => w

/-- The social relation the table produces at the profile (r1, r2). -/
def Tab.soc (t : Tab) (r1 r2 : Ranking) : Alt -> Alt -> Bool
  | .a, .b => pairVal t.uab t.wab (r1.prefers .a .b) (r2.prefers .a .b)
  | .b, .a => !pairVal t.uab t.wab (r1.prefers .a .b) (r2.prefers .a .b)
  | .b, .c => pairVal t.ubc t.wbc (r1.prefers .b .c) (r2.prefers .b .c)
  | .c, .b => !pairVal t.ubc t.wbc (r1.prefers .b .c) (r2.prefers .b .c)
  | .a, .c => pairVal t.uac t.wac (r1.prefers .a .c) (r2.prefers .a .c)
  | .c, .a => !pairVal t.uac t.wac (r1.prefers .a .c) (r2.prefers .a .c)
  | _, _ => false

/-- The table gives a transitive social relation at every profile. -/
abbrev Tab.Trans (t : Tab) : Prop :=
  forall r1 r2 x y z, t.soc r1 r2 x y = true -> t.soc r1 r2 y z = true -> t.soc r1 r2 x z = true

/-- The table is voter 1's dictatorship, resp. voter 2's. -/
abbrev Tab.Dict1 (t : Tab) : Prop :=
  t.uab = true /\ t.wab = false /\ t.ubc = true /\ t.wbc = false /\ t.uac = true /\ t.wac = false
abbrev Tab.Dict2 (t : Tab) : Prop :=
  t.uab = false /\ t.wab = true /\ t.ubc = false /\ t.wbc = true /\ t.uac = false /\ t.wac = true

/-- [fact, by computation] Of the 64 tables, only the two dictatorships are transitive at all 36
    profiles. This is the finite heart of the theorem, checked by `decide`. -/
theorem tab_trans_dict : forall uab wab ubc wbc uac wac : Bool,
    (Tab.mk uab wab ubc wbc uac wac).Trans ->
      (Tab.mk uab wab ubc wbc uac wac).Dict1 \/ (Tab.mk uab wab ubc wbc uac wac).Dict2 := by
  decide +kernel

/-- [fact, by computation] Voter 1's dictatorship table follows voter 1, at every profile. -/
theorem tab_dict1_follows : forall uab wab ubc wbc uac wac : Bool,
    (Tab.mk uab wab ubc wbc uac wac).Dict1 -> forall r1 r2 x y, r1.prefers x y = true ->
      (Tab.mk uab wab ubc wbc uac wac).soc r1 r2 x y = true := by
  decide +kernel

/-- [fact, by computation] Voter 2's dictatorship table follows voter 2, at every profile. -/
theorem tab_dict2_follows : forall uab wab ubc wbc uac wac : Bool,
    (Tab.mk uab wab ubc wbc uac wac).Dict2 -> forall r1 r2 x y, r2.prefers x y = true ->
      (Tab.mk uab wab ubc wbc uac wac).soc r1 r2 x y = true := by
  decide +kernel

/-- Rankings are strict: for different alternatives, x over y is the negation of y over x. -/
theorem prefers_flip (r : Ranking) (x y : Alt) (h : Not (x = y)) :
    r.prefers y x = !r.prefers x y := by
  cases r <;> cases x <;> cases y <;> first | exact absurd rfl h | decide

/-! ## From a rule to its table -/

section Bridge
variable (D : Profile -> Prop) (F : Profile -> Alt -> Alt -> Bool)

/-- Complete and asymmetric: for different alternatives, y over x is the negation of x over y. -/
theorem social_flip (comp : Complete D F) (asym : Asymmetric D F)
    (P : Profile) (hP : D P) (x y : Alt) (h : Not (x = y)) : F P y x = !F P x y := by
  cases hxy : F P x y
  . cases comp P hP x y h with
    | inl h1 => rw [hxy] at h1; cases h1
    | inr h1 => exact h1
  . exact asym P hP x y hxy

/-- Under IIA, weak Pareto and asymmetry, society on a pair (x, y) at any profile is
    `pairVal` of the values at two witness profiles where the voters disagree on the pair. -/
theorem pair_table (ud : Unrestricted D) (asym : Asymmetric D F)
    (par : WeakPareto Ranking.prefers D F) (iia : IIA Ranking.prefers D F)
    (x y : Alt) (hxy : Not (x = y)) (Qu Qw : Profile)
    (hu1 : (Qu .v1).prefers x y = true) (hu2 : (Qu .v2).prefers x y = false)
    (hw1 : (Qw .v1).prefers x y = false) (hw2 : (Qw .v2).prefers x y = true) (P : Profile) :
    F P x y = pairVal (F Qu x y) (F Qw x y) ((P .v1).prefers x y) ((P .v2).prefers x y) := by
  have hyx : Not (y = x) := fun e => hxy e.symm
  cases h1 : (P .v1).prefers x y <;> cases h2 : (P .v2).prefers x y
  . -- both voters prefer y: Pareto gives y over x, asymmetry gives not x over y
    have hy : F P y x = true := par P (ud P) y x (fun i => by
      cases i
      . rw [prefers_flip _ x y hxy, h1]; rfl
      . rw [prefers_flip _ x y hxy, h2]; rfl)
    exact asym P (ud P) y x hy
  . exact iia P Qw (ud P) (ud Qw) x y (fun i => by cases i <;> simp [h1, h2, hw1, hw2])
  . exact iia P Qu (ud P) (ud Qu) x y (fun i => by cases i <;> simp [h1, h2, hu1, hu2])
  . exact par P (ud P) x y (fun i => by cases i <;> simp [h1, h2])

/-- The table read off the rule at six witness profiles. -/
def tabOf : Tab :=
  Tab.mk (F (prof .abc .bac) .a .b) (F (prof .bac .abc) .a .b)
    (F (prof .abc .acb) .b .c) (F (prof .acb .abc) .b .c)
    (F (prof .abc .cab) .a .c) (F (prof .cab .abc) .a .c)

/-- The rule equals its table at every profile. -/
theorem rule_eq_tab (ud : Unrestricted D) (comp : Complete D F) (asym : Asymmetric D F)
    (par : WeakPareto Ranking.prefers D F) (iia : IIA Ranking.prefers D F)
    (P : Profile) (x y : Alt) : F P x y = (tabOf F).soc (P .v1) (P .v2) x y := by
  have ab := pair_table D F ud asym par iia .a .b (by decide) (prof .abc .bac) (prof .bac .abc)
    (by decide) (by decide) (by decide) (by decide) P
  have bc := pair_table D F ud asym par iia .b .c (by decide) (prof .abc .acb) (prof .acb .abc)
    (by decide) (by decide) (by decide) (by decide) P
  have ac := pair_table D F ud asym par iia .a .c (by decide) (prof .abc .cab) (prof .cab .abc)
    (by decide) (by decide) (by decide) (by decide) P
  have irr : forall z, F P z z = false := fun z => by
    cases hz : F P z z
    . rfl
    . have := asym P (ud P) z z hz; rw [hz] at this; cases this
  cases x <;> cases y
  . exact irr .a
  . exact ab
  . exact ac
  . rw [social_flip D F comp asym P (ud P) .a .b (by decide), ab]; rfl
  . exact irr .b
  . exact bc
  . rw [social_flip D F comp asym P (ud P) .a .c (by decide), ac]; rfl
  . rw [social_flip D F comp asym P (ud P) .b .c (by decide), bc]; rfl
  . exact irr .c

end Bridge

/-! ## Arrow's theorem, 2 voters, 3 alternatives -/

/-- A0100 (VALID, dictator form) Arrow for 2 voters and 3 alternatives, in the shape of Nipkow's
    `Arrow` (Arrow_Order): a rule on all profiles of strict rankings, with a strict linear social
    order, weak Pareto and IIA, has a dictator. -/
theorem arrow_dictator (D : Profile -> Prop) (F : Profile -> Alt -> Alt -> Bool)
    (ud : Unrestricted D)                    -- [premise] unrestricted domain
    (comp : Complete D F)                    -- [premise] social relation complete
    (asym : Asymmetric D F)                  -- [premise] social relation asymmetric
    (trans : Transitive D F)                 -- [premise] social relation transitive
    (par : WeakPareto Ranking.prefers D F)   -- [premise] weak Pareto
    (iia : IIA Ranking.prefers D F) :        -- [premise] independence of irrelevant alternatives
    Dictator Ranking.prefers D F .v1 \/ Dictator Ranking.prefers D F .v2 := by
  have eq := rule_eq_tab D F ud comp asym par iia
  have ttrans : (tabOf F).Trans := by
    intro r1 r2 x y z h1 h2
    have e1 := eq (prof r1 r2) x y
    have e2 := eq (prof r1 r2) y z
    have e3 := eq (prof r1 r2) x z
    simp only [prof] at e1 e2 e3
    rw [<- e1] at h1; rw [<- e2] at h2; rw [<- e3]
    exact trans (prof r1 r2) (ud _) x y z h1 h2
  cases tab_trans_dict _ _ _ _ _ _ ttrans with
  | inl d =>
    exact Or.inl (fun P _ x y h => by rw [eq P x y]; exact tab_dict1_follows _ _ _ _ _ _ d _ _ x y h)
  | inr d =>
    exact Or.inr (fun P _ x y h => by rw [eq P x y]; exact tab_dict2_follows _ _ _ _ _ _ d _ _ x y h)

/-- A0100 (INCONSISTENT) Arrow's premise set for 2 voters and 3 alternatives: unrestricted domain,
    a complete, asymmetric and transitive social relation, weak Pareto, IIA and non-dictatorship
    imply False. -/
theorem arrow (D : Profile -> Prop) (F : Profile -> Alt -> Alt -> Bool)
    (ud : Unrestricted D)                    -- [premise] unrestricted domain
    (comp : Complete D F)                    -- [premise] social relation complete
    (asym : Asymmetric D F)                  -- [premise] social relation asymmetric
    (trans : Transitive D F)                 -- [premise] social relation transitive
    (par : WeakPareto Ranking.prefers D F)   -- [premise] weak Pareto
    (iia : IIA Ranking.prefers D F)          -- [premise] independence of irrelevant alternatives
    (nd : NonDictatorship Ranking.prefers D F) : -- [premise] non-dictatorship
    False := by
  cases arrow_dictator D F ud comp asym trans par iia with
  | inl h => exact nd .v1 h
  | inr h => exact nd .v2 h

/-- Twin: the same proof, every premise present. -/
theorem arrow_twin (D : Profile -> Prop) (F : Profile -> Alt -> Alt -> Bool)
    (ud : Unrestricted D) (comp : Complete D F) (asym : Asymmetric D F) (trans : Transitive D F)
    (par : WeakPareto Ranking.prefers D F) (iia : IIA Ranking.prefers D F)
    (nd : NonDictatorship Ranking.prefers D F) : False := by
  refine arrow D F ud comp asym trans par iia nd

-- CONTROL A0100.1 arrow: drop unrestricted domain
theorem arrow_without_ud (D : Profile -> Prop) (F : Profile -> Alt -> Alt -> Bool)
    (comp : Complete D F)
    (asym : Asymmetric D F)
    (trans : Transitive D F)
    (par : WeakPareto Ranking.prefers D F)
    (iia : IIA Ranking.prefers D F)
    (nd : NonDictatorship Ranking.prefers D F) : False := by
  refine arrow D F ?_ comp asym trans par iia nd

-- CONTROL A0100.2 arrow: drop completeness
theorem arrow_without_comp (D : Profile -> Prop) (F : Profile -> Alt -> Alt -> Bool)
    (ud : Unrestricted D)
    (asym : Asymmetric D F)
    (trans : Transitive D F)
    (par : WeakPareto Ranking.prefers D F)
    (iia : IIA Ranking.prefers D F)
    (nd : NonDictatorship Ranking.prefers D F) : False := by
  refine arrow D F ud ?_ asym trans par iia nd

-- CONTROL A0100.3 arrow: drop asymmetry
theorem arrow_without_asym (D : Profile -> Prop) (F : Profile -> Alt -> Alt -> Bool)
    (ud : Unrestricted D)
    (comp : Complete D F)
    (trans : Transitive D F)
    (par : WeakPareto Ranking.prefers D F)
    (iia : IIA Ranking.prefers D F)
    (nd : NonDictatorship Ranking.prefers D F) : False := by
  refine arrow D F ud comp ?_ trans par iia nd

-- CONTROL A0100.4 arrow: drop transitivity
theorem arrow_without_trans (D : Profile -> Prop) (F : Profile -> Alt -> Alt -> Bool)
    (ud : Unrestricted D)
    (comp : Complete D F)
    (asym : Asymmetric D F)
    (par : WeakPareto Ranking.prefers D F)
    (iia : IIA Ranking.prefers D F)
    (nd : NonDictatorship Ranking.prefers D F) : False := by
  refine arrow D F ud comp asym ?_ par iia nd

-- CONTROL A0100.5 arrow: drop weak Pareto
theorem arrow_without_par (D : Profile -> Prop) (F : Profile -> Alt -> Alt -> Bool)
    (ud : Unrestricted D)
    (comp : Complete D F)
    (asym : Asymmetric D F)
    (trans : Transitive D F)
    (iia : IIA Ranking.prefers D F)
    (nd : NonDictatorship Ranking.prefers D F) : False := by
  refine arrow D F ud comp asym trans ?_ iia nd

-- CONTROL A0100.6 arrow: drop IIA
theorem arrow_without_iia (D : Profile -> Prop) (F : Profile -> Alt -> Alt -> Bool)
    (ud : Unrestricted D)
    (comp : Complete D F)
    (asym : Asymmetric D F)
    (trans : Transitive D F)
    (par : WeakPareto Ranking.prefers D F)
    (nd : NonDictatorship Ranking.prefers D F) : False := by
  refine arrow D F ud comp asym trans par ?_ nd

-- CONTROL A0100.7 arrow: drop non-dictatorship
theorem arrow_without_nd (D : Profile -> Prop) (F : Profile -> Alt -> Alt -> Bool)
    (ud : Unrestricted D)
    (comp : Complete D F)
    (asym : Asymmetric D F)
    (trans : Transitive D F)
    (par : WeakPareto Ranking.prefers D F)
    (iia : IIA Ranking.prefers D F) : False := by
  refine arrow D F ud comp asym trans par iia ?_

end SocialChoice.Arrow
