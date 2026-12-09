/-
  NEGATIVE CONTROL for A0105 (was S6) - drop transitivity, 3 voters: pairwise majority (Condorcet's paradox, classics A0030)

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

/-! ## From profiles to rankings -/

section TwoVoters
variable {A R : Type}

/-- The two-voter profile with rankings r1, r2, for any type of rankings. -/
def prof2 (r1 r2 : R) : Voter -> R
  | .v1 => r1
  | .v2 => r2

/-- A two-voter rule given by a function of the two rankings. -/
def rule2 (f : R -> R -> A -> A -> Bool) : (Voter -> R) -> A -> A -> Bool :=
  fun P => f (P .v1) (P .v2)

theorem prof2_eta (P : Voter -> R) : P = prof2 (P .v1) (P .v2) := by
  funext i; cases i <;> rfl

variable (D : (Voter -> R) -> Prop) (f : R -> R -> A -> A -> Bool) (pref : R -> A -> A -> Bool)

theorem complete_of
    (h : forall r1 r2 x y, D (prof2 r1 r2) -> Not (x = y) -> f r1 r2 x y = true \/ f r1 r2 y x = true) :
    Complete D (rule2 f) := fun P hP x y hxy => by
  rw [prof2_eta P] at hP; exact h (P .v1) (P .v2) x y hP hxy

theorem asym_of (h : forall r1 r2 x y, D (prof2 r1 r2) -> f r1 r2 x y = true -> f r1 r2 y x = false) :
    Asymmetric D (rule2 f) := fun P hP x y hxy => by
  rw [prof2_eta P] at hP; exact h (P .v1) (P .v2) x y hP hxy

theorem transitive_of (h : forall r1 r2 x y z, D (prof2 r1 r2) ->
    f r1 r2 x y = true -> f r1 r2 y z = true -> f r1 r2 x z = true) :
    Transitive D (rule2 f) := fun P hP x y z h1 h2 => by
  rw [prof2_eta P] at hP; exact h (P .v1) (P .v2) x y z hP h1 h2

theorem pareto_of (h : forall r1 r2 x y, D (prof2 r1 r2) ->
    pref r1 x y = true -> pref r2 x y = true -> f r1 r2 x y = true) :
    WeakPareto pref D (rule2 f) := fun P hP x y hi => by
  rw [prof2_eta P] at hP; exact h (P .v1) (P .v2) x y hP (hi .v1) (hi .v2)

theorem iia_of (h : forall r1 r2 s1 s2 x y, D (prof2 r1 r2) -> D (prof2 s1 s2) ->
    pref r1 x y = pref s1 x y -> pref r2 x y = pref s2 x y -> f r1 r2 x y = f s1 s2 x y) :
    IIA pref D (rule2 f) := fun P Q hP hQ x y hi => by
  rw [prof2_eta P] at hP; rw [prof2_eta Q] at hQ
  exact h (P .v1) (P .v2) (Q .v1) (Q .v2) x y hP hQ (hi .v1) (hi .v2)

theorem dictator_iff (i : Voter) : Dictator pref D (rule2 f) i <->
    forall r1 r2 x y, D (prof2 r1 r2) -> pref (prof2 r1 r2 i) x y = true -> f r1 r2 x y = true := by
  constructor
  . intro h r1 r2 x y hD hp; exact h (prof2 r1 r2) hD x y hp
  . intro h P hP x y hp
    rw [prof2_eta P] at hP hp; exact h (P .v1) (P .v2) x y hP hp

end TwoVoters

/-- The unrestricted domain: every profile. -/
abbrev Every {V R : Type} : (V -> R) -> Prop := fun _ => True

theorem every_unrestricted {V R : Type} : Unrestricted (@Every V R) := fun _ => trivial

/-! ## Three voters -/

/-- Three voters. -/
inductive Voter3 where
  | v1
  | v2
  | v3
  deriving DecidableEq

section ThreeVoters
variable {A R : Type}

def prof3 (r1 r2 r3 : R) : Voter3 -> R
  | .v1 => r1
  | .v2 => r2
  | .v3 => r3

def rule3 (f : R -> R -> R -> A -> A -> Bool) : (Voter3 -> R) -> A -> A -> Bool :=
  fun P => f (P .v1) (P .v2) (P .v3)

theorem prof3_eta (P : Voter3 -> R) : P = prof3 (P .v1) (P .v2) (P .v3) := by
  funext i; cases i <;> rfl

variable (D : (Voter3 -> R) -> Prop) (f : R -> R -> R -> A -> A -> Bool) (pref : R -> A -> A -> Bool)

theorem complete3_of (h : forall r1 r2 r3 x y, D (prof3 r1 r2 r3) -> Not (x = y) ->
    f r1 r2 r3 x y = true \/ f r1 r2 r3 y x = true) : Complete D (rule3 f) := fun P hP x y hxy => by
  rw [prof3_eta P] at hP; exact h (P .v1) (P .v2) (P .v3) x y hP hxy

theorem asym3_of (h : forall r1 r2 r3 x y, D (prof3 r1 r2 r3) ->
    f r1 r2 r3 x y = true -> f r1 r2 r3 y x = false) : Asymmetric D (rule3 f) := fun P hP x y hxy => by
  rw [prof3_eta P] at hP; exact h (P .v1) (P .v2) (P .v3) x y hP hxy

theorem transitive3_of (h : forall r1 r2 r3 x y z, D (prof3 r1 r2 r3) ->
    f r1 r2 r3 x y = true -> f r1 r2 r3 y z = true -> f r1 r2 r3 x z = true) :
    Transitive D (rule3 f) := fun P hP x y z h1 h2 => by
  rw [prof3_eta P] at hP; exact h (P .v1) (P .v2) (P .v3) x y z hP h1 h2

theorem pareto3_of (h : forall r1 r2 r3 x y, D (prof3 r1 r2 r3) ->
    pref r1 x y = true -> pref r2 x y = true -> pref r3 x y = true -> f r1 r2 r3 x y = true) :
    WeakPareto pref D (rule3 f) := fun P hP x y hi => by
  rw [prof3_eta P] at hP; exact h (P .v1) (P .v2) (P .v3) x y hP (hi .v1) (hi .v2) (hi .v3)

theorem iia3_of (h : forall r1 r2 r3 s1 s2 s3 x y, pref r1 x y = pref s1 x y ->
    pref r2 x y = pref s2 x y -> pref r3 x y = pref s3 x y -> f r1 r2 r3 x y = f s1 s2 s3 x y) :
    IIA pref D (rule3 f) := fun P Q _ _ x y hi =>
  h (P .v1) (P .v2) (P .v3) (Q .v1) (Q .v2) (Q .v3) x y (hi .v1) (hi .v2) (hi .v3)

theorem dictator3_iff (i : Voter3) : Dictator pref D (rule3 f) i <->
    forall r1 r2 r3 x y, D (prof3 r1 r2 r3) -> pref (prof3 r1 r2 r3 i) x y = true ->
      f r1 r2 r3 x y = true := by
  constructor
  . intro h r1 r2 r3 x y hD hp; exact h (prof3 r1 r2 r3) hD x y hp
  . intro h P hP x y hp
    rw [prof3_eta P] at hP hp; exact h (P .v1) (P .v2) (P .v3) x y hP hp

end ThreeVoters

/-- At least two of three. -/
def two_of_three (b1 b2 b3 : Bool) : Bool := (b1 && b2) || (b1 && b3) || (b2 && b3)

/-- Pairwise majority of three voters: x over y when at least two voters prefer x to y. -/
def majRule (r1 r2 r3 : Ranking) (x y : Alt) : Bool :=
  two_of_three (r1.prefers x y) (r2.prefers x y) (r3.prefers x y)

/-- Majority depends on each pair only through the three voters' rankings of that pair. -/
theorem maj_iia (D : (Voter3 -> Ranking) -> Prop) : IIA Ranking.prefers D (rule3 majRule) :=
  iia3_of D majRule Ranking.prefers (fun _ _ _ _ _ _ _ _ h1 h2 h3 => by
    simp only [majRule, h1, h2, h3])

/-! ## A0105 - drop transitivity, three voters: pairwise majority and Condorcet's paradox -/

/-- A0105 (CONSISTENT) Pairwise majority of three voters (an odd number, strict rankings) satisfies
    every premise except transitivity: unrestricted domain, complete, asymmetric, weak Pareto, IIA,
    non-dictatorship. -/
theorem s6_majority :
    Unrestricted (@Every Voter3 Ranking) /\ Complete Every (rule3 majRule) /\
    Asymmetric Every (rule3 majRule) /\ WeakPareto Ranking.prefers Every (rule3 majRule) /\
    IIA Ranking.prefers Every (rule3 majRule) /\
    NonDictatorship Ranking.prefers Every (rule3 majRule) :=
  And.intro every_unrestricted <| And.intro (complete3_of _ _ (by decide +kernel)) <|
    And.intro (asym3_of _ _ (by decide +kernel)) <|
    And.intro (pareto3_of _ _ _ (by decide +kernel)) <| And.intro (maj_iia _) <|
    fun i => by cases i <;> rw [dictator3_iff] <;> decide +kernel

/-- A0105 (computed) Condorcet's paradox, the profile of classics row A0030 (a > b > c, b > c > a,
    c > a > b): majority puts a over b, b over c and c over a. -/
theorem s6_condorcet_cycle :
    majRule .abc .bca .cab .a .b = true /\ majRule .abc .bca .cab .b .c = true /\
    majRule .abc .bca .cab .c .a = true := by
  decide

/-- The first of three voters' ranking is society's ranking (a transitive rule). -/
def twinRule3 (r1 _r2 _r3 : Ranking) (x y : Alt) : Bool := r1.prefers x y

/-- Twin: transitivity of a rule of three voters that has it, same method as the control. -/
theorem s6_twin : Transitive Every (rule3 twinRule3) := transitive3_of _ _ (by decide)

-- CONTROL A0105.1 s6_majority: claim that majority of three voters is also transitive
theorem s6_control : Transitive Every (rule3 majRule) := transitive3_of _ _ (by decide)

end SocialChoice.Arrow
