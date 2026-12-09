/-
  NEGATIVE CONTROL for A0106 (was S7) - drop unrestricted domain, 2 voters: each voter ranks a > b > c or c > b > a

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

/-! ## A0106 - drop unrestricted domain, two voters: a two-ranking domain -/

/-- The domain: each voter ranks a > b > c or its reverse c > b > a. -/
def axisDomain (P : Voter -> Ranking) : Prop :=
  (P .v1 = .abc \/ P .v1 = .cba) /\ (P .v2 = .abc \/ P .v2 = .cba)

instance (P : Voter -> Ranking) : Decidable (axisDomain P) := by
  unfold axisDomain; infer_instance

/-- Agreement wins; on disagreement society ranks a > b > c. -/
def agreeRule (r1 r2 : Ranking) (x y : Alt) : Bool :=
  if r1 = r2 then r1.prefers x y else Ranking.abc.prefers x y

/-- A0106 (CONSISTENT) On the two-ranking domain, "agreement wins, otherwise a > b > c" satisfies
    every premise except unrestricted domain: complete, asymmetric, transitive, weak Pareto, IIA
    and non-dictatorship, all on that domain. -/
theorem s7_axis_domain :
    Complete axisDomain (rule2 agreeRule) /\ Asymmetric axisDomain (rule2 agreeRule) /\
    Transitive axisDomain (rule2 agreeRule) /\
    WeakPareto Ranking.prefers axisDomain (rule2 agreeRule) /\
    IIA Ranking.prefers axisDomain (rule2 agreeRule) /\
    NonDictatorship Ranking.prefers axisDomain (rule2 agreeRule) :=
  And.intro (complete_of _ _ (by decide +kernel)) <| And.intro (asym_of _ _ (by decide +kernel)) <|
    And.intro (transitive_of _ _ (by decide +kernel)) <|
    And.intro (pareto_of _ _ _ (by decide +kernel)) <| And.intro (iia_of _ _ _ (by decide +kernel)) <|
    fun i => by cases i <;> rw [dictator_iff] <;> decide +kernel

/-- Twin: transitivity on the domain, same method. -/
theorem s7_twin : Transitive axisDomain (rule2 agreeRule) := transitive_of _ _ (by decide)

-- CONTROL A0106.1 s7_axis_domain: claim that the domain is unrestricted
theorem s7_control_domain : Unrestricted axisDomain := by
  intro P; rw [prof2_eta P]; generalize P .v1 = r1; generalize P .v2 = r2; revert r1 r2; decide

-- CONTROL A0106.2 s7_axis_domain: the same rule on every profile: claim weak Pareto
theorem s7_control_pareto : WeakPareto Ranking.prefers Every (rule2 agreeRule) :=
  pareto_of _ _ _ (by decide)

end SocialChoice.Arrow
