import Proofs.SocialChoice.Arrow

/-
  Social choice - concrete rules for Arrow's theorem, one for each premise except asymmetry: each
  rule satisfies every other premise and fails that one, so the premise set without it is
  CONSISTENT (see social-choice/README.md, rows A0101-A0109). Asymmetry has no rule here: no
  declaration in this file satisfies every premise but asymmetry, and the README records that a
  search over the 2-voter, 3-alternative rules found none (unchecked by Lean). Every property of a rule is checked by computation over all
  the profiles (`decide`), after a short lemma that turns "every profile" into "every pair (or
  triple) of rankings".
-/

namespace SocialChoice.Arrow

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

/-! ## A0101 - drop non-dictatorship: voter 1's dictatorship -/

/-- Society copies voter 1. -/
def dictRule (r1 _r2 : Ranking) (x y : Alt) : Bool := r1.prefers x y

/-- A0101 (CONSISTENT) The dictatorship of voter 1 satisfies every premise of Arrow except
    non-dictatorship: unrestricted domain, complete, asymmetric, transitive, weak Pareto, IIA. -/
theorem s2_dictatorship :
    Unrestricted (@Every Voter Ranking) /\ Complete Every (rule2 dictRule) /\
    Asymmetric Every (rule2 dictRule) /\ Transitive Every (rule2 dictRule) /\
    WeakPareto Ranking.prefers Every (rule2 dictRule) /\ IIA Ranking.prefers Every (rule2 dictRule) /\
    Dictator Ranking.prefers Every (rule2 dictRule) .v1 :=
  And.intro every_unrestricted <| And.intro (complete_of _ _ (by decide +kernel)) <|
    And.intro (asym_of _ _ (by decide +kernel)) <| And.intro (transitive_of _ _ (by decide +kernel)) <|
    And.intro (pareto_of _ _ _ (by decide +kernel)) <| And.intro (iia_of _ _ _ (by decide +kernel)) <|
    (dictator_iff _ _ _ _).mpr (by decide +kernel)

/-! ## A0102 - drop weak Pareto: an imposed ranking -/

/-- Society always ranks a > b > c, whatever the voters say. -/
def imposedRule (_r1 _r2 : Ranking) (x y : Alt) : Bool := Ranking.abc.prefers x y

/-- A0102 (CONSISTENT) The imposed ranking a > b > c satisfies every premise except weak Pareto:
    unrestricted domain, complete, asymmetric, transitive, IIA, non-dictatorship. -/
theorem s3_imposed :
    Unrestricted (@Every Voter Ranking) /\ Complete Every (rule2 imposedRule) /\
    Asymmetric Every (rule2 imposedRule) /\ Transitive Every (rule2 imposedRule) /\
    IIA Ranking.prefers Every (rule2 imposedRule) /\
    NonDictatorship Ranking.prefers Every (rule2 imposedRule) :=
  And.intro every_unrestricted <| And.intro (complete_of _ _ (by decide +kernel)) <|
    And.intro (asym_of _ _ (by decide +kernel)) <| And.intro (transitive_of _ _ (by decide +kernel)) <|
    And.intro (iia_of _ _ _ (by decide +kernel)) <|
    fun i => by cases i <;> rw [dictator_iff] <;> decide +kernel

/-! ## A0103 - drop IIA: the Borda count -/

/-- Borda points: 2 for first place, 1 for second, 0 for third. -/
def borda (r : Ranking) (x : Alt) : Nat := 2 - r.pos x

/-- Fixed tie-break order a, b, c. -/
def Alt.idx : Alt -> Nat
  | .a => 0
  | .b => 1
  | .c => 2

/-- Borda count of two voters: higher total first; equal totals broken by the order a, b, c. -/
def bordaRule (r1 r2 : Ranking) (x y : Alt) : Bool :=
  decide (borda r1 y + borda r2 y < borda r1 x + borda r2 x) ||
    (decide (borda r1 x + borda r2 x = borda r1 y + borda r2 y) && decide (x.idx < y.idx))

/-- A0103 (CONSISTENT) The Borda count (fixed tie-break) satisfies every premise except IIA:
    unrestricted domain, complete, asymmetric, transitive, weak Pareto, non-dictatorship. -/
theorem s4_borda :
    Unrestricted (@Every Voter Ranking) /\ Complete Every (rule2 bordaRule) /\
    Asymmetric Every (rule2 bordaRule) /\ Transitive Every (rule2 bordaRule) /\
    WeakPareto Ranking.prefers Every (rule2 bordaRule) /\
    NonDictatorship Ranking.prefers Every (rule2 bordaRule) :=
  And.intro every_unrestricted <| And.intro (complete_of _ _ (by decide +kernel)) <|
    And.intro (asym_of _ _ (by decide +kernel)) <| And.intro (transitive_of _ _ (by decide +kernel)) <|
    And.intro (pareto_of _ _ _ (by decide +kernel)) <|
    fun i => by cases i <;> rw [dictator_iff] <;> decide +kernel

/-- A0103 (computed) Where Borda breaks IIA: both voters rank a against b the same way in the two
    profiles (voter 1: a over b, voter 2: b over a), yet society puts b over a in the first
    (abc, bca) and a over b in the second (acb, bac); only the position of c moved. -/
theorem s4_borda_not_iia :
    bordaRule .abc .bca .a .b = false /\ bordaRule .acb .bac .a .b = true /\
    Ranking.abc.prefers .a .b = Ranking.acb.prefers .a .b /\
    Ranking.bca.prefers .a .b = Ranking.bac.prefers .a .b := by
  decide

/-! ## A0104 - drop transitivity, two voters: each pair has its own decisive voter -/

/-- Voter 1 decides the pair {a, b}; voter 2 decides the pairs {b, c} and {a, c}. -/
def splitRule (r1 r2 : Ranking) (x y : Alt) : Bool :=
  match x, y with
  | .a, .b => r1.prefers x y
  | .b, .a => r1.prefers x y
  | _, _ => r2.prefers x y

/-- A0104 (CONSISTENT) Splitting the pairs between the two voters satisfies every premise except
    transitivity: unrestricted domain, complete, asymmetric, weak Pareto, IIA, non-dictatorship. -/
theorem s5_split :
    Unrestricted (@Every Voter Ranking) /\ Complete Every (rule2 splitRule) /\
    Asymmetric Every (rule2 splitRule) /\ WeakPareto Ranking.prefers Every (rule2 splitRule) /\
    IIA Ranking.prefers Every (rule2 splitRule) /\
    NonDictatorship Ranking.prefers Every (rule2 splitRule) :=
  And.intro every_unrestricted <| And.intro (complete_of _ _ (by decide +kernel)) <|
    And.intro (asym_of _ _ (by decide +kernel)) <| And.intro (pareto_of _ _ _ (by decide +kernel)) <|
    And.intro (iia_of _ _ _ (by decide +kernel)) <|
    fun i => by cases i <;> rw [dictator_iff] <;> decide +kernel

/-- A0104 (computed) The cycle: voter 1 ranks a > b > c, voter 2 ranks b > c > a; society puts a over
    b (voter 1), b over c and c over a (voter 2), so the social relation is not transitive. -/
theorem s5_split_not_transitive :
    (splitRule .abc .bca .a .b = true /\ splitRule .abc .bca .b .c = true /\
      splitRule .abc .bca .c .a = true) /\
    Not (Transitive Every (rule2 splitRule)) := by
  have h : splitRule .abc .bca .a .b = true /\ splitRule .abc .bca .b .c = true /\
      splitRule .abc .bca .c .a = true := by decide
  refine And.intro h (fun ht => ?_)
  have hac : rule2 splitRule (prof .abc .bca) .a .c = true :=
    ht (prof .abc .bca) trivial .a .b .c h.1 h.2.1
  have hca : rule2 splitRule (prof .abc .bca) .a .c = false := by decide
  rw [hca] at hac
  exact Bool.noConfusion hac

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

/-! ## A0107 - drop unrestricted domain, three voters: single-peaked rankings (Black) -/

/-- Single-peaked on the axis a - b - c: b, the middle alternative, is never ranked last. -/
def singlePeaked (r : Ranking) : Prop := Not (r = .acb) /\ Not (r = .cab)

/-- The domain: every voter's ranking is single-peaked on the axis a - b - c. -/
def peakDomain (P : Voter3 -> Ranking) : Prop :=
  singlePeaked (P .v1) /\ singlePeaked (P .v2) /\ singlePeaked (P .v3)

instance (P : Voter3 -> Ranking) : Decidable (peakDomain P) := by
  unfold peakDomain singlePeaked; infer_instance

/-- A0107 (CONSISTENT) On single-peaked profiles, pairwise majority of three voters satisfies every
    premise except unrestricted domain: complete, asymmetric, transitive, weak Pareto, IIA and
    non-dictatorship, all on that domain (the case of Black's median voter theorem). -/
theorem s8_single_peaked :
    Complete peakDomain (rule3 majRule) /\ Asymmetric peakDomain (rule3 majRule) /\
    Transitive peakDomain (rule3 majRule) /\
    WeakPareto Ranking.prefers peakDomain (rule3 majRule) /\
    IIA Ranking.prefers peakDomain (rule3 majRule) /\
    NonDictatorship Ranking.prefers peakDomain (rule3 majRule) :=
  And.intro (complete3_of _ _ (by decide +kernel)) <| And.intro (asym3_of _ _ (by decide +kernel)) <|
    And.intro (transitive3_of _ _ (by decide +kernel)) <|
    And.intro (pareto3_of _ _ _ (by decide +kernel)) <| And.intro (maj_iia _) <|
    fun i => by cases i <;> rw [dictator3_iff] <;> decide +kernel

/-! ## A0108 - drop "at least three alternatives": two alternatives -/

/-- Two alternatives. -/
inductive Alt2 where
  | p
  | q
  deriving DecidableEq

/-- The two strict rankings of two alternatives. -/
inductive Rank2 where
  | pq
  | qp
  deriving DecidableEq

/-- A voter with ranking r strictly prefers x to y. -/
def Rank2.prefers : Rank2 -> Alt2 -> Alt2 -> Bool
  | .pq, .p, .q => true
  | .qp, .q, .p => true
  | _, _, _ => false

instance (p : Alt2 -> Prop) [DecidablePred p] : Decidable (forall x, p x) :=
  decidable_of_iff (p .p /\ p .q)
    (Iff.intro (fun h x => by cases x <;> simp [h]) (fun h => And.intro (h _) (h _)))

instance (p : Rank2 -> Prop) [DecidablePred p] : Decidable (forall x, p x) :=
  decidable_of_iff (p .pq /\ p .qp)
    (Iff.intro (fun h x => by cases x <;> simp [h]) (fun h => And.intro (h _) (h _)))

/-- Of two different alternatives, x is chosen unless both voters prefer y; p wins a split vote
    as p, q wins it as q: the rule is "p over q unless both prefer q". -/
def statusQuoRule (r1 r2 : Rank2) (x y : Alt2) : Bool :=
  match x, y with
  | .p, .q => !(r1.prefers .q .p && r2.prefers .q .p)
  | .q, .p => r1.prefers .q .p && r2.prefers .q .p
  | _, _ => false

/-- A0108 (CONSISTENT) With two alternatives, "p unless both voters prefer q" satisfies every other
    premise: unrestricted domain, complete, asymmetric, transitive, weak Pareto, IIA and
    non-dictatorship. Arrow needs at least three alternatives. -/
theorem s9_two_alternatives :
    Unrestricted (@Every Voter Rank2) /\ Complete Every (rule2 statusQuoRule) /\
    Asymmetric Every (rule2 statusQuoRule) /\ Transitive Every (rule2 statusQuoRule) /\
    WeakPareto Rank2.prefers Every (rule2 statusQuoRule) /\
    IIA Rank2.prefers Every (rule2 statusQuoRule) /\
    NonDictatorship Rank2.prefers Every (rule2 statusQuoRule) :=
  And.intro every_unrestricted <| And.intro (complete_of _ _ (by decide)) <|
    And.intro (asym_of _ _ (by decide)) <| And.intro (transitive_of _ _ (by decide)) <|
    And.intro (pareto_of _ _ _ (by decide)) <| And.intro (iia_of _ _ _ (by decide)) <|
    fun i => by cases i <;> rw [dictator_iff] <;> decide

/-! ## A0109 - drop completeness: the unanimity relation -/

/-- Society prefers x to y only when both voters do; otherwise it ranks neither over the other. -/
def unanimityRule (r1 r2 : Ranking) (x y : Alt) : Bool := r1.prefers x y && r2.prefers x y

/-- A0109 (CONSISTENT) The unanimity relation satisfies every premise except completeness:
    unrestricted domain, asymmetric, transitive, weak Pareto, IIA, non-dictatorship. -/
theorem s10_unanimity :
    Unrestricted (@Every Voter Ranking) /\ Asymmetric Every (rule2 unanimityRule) /\
    Transitive Every (rule2 unanimityRule) /\
    WeakPareto Ranking.prefers Every (rule2 unanimityRule) /\
    IIA Ranking.prefers Every (rule2 unanimityRule) /\
    NonDictatorship Ranking.prefers Every (rule2 unanimityRule) :=
  And.intro every_unrestricted <| And.intro (asym_of _ _ (by decide +kernel)) <|
    And.intro (transitive_of _ _ (by decide +kernel)) <|
    And.intro (pareto_of _ _ _ (by decide +kernel)) <| And.intro (iia_of _ _ _ (by decide +kernel)) <|
    fun i => by cases i <;> rw [dictator_iff] <;> decide +kernel

end SocialChoice.Arrow
