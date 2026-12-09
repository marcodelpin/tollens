/-
  NEGATIVE CONTROL for A0030 (was K3) - Condorcet's paradox: coherent voters, cyclic majority

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed (the
  third voter), same proof by computation.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Classics.Condorcet

/-- Three candidates. -/
inductive Cand where
  | A
  | B
  | C
  deriving DecidableEq

/-! Three voters, each with a strict ranking (0 = first choice). The profile is the
  standard illustration of Condorcet's paradox (Condorcet 1785; Stanford Encyclopedia of
  Philosophy, "Voting Methods", Sec. 3.1): voter 1 ranks A > B > C, voter 2 B > C > A,
  voter 3 C > A > B. `Proofs/Core/Examples.lean` reuses this profile. -/

/-- Voter 1: A > B > C. -/
def v1 : Cand -> Nat
  | .A => 0
  | .B => 1
  | .C => 2

/-- Voter 2: B > C > A. -/
def v2 : Cand -> Nat
  | .B => 0
  | .C => 1
  | .A => 2

/-- Voter 3: C > A > B. -/
def v3 : Cand -> Nat
  | .C => 0
  | .A => 1
  | .B => 2

/-- Pairwise majority: x beats y when at least 2 of the 3 voters rank x above y. -/
def majority (x y : Cand) : Bool :=
  ([v1, v2, v3].filter (fun v => v x < v y)).length >= 2

/-- Every voter is coherent: no ties (distinct candidates get distinct ranks); a ranking by
    numbers is transitive by construction. -/
theorem voters_coherent (x y : Cand) (hxy : Not (x = y)) :
    Not (v1 x = v1 y) /\ Not (v2 x = v2 y) /\ Not (v3 x = v3 y) := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | decide

/-- A0030 (VALID) Condorcet's paradox: with coherent voters the majority is cyclic, A beats B,
    B beats C, C beats A. Checked by computation (`decide`). Reproduces the published verdict:
    Condorcet 1785, as presented in the Stanford Encyclopedia of Philosophy, "Voting Methods",
    Sec. 3.1 (the same three-voter profile). -/
theorem condorcet_cycle :
    majority .A .B = true /\ majority .B .C = true /\ majority .C .A = true := by
  decide

/-- Consequence: no candidate beats every other one (there is no Condorcet winner). -/
theorem no_condorcet_winner (x : Cand) : exists y, majority y x = true := by
  cases x with
  | A => exact Exists.intro .C (by decide)
  | B => exact Exists.intro .A (by decide)
  | C => exact Exists.intro .B (by decide)

theorem condorcet_cycle_twin :
    majority .A .B = true /\ majority .B .C = true /\ majority .C .A = true := by
  decide

-- CONTROL A0030.1 condorcet_cycle: drop the third voter (C > A > B)
def majorityTwoVoters (x y : Cand) : Bool :=
  ([v1, v2].filter (fun v => v x < v y)).length >= 2

theorem condorcet_cycle_control :
    majorityTwoVoters .A .B = true /\ majorityTwoVoters .B .C = true /\
      majorityTwoVoters .C .A = true := by
  decide

end Classics.Condorcet
