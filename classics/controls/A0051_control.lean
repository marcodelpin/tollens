/-
  NEGATIVE CONTROL for A0051 (was K24) - The many-gods objection (Diderot): two religions, each promising an infinite reward

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the positive form of the wager with two gods (many_gods_no_strict_best: no bet is strictly best), the tie-break without its premise, and the indeterminacy with one premise removed, same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Classics.Pascal

/-! ### Values with an infinite top

  SEP (Pascal's Wager, Sec. 4): "the real line is extended to include the element 'infinity'",
  with infinity + r = infinity, and infinity times r = infinity if r > 0. Here a value is a
  finite integer or `inf`. Integers suffice: the argument uses only whether a value is finite.
  Probabilities are given by natural WEIGHTS: with weights g (God exists) and n (God does not
  exist) the probability of God is g/(g+n), and `ev2` computes (g+n) times the expected value.
  The factor (g+n) is the same positive number for every act, so it changes no comparison. -/

/-- A value: a finite integer, or infinity (the "infinity of an infinitely happy life"). -/
inductive XVal where
  | fin : Int -> XVal
  | inf : XVal

/-- Addition: infinity absorbs every value. -/
def XVal.add : XVal -> XVal -> XVal
  | XVal.inf, _ => XVal.inf
  | XVal.fin _, XVal.inf => XVal.inf
  | XVal.fin a, XVal.fin b => XVal.fin (a + b)

/-- Multiplication by a natural weight k: a positive weight keeps infinity, the weight 0 gives
    0 (an outcome of probability 0 contributes nothing). -/
def XVal.scale : Nat -> XVal -> XVal
  | 0, _ => XVal.fin 0
  | _ + 1, XVal.inf => XVal.inf
  | k + 1, XVal.fin a => XVal.fin (Int.ofNat (k + 1) * a)

/-- Order: everything is below infinity, infinity is above every finite value, and finite
    values are ordered as integers. -/
def XVal.Le (x y : XVal) : Prop :=
  match y, x with
  | XVal.inf, _ => True
  | XVal.fin _, XVal.inf => False
  | XVal.fin b, XVal.fin a => a <= b

/-- Strictly below. -/
def XVal.Lt (x y : XVal) : Prop := XVal.Le x y /\ Not (XVal.Le y x)

/-- Nothing is strictly above infinity. -/
theorem XVal.inf_not_lt (y : XVal) : Not (XVal.Lt XVal.inf y) := by
  intro h
  cases y with
  | inf => exact h.2 trivial
  | fin _ => exact h.1

/-- Every finite value is strictly below infinity. -/
theorem XVal.fin_lt_inf (a : Int) : XVal.Lt (XVal.fin a) XVal.inf :=
  And.intro trivial (fun h => h)

/-- Infinity plus anything is infinity. -/
theorem XVal.add_inf_left (y : XVal) : XVal.add XVal.inf y = XVal.inf := rfl

/-- Anything plus infinity is infinity. -/
theorem XVal.add_inf_right (x : XVal) : XVal.add x XVal.inf = XVal.inf := by
  cases x <;> rfl

/-- A positive weight keeps infinity. -/
theorem XVal.scale_pos_inf {k : Nat} (h : 0 < k) : XVal.scale k XVal.inf = XVal.inf := by
  cases k with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ _ => rfl

/-- Any weight keeps a finite value finite. -/
theorem XVal.scale_fin (k : Nat) (a : Int) : exists r, XVal.scale k (XVal.fin a) = XVal.fin r := by
  cases k with
  | zero => exact Exists.intro 0 rfl
  | succ k => exact Exists.intro (Int.ofNat (k + 1) * a) rfl

/-- a is the act of strictly maximum expected value: every other act is strictly worse. This is
    SEP's premise 3, "the act of maximum expected utility (when there is one)", read as the
    unique maximum. -/
def StrictBest {A : Type} (ev : A -> XVal) (a : A) : Prop :=
  forall b, Not (b = a) -> XVal.Lt (ev b) (ev a)

/-! ### A0051 - many gods

  Diderot: "Un iman en peut dire tout autant que Pascal" (an imam could say just as much). SEP
  Sec. 5.1: "the table should have more columns"; "by parallel reasoning we can 'show' that
  rationality requires believing in various incompatible theistic hypotheses". Two religions,
  each promising an infinite reward to its own believers; the bets are incompatible (an act is
  one bet). -/

/-- The acts: bet on the first religion, bet on the second, bet on neither. -/
inductive Bet where
  | bet1
  | bet2
  | abstain

/-- The states: the god of the first religion exists, the god of the second, no god. -/
inductive World where
  | god1
  | god2
  | noGod

/-- (g1+g2+n) times the expected value of a bet, with weights g1, g2, n for the three states. -/
def ev3 (u : Bet -> World -> XVal) (g1 g2 n : Nat) (a : Bet) : XVal :=
  XVal.add (XVal.scale g1 (u a World.god1))
    (XVal.add (XVal.scale g2 (u a World.god2)) (XVal.scale n (u a World.noGod)))

/-- A0051, both bets infinite (VALID) Premises: `promise1`, `promise2` (each religion promises an
    infinite reward to its believers if its god exists); `pos1`, `pos2` (both gods have positive
    probability). Conclusion: both bets have infinite expected value, whatever the other
    entries of the table. -/
theorem many_gods_both_infinite (u : Bet -> World -> XVal) (g1 g2 n : Nat)
    (promise1 : u Bet.bet1 World.god1 = XVal.inf)
    (promise2 : u Bet.bet2 World.god2 = XVal.inf)
    (pos1 : 0 < g1) (pos2 : 0 < g2) :
    ev3 u g1 g2 n Bet.bet1 = XVal.inf /\ ev3 u g1 g2 n Bet.bet2 = XVal.inf := by
  refine And.intro ?_ ?_
  . unfold ev3
    rw [promise1, XVal.scale_pos_inf pos1]
    rfl
  . unfold ev3
    rw [promise2, XVal.scale_pos_inf pos2, XVal.add_inf_left, XVal.add_inf_right]

/-- A0051, no strictly best act (VALID) Under the same premises, no bet is strictly best: the two
    infinite bets tie, and nothing is strictly above infinity. -/
theorem many_gods_no_strict_best (u : Bet -> World -> XVal) (g1 g2 n : Nat)
    (promise1 : u Bet.bet1 World.god1 = XVal.inf)
    (promise2 : u Bet.bet2 World.god2 = XVal.inf)
    (pos1 : 0 < g1) (pos2 : 0 < g2) :
    forall a, Not (StrictBest (ev3 u g1 g2 n) a) := by
  have hb := many_gods_both_infinite u g1 g2 n promise1 promise2 pos1 pos2
  intro a h
  cases a with
  | bet1 =>
    have hl := h Bet.bet2 (fun e => Bet.noConfusion e)
    rw [hb.2] at hl
    exact XVal.inf_not_lt _ hl
  | bet2 =>
    have hl := h Bet.bet1 (fun e => Bet.noConfusion e)
    rw [hb.1] at hl
    exact XVal.inf_not_lt _ hl
  | abstain =>
    have hl := h Bet.bet1 (fun e => Bet.noConfusion e)
    rw [hb.1] at hl
    exact XVal.inf_not_lt _ hl

/-- A0051, the rule selects nothing (VALID) If a bet is required only when it is strictly best
    (`meu_only`, the decision rule as the only ground of a requirement), then under the
    many-gods premises no bet is required: the wager no longer selects a unique bet. -/
theorem many_gods_rule_selects_nothing (Required : Bet -> Prop) (u : Bet -> World -> XVal)
    (g1 g2 n : Nat)
    (promise1 : u Bet.bet1 World.god1 = XVal.inf)
    (promise2 : u Bet.bet2 World.god2 = XVal.inf)
    (pos1 : 0 < g1) (pos2 : 0 < g2)
    (meu_only : forall a, Required a -> StrictBest (ev3 u g1 g2 n) a) :
    forall a, Not (Required a) :=
  fun a h => many_gods_no_strict_best u g1 g2 n promise1 promise2 pos1 pos2 a (meu_only a h)

/-- The weight (probability up to the common factor) of the god each bet is on; abstaining
    bets on no god. -/
def betWeight (g1 g2 : Nat) : Bet -> Nat
  | Bet.bet1 => g1
  | Bet.bet2 => g2
  | Bet.abstain => 0

/-- A0051, a tie-breaking premise (VALID) Schlesinger's principle, as reported by SEP Sec. 5.1:
    "In cases where the mathematical expectations are infinite, the criterion for choosing the
    outcome to bet on is its probability" (`tiebreak`). With `more_probable` (the first god is
    more probable than the second), the first bet is required. The answer comes from these two
    premises; SEP notes that the principle "is not found in the Wager itself". -/
theorem many_gods_tiebreak_valid (Required : Bet -> Prop) (u : Bet -> World -> XVal)
    (g1 g2 n : Nat)
    (promise1 : u Bet.bet1 World.god1 = XVal.inf)
    (pos1 : 0 < g1)
    (tiebreak : forall a, ev3 u g1 g2 n a = XVal.inf ->
      (forall b, Not (b = a) -> betWeight g1 g2 b < betWeight g1 g2 a) -> Required a)
    (more_probable : g2 < g1) :
    Required Bet.bet1 := by
  apply tiebreak
  . unfold ev3
    rw [promise1, XVal.scale_pos_inf pos1]
    rfl
  . intro b hb
    cases b with
    | bet1 => exact False.elim (hb rfl)
    | bet2 => exact more_probable
    | abstain => exact pos1

theorem many_gods_no_strict_best_twin (u : Bet -> World -> XVal) (g1 g2 n : Nat)
    (promise1 : u Bet.bet1 World.god1 = XVal.inf)
    (promise2 : u Bet.bet2 World.god2 = XVal.inf)
    (pos1 : 0 < g1) (pos2 : 0 < g2) :
    forall a, Not (StrictBest (ev3 u g1 g2 n) a) := by
  first | assumption | trivial | grind | solve_by_elim [many_gods_no_strict_best] | (apply many_gods_no_strict_best <;> assumption)

theorem many_gods_tiebreak_valid_twin (Required : Bet -> Prop) (u : Bet -> World -> XVal)
    (g1 g2 n : Nat)
    (promise1 : u Bet.bet1 World.god1 = XVal.inf)
    (pos1 : 0 < g1)
    (tiebreak : forall a, ev3 u g1 g2 n a = XVal.inf ->
      (forall b, Not (b = a) -> betWeight g1 g2 b < betWeight g1 g2 a) -> Required a)
    (more_probable : g2 < g1) :
    Required Bet.bet1 := by
  first | assumption | trivial | grind | solve_by_elim [many_gods_tiebreak_valid] | (apply many_gods_tiebreak_valid <;> assumption)

-- CONTROL A0051.1 the positive form: with the many-gods premises and the decision rule, the first bet is required (many_gods_no_strict_best: with the rule as the only ground, nothing is)
theorem many_gods_control_select (Required : Bet -> Prop) (u : Bet -> World -> XVal)
    (g1 g2 n : Nat)
    (promise1 : u Bet.bet1 World.god1 = XVal.inf)
    (promise2 : u Bet.bet2 World.god2 = XVal.inf)
    (pos1 : 0 < g1) (pos2 : 0 < g2)
    (meu_rule : forall a, StrictBest (ev3 u g1 g2 n) a -> Required a) :
    Required Bet.bet1 := by
  first | assumption | trivial | grind | solve_by_elim [many_gods_tiebreak_valid] | (apply many_gods_tiebreak_valid <;> assumption)

-- CONTROL A0051.2 many_gods_tiebreak_valid: drop premise "more_probable" (with g2 > g1 the second bet wins the tie-break)
theorem many_gods_control_more_probable (Required : Bet -> Prop) (u : Bet -> World -> XVal)
    (g1 g2 n : Nat)
    (promise1 : u Bet.bet1 World.god1 = XVal.inf)
    (pos1 : 0 < g1)
    (tiebreak : forall a, ev3 u g1 g2 n a = XVal.inf ->
      (forall b, Not (b = a) -> betWeight g1 g2 b < betWeight g1 g2 a) -> Required a) :
    Required Bet.bet1 := by
  first | assumption | trivial | grind | solve_by_elim [many_gods_tiebreak_valid] | (apply many_gods_tiebreak_valid <;> assumption)

-- CONTROL A0051.3 many_gods_no_strict_best: drop premise "pos2" (with the second god at probability 0 the first bet is strictly best when the rest is finite)
theorem many_gods_control_pos2 (u : Bet -> World -> XVal) (g1 g2 n : Nat)
    (promise1 : u Bet.bet1 World.god1 = XVal.inf)
    (promise2 : u Bet.bet2 World.god2 = XVal.inf)
    (pos1 : 0 < g1) :
    forall a, Not (StrictBest (ev3 u g1 g2 n) a) := by
  first | assumption | trivial | grind | solve_by_elim [many_gods_no_strict_best] | (apply many_gods_no_strict_best <;> assumption)

end Classics.Pascal
