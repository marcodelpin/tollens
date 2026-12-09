/-
  NEGATIVE CONTROL for A0050 (was K23) - Pascal, Pensees 233 (Brunschvicg) / 418 (Lafuma): the wager

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the same statement with each decisive premise removed in turn (pascal_needs_positive_probability, pascal_needs_infinite_reward are countermodels), same generic proof.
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

/-- (g+n) times the expected value of act a, in the two states "God exists" (`true`) and "God
    does not exist" (`false`), with weights g and n. -/
def ev2 {A : Type} (u : A -> Bool -> XVal) (g n : Nat) (a : A) : XVal :=
  XVal.add (XVal.scale g (u a true)) (XVal.scale n (u a false))

/-- a is the act of strictly maximum expected value: every other act is strictly worse. This is
    SEP's premise 3, "the act of maximum expected utility (when there is one)", read as the
    unique maximum. -/
def StrictBest {A : Type} (ev : A -> XVal) (a : A) : Prop :=
  forall b, Not (b = a) -> XVal.Lt (ev b) (ev a)

/-! ### A0050 - Pascal: the wager

  Pensees 233: "Let us weigh the gain and the loss in wagering that God is ... If you gain, you
  gain all; if you lose, you lose nothing"; "there is here an infinity of an infinitely happy
  life to gain, a chance of gain against a finite number of chances of loss, and what you stake
  is finite". SEP Sec. 4 states it in three premises: the decision table (infinity for wagering
  for God if God exists, finite f1, f2, f3 elsewhere); a positive probability of God's
  existence; the rule of maximum expected utility. -/

/-- The two acts: wager for God, wager against God. -/
inductive Act where
  | wagerFor
  | wagerAgainst

/-- A0050, the expected value of wagering for God is infinite whenever the probability of God is
    positive (`salvation`: the reward for wagering for an existing God is infinite; `positive`:
    the weight of "God exists" is not 0), whatever the other entries of the table. -/
theorem pascal_ev_for_infinite (u : Act -> Bool -> XVal) (g n : Nat)
    (salvation : u Act.wagerFor true = XVal.inf)
    (positive : 0 < g) :
    ev2 u g n Act.wagerFor = XVal.inf := by
  unfold ev2
  rw [salvation, XVal.scale_pos_inf positive]
  rfl

/-- A0050 (VALID) Premises: `salvation` (wagering for God, if God exists, gains "an infinity of an
    infinitely happy life"); `finite_rest` (wagering against God has a finite value in both
    states: "what you stake is finite", SEP's f2, f3); `positive` (the probability of God is
    positive: "a chance of gain"); `meu_rule` (the act of strictly maximum expected value is
    required). Conclusion: wagering for God is required. -/
theorem pascal_wager_valid (Required : Act -> Prop) (u : Act -> Bool -> XVal) (g n : Nat)
    (salvation : u Act.wagerFor true = XVal.inf)
    (finite_rest : forall s, exists r, u Act.wagerAgainst s = XVal.fin r)
    (positive : 0 < g)
    (meu_rule : forall a, StrictBest (ev2 u g n) a -> Required a) :
    Required Act.wagerFor := by
  apply meu_rule
  intro b hb
  cases b with
  | wagerFor => exact False.elim (hb rfl)
  | wagerAgainst =>
    rw [pascal_ev_for_infinite u g n salvation positive]
    cases finite_rest true with
    | intro r1 h1 =>
      cases finite_rest false with
      | intro r2 h2 =>
        cases XVal.scale_fin g r1 with
        | intro s1 e1 =>
          cases XVal.scale_fin n r2 with
          | intro s2 e2 =>
            have hag : ev2 u g n Act.wagerAgainst = XVal.fin (s1 + s2) := by
              unfold ev2
              rw [h1, h2, e1, e2]
              rfl
            rw [hag]
            exact XVal.fin_lt_inf (s1 + s2)

/-- Pascal's table with finite entries f1 (for, no God), f2 (against, God), f3 (against, no
    God), as in SEP Sec. 4. -/
def pascalTable (f1 f2 f3 : Int) : Act -> Bool -> XVal
  | Act.wagerFor, true => XVal.inf
  | Act.wagerFor, false => XVal.fin f1
  | Act.wagerAgainst, true => XVal.fin f2
  | Act.wagerAgainst, false => XVal.fin f3

/-- A0050, `positive` decisive (countermodel) Probability 0 for God (weights 0 and 1), table with
    f1 = 0, f2 = 0, f3 = 1 (a life without the wager is slightly better if there is no God).
    `salvation` and `finite_rest` hold; with the rule read as "required = strictly best",
    wagering for God is not strictly best: the expected values are 0 and 1. -/
theorem pascal_needs_positive_probability :
    pascalTable 0 0 1 Act.wagerFor true = XVal.inf /\
    (forall s, exists r, pascalTable 0 0 1 Act.wagerAgainst s = XVal.fin r) /\
    Not (StrictBest (ev2 (pascalTable 0 0 1) 0 1) Act.wagerFor) := by
  refine And.intro rfl (And.intro ?_ ?_)
  . intro s
    cases s with
    | true => exact Exists.intro 0 rfl
    | false => exact Exists.intro 1 rfl
  . intro h
    have h1 : (1 : Int) <= 0 := (h Act.wagerAgainst (fun e => Act.noConfusion e)).1
    exact absurd h1 (by decide)

/-- A table with a finite reward (100) for wagering for an existing God. -/
def finiteTable : Act -> Bool -> XVal
  | Act.wagerFor, true => XVal.fin 100
  | Act.wagerFor, false => XVal.fin 0
  | Act.wagerAgainst, true => XVal.fin 0
  | Act.wagerAgainst, false => XVal.fin 1

/-- A0050, `salvation` decisive (countermodel) A finite reward of 100, probability of God 1/1001
    (weights 1 and 1000), f1 = 0, f2 = 0, f3 = 1. `finite_rest` and `positive` hold; wagering for
    God is not strictly best: the (scaled) expected values are 100 and 1000. -/
theorem pascal_needs_infinite_reward :
    (forall s, exists r, finiteTable Act.wagerAgainst s = XVal.fin r) /\
    0 < 1 /\
    Not (StrictBest (ev2 finiteTable 1 1000) Act.wagerFor) := by
  refine And.intro ?_ (And.intro Nat.zero_lt_one ?_)
  . intro s
    cases s with
    | true => exact Exists.intro 0 rfl
    | false => exact Exists.intro 1 rfl
  . intro h
    have h1 : (1000 : Int) <= 100 := (h Act.wagerAgainst (fun e => Act.noConfusion e)).1
    exact absurd h1 (by decide)

theorem pascal_wager_valid_twin (Required : Act -> Prop) (u : Act -> Bool -> XVal) (g n : Nat)
    (salvation : u Act.wagerFor true = XVal.inf)
    (finite_rest : forall s, exists r, u Act.wagerAgainst s = XVal.fin r)
    (positive : 0 < g)
    (meu_rule : forall a, StrictBest (ev2 u g n) a -> Required a) :
    Required Act.wagerFor := by
  first | assumption | trivial | grind | solve_by_elim [pascal_wager_valid] | (apply pascal_wager_valid <;> assumption)

-- CONTROL A0050.1 pascal_wager_valid: drop premise "positive" (pascal_needs_positive_probability is a countermodel)
theorem pascal_control_positive (Required : Act -> Prop) (u : Act -> Bool -> XVal) (g n : Nat)
    (salvation : u Act.wagerFor true = XVal.inf)
    (finite_rest : forall s, exists r, u Act.wagerAgainst s = XVal.fin r)
    (meu_rule : forall a, StrictBest (ev2 u g n) a -> Required a) :
    Required Act.wagerFor := by
  first | assumption | trivial | grind | solve_by_elim [pascal_wager_valid] | (apply pascal_wager_valid <;> assumption)

-- CONTROL A0050.2 pascal_wager_valid: drop premise "salvation" (pascal_needs_infinite_reward is a countermodel)
theorem pascal_control_salvation (Required : Act -> Prop) (u : Act -> Bool -> XVal) (g n : Nat)
    (finite_rest : forall s, exists r, u Act.wagerAgainst s = XVal.fin r)
    (positive : 0 < g)
    (meu_rule : forall a, StrictBest (ev2 u g n) a -> Required a) :
    Required Act.wagerFor := by
  first | assumption | trivial | grind | solve_by_elim [pascal_wager_valid] | (apply pascal_wager_valid <;> assumption)

end Classics.Pascal
