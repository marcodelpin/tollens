/-
  NEGATIVE CONTROL for A0052 (was K25) - Hajek, Waging War on Pascal's Wager (2003): mixed strategies

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): each theorem with its decisive premise removed, and the positive form "wholehearted wagering is strictly better than every mixed strategy" (hajek_wholehearted_not_favoured refutes it), same generic proof.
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

/-! ### A0052 - Hajek: mixed strategies

  Hajek 2003, Sec. 3.1: "you toss a fair coin, and wager for God if the coin lands heads
  (probability 1/2); otherwise, you wager against God. By Pascal's lights, this strategy's
  expected value is the average of infinity and something finite ... This is infinite";
  "Pascal's specious step is to assume that only the action of wagering for God gets the
  infinite expected utility". A chance device with D equally likely outcomes; the strategy q
  wagers for God on q of them and against on the other D - q. q = D is wholehearted wagering
  for God, q = 0 wagering against. -/

/-- D times (g+n) times the expected value of the mixed strategy q (of D). -/
def evMixed (u : Act -> Bool -> XVal) (g n D q : Nat) : XVal :=
  XVal.add (XVal.scale q (ev2 u g n Act.wagerFor)) (XVal.scale (D - q) (ev2 u g n Act.wagerAgainst))

/-- A0052 (VALID) Premises: `salvation` and `positive` as in A0050; `some_chance` (the strategy
    wagers for God on at least one outcome of the device: positive probability of wagering for
    God). Conclusion: the strategy has infinite expected value, like wholehearted wagering. -/
theorem hajek_mixed_infinite (u : Act -> Bool -> XVal) (g n D q : Nat)
    (salvation : u Act.wagerFor true = XVal.inf)
    (positive : 0 < g)
    (some_chance : 0 < q) :
    evMixed u g n D q = XVal.inf := by
  unfold evMixed
  rw [pascal_ev_for_infinite u g n salvation positive, XVal.scale_pos_inf some_chance]
  rfl

/-- A0052, wholehearted wagering is not favoured (VALID) With a device of at least two outcomes
    (`genuine_mix`), the pure strategy q = D (wager for God) is not strictly better than every
    other strategy: q = 1 ties with it. So the rule of A0050, applied to the acts including mixed
    strategies, does not require wholehearted wagering for God. -/
theorem hajek_wholehearted_not_favoured (u : Act -> Bool -> XVal) (g n D : Nat)
    (salvation : u Act.wagerFor true = XVal.inf)
    (positive : 0 < g)
    (genuine_mix : 1 < D) :
    Not (forall q, q <= D -> Not (q = D) -> XVal.Lt (evMixed u g n D q) (evMixed u g n D D)) := by
  intro h
  have hl := h 1 (Nat.le_of_lt genuine_mix) (Nat.ne_of_lt genuine_mix)
  rw [hajek_mixed_infinite u g n D 1 salvation positive Nat.zero_lt_one] at hl
  exact XVal.inf_not_lt _ hl

theorem hajek_mixed_infinite_twin (u : Act -> Bool -> XVal) (g n D q : Nat)
    (salvation : u Act.wagerFor true = XVal.inf)
    (positive : 0 < g)
    (some_chance : 0 < q) :
    evMixed u g n D q = XVal.inf := by
  first | assumption | trivial | grind | solve_by_elim [hajek_mixed_infinite] | (apply hajek_mixed_infinite <;> assumption)

theorem hajek_wholehearted_not_favoured_twin (u : Act -> Bool -> XVal) (g n D : Nat)
    (salvation : u Act.wagerFor true = XVal.inf)
    (positive : 0 < g)
    (genuine_mix : 1 < D) :
    Not (forall q, q <= D -> Not (q = D) -> XVal.Lt (evMixed u g n D q) (evMixed u g n D D)) := by
  first | assumption | trivial | grind | solve_by_elim [hajek_wholehearted_not_favoured] | (apply hajek_wholehearted_not_favoured <;> assumption)

-- CONTROL A0052.1 hajek_mixed_infinite: drop premise "some_chance" (q = 0 is wagering against, finite when the table is)
theorem hajek_control_some_chance (u : Act -> Bool -> XVal) (g n D q : Nat)
    (salvation : u Act.wagerFor true = XVal.inf)
    (positive : 0 < g) :
    evMixed u g n D q = XVal.inf := by
  first | assumption | trivial | grind | solve_by_elim [hajek_mixed_infinite] | (apply hajek_mixed_infinite <;> assumption)

-- CONTROL A0052.2 the positive form: wholehearted wagering strictly better than every other strategy of the device (hajek_wholehearted_not_favoured refutes it)
theorem hajek_control_favoured (u : Act -> Bool -> XVal) (g n D : Nat)
    (salvation : u Act.wagerFor true = XVal.inf)
    (finite_rest : forall s, exists r, u Act.wagerAgainst s = XVal.fin r)
    (positive : 0 < g)
    (genuine_mix : 1 < D) :
    forall q, q <= D -> Not (q = D) -> XVal.Lt (evMixed u g n D q) (evMixed u g n D D) := by
  first | assumption | trivial | grind | solve_by_elim [hajek_mixed_infinite] | (apply hajek_mixed_infinite <;> assumption)

-- CONTROL A0052.3 hajek_wholehearted_not_favoured: drop premise "positive" (with probability 0 for God every strategy is finite)
theorem hajek_control_positive (u : Act -> Bool -> XVal) (g n D : Nat)
    (salvation : u Act.wagerFor true = XVal.inf)
    (genuine_mix : 1 < D) :
    Not (forall q, q <= D -> Not (q = D) -> XVal.Lt (evMixed u g n D q) (evMixed u g n D D)) := by
  first | assumption | trivial | grind | solve_by_elim [hajek_wholehearted_not_favoured] | (apply hajek_wholehearted_not_favoured <;> assumption)

end Classics.Pascal
