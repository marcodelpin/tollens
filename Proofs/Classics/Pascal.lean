/-
  Classic arguments - Pascal's wager (Pensees, "Infini rien": Brunschvicg 233, Lafuma 418), the
  many-gods objection (Diderot), and Hajek's mixed strategies ("Waging War on Pascal's Wager",
  Philosophical Review 112, 2003).

  Our verdicts:
  - A0050 Pascal: VALID under the stated decision rule. With utilities in a type with an infinite
    top (`XVal`), "wager for God" has infinite expected value for ANY positive probability of
    God's existence, "wager against" a finite one, so the rule "do the act of strictly maximum
    expected value" requires wagering for God (`pascal_wager_valid`). Both the positive
    probability and the infinite reward are decisive: with probability 0
    (`pascal_needs_positive_probability`) or with a large but finite reward
    (`pascal_needs_infinite_reward`) wagering against does better in a countermodel.
  - A0051 many gods: two incompatible religions each promise an infinite reward to their own
    believers; with positive probability for both, both bets have infinite expected value
    (`many_gods_both_infinite`), no act is strictly best (`many_gods_no_strict_best`), and the
    rule, read as the only ground of a requirement, requires nothing (`many_gods_rule_selects_nothing`):
    the wager no longer selects a unique bet. A tie-breaking premise (bet on the more probable
    god, Schlesinger 1994 as reported by SEP) restores a unique answer
    (`many_gods_tiebreak_valid`): the answer comes from that premise, not from the wager.
  - A0052 Hajek's mixed strategy: a strategy that wagers for God with ANY positive probability
    (a coin, a die) also has infinite expected value (`hajek_mixed_infinite`), so wholehearted
    wagering is not strictly better than a mixed strategy (`hajek_wholehearted_not_favoured`):
    VALID in the encoding.

  Sources (checked 2026-12-07):
  - B. Pascal, Pensees, tr. W. F. Trotter (1910), no. 233 (Brunschvicg numbering). Project
    Gutenberg eBook 18269, https://www.gutenberg.org/ebooks/18269 ; the same fragment is Lafuma
    418, Sellier 680 ("Preuves par discours I", called "Infini rien"),
    https://www.penseesdepascal.fr/General/Infini.php
  - D. Diderot, Addition aux Pensees philosophiques, LIX: "Un iman en peut dire tout autant que
    Pascal". Wikisource,
    https://fr.wikisource.org/wiki/Pens%C3%A9es_philosophiques/Addition_aux_Pens%C3%A9es_philosophiques
  - A. Hajek, "Waging War on Pascal's Wager", Philosophical Review 112 (2003) 27-56, Sec. 2-3.1,
    https://doi.org/10.1215/00318108-112-1-27 (open copy: http://hdl.handle.net/1885/55737)
  - A. Hajek, "Pascal's Wager", Stanford Encyclopedia of Philosophy, Sec. 4 (the three premises,
    the extended arithmetic), 5.1 (many gods), 5.4 (mixed strategies), 7 (belief at will),
    https://plato.stanford.edu/entries/pascal-wager/

  Main declarations: XVal, XVal.add, XVal.scale, XVal.Le, XVal.Lt, ev2, StrictBest; A0050
  pascal_ev_for_infinite, pascal_wager_valid (VALID), pascal_needs_positive_probability,
  pascal_needs_infinite_reward (countermodels); A0051 many_gods_both_infinite,
  many_gods_no_strict_best, many_gods_rule_selects_nothing, many_gods_tiebreak_valid; A0052
  hajek_mixed_infinite, hajek_wholehearted_not_favoured.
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

end Classics.Pascal
