/-
  A0059 (was K32) - Eternal recurrence (WP 1066) and Simmel's three wheels
  Verdict: VALID: finitely many states, infinite time and a deterministic law give a state that recurs, and from then on the series repeats for ever (pigeonhole); INVALID without finitely many states (an injective law on the natural numbers; Simmel's three wheels: three elements, infinitely many configurations, the aligned one never recurs); INVALID that THIS state recurs (constant law on two states)
  Interpretive caveat: most of Nietzsche is not written as premise-conclusion arguments; this is one reconstruction from the secondary literature, an interpretive choice, and other readings exist. The cosmological reading is the one of the notes and of Simmel; many commentators read Gay Science 341 as a practical thought experiment, to which this verdict does not apply.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Nietzsche.lean of the repository (same statements, same proofs);
  they use no definition from Proofs/Core/.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0059.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Classics.Nietzsche

/-! ### A0059 - The eternal recurrence: finitely many states, infinite time

  The note WP 1066: if the universe is "a definite quantity of energy, a definite number of
  centres of energy", it must go through "a calculable number of combinations"; in infinite
  time every combination recurs, and since "every one of these combinations would determine
  the whole series in the same order", the series is circular. Encoding: `S` the states of
  the world, `f` the deterministic law (the next state), `orbit f x n` the state after n
  steps from x. Time is the natural numbers: infinitely many steps. -/

/-- The state after n steps from x under the law f. -/
def orbit {S : Type} (f : S -> S) (x : S) : Nat -> S
  | 0 => x
  | n + 1 => f (orbit f x n)

/-- Finitely many states: an injective code of the states into {0, ..., n - 1}. -/
def FinitelyManyStates (S : Type) : Prop :=
  exists (n : Nat) (code : S -> Nat), (forall s, code s < n) /\ (forall s t, code s = code t -> s = t)

/-- Bounded search: either some i <= n has g i = v, or none does. -/
theorem bounded_search (g : Nat -> Nat) (v : Nat) :
    forall n, (exists i, i <= n /\ g i = v) \/ (forall i, i <= n -> Not (g i = v))
  | 0 =>
    if h : g 0 = v then Or.inl (Exists.intro 0 (And.intro (Nat.le_refl 0) h))
    else Or.inr (fun i hi he => by
      have h0 : i = 0 := by omega
      rw [h0] at he
      exact h he)
  | n + 1 =>
    match bounded_search g v n with
    | Or.inl h =>
      match h with
      | Exists.intro i hi => Or.inl (Exists.intro i (And.intro (by omega) hi.2))
    | Or.inr hno =>
      if h : g (n + 1) = v then Or.inl (Exists.intro (n + 1) (And.intro (Nat.le_refl _) h))
      else Or.inr (fun i hi he => by
        cases Nat.lt_or_ge i (n + 1) with
        | inl hlt => exact hno i (by omega) he
        | inr hge =>
          have h1 : i = n + 1 := by omega
          rw [h1] at he
          exact h he)

/-- The pigeonhole principle: n + 1 values below n, two of them equal. Proof by induction on
    n: if the last value repeats an earlier one, done; otherwise squeeze the others below n. -/
theorem pigeonhole : forall (n : Nat) (g : Nat -> Nat), (forall k, k <= n -> g k < n) ->
    exists i j, i < j /\ j <= n /\ g i = g j
  | 0, g, hg => False.elim (Nat.not_lt_zero _ (hg 0 (Nat.le_refl 0)))
  | n + 1, g, hg => by
    cases bounded_search g (g (n + 1)) n with
    | inl h =>
      cases h with
      | intro i hi =>
        exact Exists.intro i (Exists.intro (n + 1)
          (And.intro (by omega) (And.intro (Nat.le_refl _) hi.2)))
    | inr hno =>
      have hv : g (n + 1) < n + 1 := hg (n + 1) (Nat.le_refl _)
      have hb : forall k, k <= n ->
          (fun k => if g k < g (n + 1) then g k else g k - 1) k < n := by
        intro k hk
        have hk1 : g k < n + 1 := hg k (by omega)
        have hne : Not (g k = g (n + 1)) := hno k hk
        show (if g k < g (n + 1) then g k else g k - 1) < n
        split <;> omega
      cases pigeonhole n (fun k => if g k < g (n + 1) then g k else g k - 1) hb with
      | intro i hij =>
        cases hij with
        | intro j h =>
          have hi : Not (g i = g (n + 1)) := hno i (by omega)
          have hj : Not (g j = g (n + 1)) := hno j (by omega)
          have he := h.2.2
          refine Exists.intro i (Exists.intro j (And.intro h.1 (And.intro (by omega) ?_)))
          revert he
          show (if g i < g (n + 1) then g i else g i - 1) =
              (if g j < g (n + 1) then g j else g j - 1) -> g i = g j
          split <;> split <;> omega

/-- A0059 (VALID) Finitely many states, infinite time, a deterministic law: some state recurs.
    Premise `finite_states` (WP 1066: "a definite number of centres of energy", read as
    finitely many states); the law `f` and the infinity of time are built into `orbit`. -/
theorem recurrence {S : Type} (f : S -> S) (x : S) (finite_states : FinitelyManyStates S) :
    exists i j, i < j /\ orbit f x i = orbit f x j := by
  cases finite_states with
  | intro n h =>
    cases h with
    | intro code hc =>
      cases pigeonhole n (fun k => code (orbit f x k)) (fun k _ => hc.1 _) with
      | intro i hij =>
        cases hij with
        | intro j h => exact Exists.intro i (Exists.intro j (And.intro h.1 (hc.2 _ _ h.2.2)))

/-- Once a state recurs, the whole series after it recurs in the same order, for ever: WP 1066,
    "every one of these combinations would determine the whole series in the same order". -/
theorem orbit_shift {S : Type} (f : S -> S) (x : S) (i j : Nat)
    (h : orbit f x i = orbit f x j) : forall m, orbit f x (i + m) = orbit f x (j + m)
  | 0 => h
  | m + 1 => congrArg f (orbit_shift f x i j h m)

/-- A0059 (VALID) From some time i on, the history repeats with period j - i, for ever. Time
    starts at 0 here, so this is FUTURE repetition only. That the circular movement "has already
    repeated itself an infinite number of times" (WP 1066) is a claim about the past, and it is
    not shown here. -/
theorem recurrence_forever {S : Type} (f : S -> S) (x : S) (finite_states : FinitelyManyStates S) :
    exists i j, i < j /\ forall m, orbit f x (i + m) = orbit f x (j + m) := by
  cases recurrence f x finite_states with
  | intro i hij =>
    cases hij with
    | intro j h => exact Exists.intro i (Exists.intro j (And.intro h.1 (orbit_shift f x i j h.2)))

/-- The successor law on the natural numbers: after k steps from x the state is x + k. -/
theorem orbit_succ (x : Nat) : forall k, orbit Nat.succ x k = x + k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (orbit_succ x k)

/-- A0059 (INVALID without finitely many states) Countermodel: infinitely many states (the natural
    numbers), the law "next state" is deterministic and even injective (reversible), and no
    state ever recurs. This is the abstract form of Simmel's counterexample. -/
theorem infinite_states_no_recurrence :
    (forall s t : Nat, Nat.succ s = Nat.succ t -> s = t) /\
    Not (exists i j, i < j /\ orbit Nat.succ 0 i = orbit Nat.succ 0 j) := by
  refine And.intro (fun s t h => Nat.succ.inj h) ?_
  intro h
  cases h with
  | intro i hij =>
    cases hij with
    | intro j h =>
      have he := h.2
      rw [orbit_succ, orbit_succ] at he
      omega

/-- Simmel's three wheels on one axis, each with a marked point. -/
inductive Wheel where
  | first
  | second
  | third

/-- A configuration, observed each time the first wheel completes a whole turn: for each wheel,
    the index of the position of its mark. The first wheel is back at the thread; the second,
    twice as fast, is back too; the third turns at 1/pi of the first's speed, and after k whole
    turns of the first its mark is at the k-th of infinitely many distinct positions (k / pi
    is never a whole number). The irrationality of pi is not proved here: it is what the
    index k stands for. -/
def wheelStep (c : Wheel -> Nat) : Wheel -> Nat
  | Wheel.first => 0
  | Wheel.second => 0
  | Wheel.third => c Wheel.third + 1

/-- The starting configuration: the three marks lined up under the thread. -/
def aligned : Wheel -> Nat := fun _ => 0

/-- The third wheel's index after k steps is k. -/
theorem wheels_third (k : Nat) : orbit wheelStep aligned k Wheel.third = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

/-- A0059 (INVALID, Simmel 1907) Finitely many ELEMENTS (three wheels) do not give finitely many
    STATES: the elements are finite (`FinitelyManyStates Wheel`), and no configuration of the
    three wheels ever recurs, in particular not the aligned one. "Die Endlichkeit in der Zahl
    der Elemente bewirkt also ... durchaus nicht mit Notwendigkeit, dass die Situation
    irgendeines Momentes sich unveraendert wiederhole." -/
theorem simmel_three_wheels :
    FinitelyManyStates Wheel /\
    Not (exists i j, i < j /\ orbit wheelStep aligned i = orbit wheelStep aligned j) := by
  refine And.intro ?_ ?_
  . refine Exists.intro 3 (Exists.intro
      (fun w => match w with | Wheel.first => 0 | Wheel.second => 1 | Wheel.third => 2) ?_)
    refine And.intro ?_ ?_
    . intro s
      cases s <;> decide
    . intro s t h
      cases s <;> cases t <;> first | rfl | exact absurd h (by decide)
  . intro h
    cases h with
    | intro i hij =>
      cases hij with
      | intro j h =>
        have he := congrFun h.2 Wheel.third
        rw [wheels_third, wheels_third] at he
        omega

/-- A0059 (INVALID, the present moment) Finitely many states and a deterministic law make SOME
    state recur, not necessarily THIS one (Gay Science 341: "this moment" must come again).
    Countermodel: two states, the constant law "false"; the starting state `true` never
    returns. A repair premise is reversibility (an injective law), as in Arrowood's
    `all_periodic`. Another is an infinite past, which Nietzsche states in the same note (WP
    1066: the universe "never began to develop"): with no first state, the present one already
    lies on the cycle (`loop_of_finite_range` in MARKUS-LEARNING/eternal-recurrence, Lean 4).
    Neither is formalized here. -/
theorem present_need_not_return :
    FinitelyManyStates Bool /\
    (forall k, 0 < k -> Not (orbit (fun _ => false) true k = true)) := by
  refine And.intro ?_ ?_
  . refine Exists.intro 2 (Exists.intro (fun b => if b then 1 else 0) (And.intro ?_ ?_))
    . intro s
      cases s <;> decide
    . intro s t h
      cases s <;> cases t <;> first | rfl | exact absurd h (by decide)
  . intro k hk
    cases k with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ k => exact Bool.noConfusion

end Classics.Nietzsche

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Nietzsche.bounded_search
#print axioms Classics.Nietzsche.pigeonhole
#print axioms Classics.Nietzsche.recurrence
#print axioms Classics.Nietzsche.orbit_shift
#print axioms Classics.Nietzsche.recurrence_forever
#print axioms Classics.Nietzsche.orbit_succ
#print axioms Classics.Nietzsche.infinite_states_no_recurrence
#print axioms Classics.Nietzsche.wheels_third
#print axioms Classics.Nietzsche.simmel_three_wheels
#print axioms Classics.Nietzsche.present_need_not_return
