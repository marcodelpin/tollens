/-
  NEGATIVE CONTROL for A0112 (was V3) - epistemicism: a sharp cutoff, unknown

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the positive form of a countermodel. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Vagueness.Epistemic

/-- The epistemicist model: "heap" has a sharp cutoff c (c grains or more), whose location
    we do not know. -/
def HeapAt (c n : Nat) : Prop := c <= n

/-- A0112 (CONSISTENT) With a cutoff c between 2 and 10000 (any such c; which one is unknown),
    the base and "a single grain is not a heap" hold, and the tolerance conditional holds at
    every n EXCEPT n = c - 1, where it is false. The premise rejected is tolerance, by exactly
    one instance. -/
theorem V3_sharp_cutoff_model (c : Nat)
    -- [epistemicist premise] the cutoff lies somewhere between 2 and 10000 grains
    (low : 2 <= c) (high : c <= 10000) :
    HeapAt c 10000 /\ Not (HeapAt c 1) /\
      (forall n, Not (n + 1 = c) -> HeapAt c (n + 1) -> HeapAt c n) /\
      Not (HeapAt c c -> HeapAt c (c - 1)) := by
  unfold HeapAt
  refine And.intro (by omega) (And.intro (by omega) (And.intro ?_ ?_))
  . intro n hn h; omega
  . intro h; have := h (Nat.le_refl c); omega

/-- Knowledge with a margin for error e (Williamson): P is KNOWN at n only if P holds at every
    m within e of n. -/
def Known (P : Nat -> Prop) (e n : Nat) : Prop := forall m, n <= m + e -> m <= n + e -> P m

/-- A0112 (VALID) Margin for error gives a TRUE tolerance principle about knowledge: if n + 1
    grains are known to be a heap (margin e >= 1), then n grains are a heap. The epistemicist
    explanation of why tolerance seems true: its knowledge version is true. -/
theorem V3_margin_tolerance (P : Nat -> Prop) (e n : Nat)
    -- [epistemic premise] knowledge is inexact: a margin of at least one grain
    (margin : 1 <= e)
    (known : Known P e (n + 1)) :
    P n :=
  known n (by omega) (by omega)

/-- A0112 (VALID) Hence the cutoff is never KNOWN: no n is known to be a non-heap while n + 1 is
    known to be a heap. Any predicate, any cutoff, any margin of at least one grain. -/
theorem V3_cutoff_unknowable (P : Nat -> Prop) (e n : Nat)
    -- [epistemic premise] knowledge is inexact: a margin of at least one grain
    (margin : 1 <= e)
    (knownHeap : Known P e (n + 1))
    (knownNotHeap : Known (fun m => Not (P m)) e n) :
    False :=
  knownNotHeap n (by omega) (by omega) (knownHeap n (by omega) (by omega))

/-- A0112 (INCONSISTENT) The objection "what could fix the cutoff?" (SEP 3.2): if the meaning of
    "heap" supervenes on use (same use, same application) and use does not distinguish n from
    n + 1 grains at any n, tolerance follows, and the classical set is inconsistent again. The
    epistemicist (Williamson) answers by denying `useTolerant`: the dispositions of all
    speakers, taken together, do differ somewhere. -/
theorem V3_supervenience_on_tolerant_use (Heap : Nat -> Prop) (use : Nat -> Nat)
    -- [semantic premise] meaning supervenes on use: same use, same application of "heap"
    (supervenience : forall n m, use n = use m -> (Heap n <-> Heap m))
    -- [premise about use] use never distinguishes n grains from n + 1
    (useTolerant : forall n, use (n + 1) = use n)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    False := by
  have tolerance : forall n, Heap (n + 1) -> Heap n :=
    fun n h => (supervenience (n + 1) n (useTolerant n)).mp h
  have chain : forall k, Heap (1 + k) -> Heap 1 := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih => intro h; exact ih (tolerance (1 + k) (by rw [Nat.add_assoc]; exact h))
  exact oneGrain (chain 9999 base)

theorem V3_cutoff_unknowable_twin (P : Nat -> Prop) (e n : Nat)
    -- [epistemic premise] knowledge is inexact: a margin of at least one grain
    (margin : 1 <= e)
    (knownHeap : Known P e (n + 1))
    (knownNotHeap : Known (fun m => Not (P m)) e n) :
    False :=
  knownNotHeap n (by omega) (by omega) (knownHeap n (by omega) (by omega))

theorem V3_supervenience_on_tolerant_use_twin (Heap : Nat -> Prop) (use : Nat -> Nat)
    -- [semantic premise] meaning supervenes on use: same use, same application of "heap"
    (supervenience : forall n m, use n = use m -> (Heap n <-> Heap m))
    -- [premise about use] use never distinguishes n grains from n + 1
    (useTolerant : forall n, use (n + 1) = use n)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    False := by
  have tolerance : forall n, Heap (n + 1) -> Heap n :=
    fun n h => (supervenience (n + 1) n (useTolerant n)).mp h
  have chain : forall k, Heap (1 + k) -> Heap 1 := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih => intro h; exact ih (tolerance (1 + k) (by rw [Nat.add_assoc]; exact h))
  exact oneGrain (chain 9999 base)

-- CONTROL A0112.1 V3_cutoff_unknowable: exact knowledge (no margin, e >= 0 only)
theorem V3_cutoff_unknowable_control (P : Nat -> Prop) (e n : Nat)
    (margin : 0 <= e)
    (knownHeap : Known P e (n + 1))
    (knownNotHeap : Known (fun m => Not (P m)) e n) :
    False :=
  knownNotHeap n (by omega) (by omega) (knownHeap n (by omega) (by omega))

-- CONTROL A0112.2 V3_sharp_cutoff_model: claim tolerance holds at the cutoff too
theorem V3_tolerance_at_cutoff_control (c : Nat) (low : 2 <= c) (high : c <= 10000) :
    HeapAt c c -> HeapAt c (c - 1) := by
  unfold HeapAt
  intro h
  omega

-- CONTROL A0112.3 V3_supervenience_on_tolerant_use: use tolerant only up to 5000 grains
theorem V3_supervenience_control (Heap : Nat -> Prop) (use : Nat -> Nat)
    (supervenience : forall n m, use n = use m -> (Heap n <-> Heap m))
    (useTolerant : forall n, n < 5000 -> use (n + 1) = use n)
    (base : Heap 10000)
    (oneGrain : Not (Heap 1)) :
    False := by
  have tolerance : forall n, Heap (n + 1) -> Heap n :=
    fun n h => (supervenience (n + 1) n (useTolerant n)).mp h
  have chain : forall k, Heap (1 + k) -> Heap 1 := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih => intro h; exact ih (tolerance (1 + k) (by rw [Nat.add_assoc]; exact h))
  exact oneGrain (chain 9999 base)

end Vagueness.Epistemic
