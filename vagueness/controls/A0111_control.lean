/-
  NEGATIVE CONTROL for A0111 (was V2) - the line-drawing form: bivalence alone yields a sharp line

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the positive form of a countermodel. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Vagueness.LineDrawing

/-- A0111 (VALID) With bivalence decided case by case (a decision procedure for "heap", which
    no one need know), a heap at `low + k` and a non-heap at `low` give a LAST non-heap n
    followed by a heap: n < low + k, not Heap n, Heap (n + 1). The proof is a search: no
    `Classical.choice` in its axiom report. -/
theorem line_of_decidable (Heap : Nat -> Prop) [DecidablePred Heap] (low : Nat) :
    forall k, Heap (low + k) -> Not (Heap low) ->
      Exists fun n => low <= n /\ n < low + k /\ Not (Heap n) /\ Heap (n + 1) := by
  intro k
  induction k with
  | zero => intro h hn; exact absurd h hn
  | succ k ih =>
    intro h hlow
    by_cases hk : Heap (low + k)
    . match ih hk hlow with
      | Exists.intro n hn =>
        exact Exists.intro n (And.intro hn.1 (And.intro (by have := hn.2.1; omega) hn.2.2))
    . exact Exists.intro (low + k) (And.intro (by omega) (And.intro (by omega)
        (And.intro hk (by rw [Nat.add_assoc]; exact h))))

/-- A0111 (VALID) The line-drawing sorites (SEP, section 2): from "10000 grains are a heap" and
    "a single grain is not a heap" ALONE there is an n between 1 and 10000 such that n grains
    are not a heap and n + 1 grains are. For an arbitrary proposition this uses excluded
    middle (the axiom report shows `Classical.choice`): it is exactly where bivalence enters. -/
theorem V2_line_drawing (Heap : Nat -> Prop)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    Exists fun n => 1 <= n /\ n < 10000 /\ Not (Heap n) /\ Heap (n + 1) := by
  have : DecidablePred Heap := fun n => Classical.propDecidable (Heap n)
  match line_of_decidable Heap 1 9999 base oneGrain with
  | Exists.intro n hn => exact Exists.intro n hn

/-- A0111 (VALID) The same conclusion as the negation of the tolerance principle: the classical
    reasoner who keeps the base and the single grain must reject tolerance (one instance at
    least is false). This direction needs no excluded middle. -/
theorem V2_not_tolerance (Heap : Nat -> Prop)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    Not (forall n, Heap (n + 1) -> Heap n) := by
  intro tolerance
  have chain : forall k, Heap (1 + k) -> Heap 1 := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih => intro h; exact ih (tolerance (1 + k) (by rw [Nat.add_assoc]; exact h))
  exact oneGrain (chain 9999 base)

/-- A0111 (countermodel) What `oneGrain` does for `V2_line_drawing`: when every number of grains
    is a heap, the base "10000 grains make a heap" holds and there is no n with n grains not a
    heap and n + 1 grains a heap. Without "a single grain is not a heap" the line does not
    follow. -/
theorem V2_line_drawing_all_heaps_countermodel :
    (fun (_ : Nat) => True) 10000 /\
      Not (Exists fun n => 1 <= n /\ n < 10000 /\ Not ((fun (_ : Nat) => True) n) /\
        (fun (_ : Nat) => True) (n + 1)) :=
  And.intro trivial (fun h => match h with | Exists.intro _ hn => hn.2.2.1 trivial)

theorem V2_not_tolerance_twin (Heap : Nat -> Prop)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    Not (forall n, Heap (n + 1) -> Heap n) := by
  intro tolerance
  have chain : forall k, Heap (1 + k) -> Heap 1 := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih => intro h; exact ih (tolerance (1 + k) (by rw [Nat.add_assoc]; exact h))
  exact oneGrain (chain 9999 base)

-- CONTROL A0111.1 the line of V2_line_drawing without "a single grain is not a heap", claimed when everything is a heap (V2_line_drawing_all_heaps_countermodel is a countermodel)
theorem V2_line_drawing_control :
    Exists fun n => 1 <= n /\ n < 10000 /\ Not ((fun (_ : Nat) => True) n) /\
      (fun (_ : Nat) => True) (n + 1) := by
  exact Exists.intro 1 (And.intro (by omega) (And.intro (by omega) (And.intro (by decide) trivial)))

-- CONTROL A0111.2 V2_not_tolerance: "a single grain is not a heap" weakened to "zero grains are not a heap"
theorem V2_not_tolerance_control (Heap : Nat -> Prop)
    (base : Heap 10000)
    (oneGrain : Not (Heap 0)) :
    Not (forall n, Heap (n + 1) -> Heap n) := by
  intro tolerance
  have chain : forall k, Heap (1 + k) -> Heap 1 := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih => intro h; exact ih (tolerance (1 + k) (by rw [Nat.add_assoc]; exact h))
  exact oneGrain (chain 9999 base)

end Vagueness.LineDrawing
