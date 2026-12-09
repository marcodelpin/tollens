/-
  A0110 (was V1) - the classical sorites: an inconsistent premise set
  Verdict: INCONSISTENT (conditional, inductive and negative forms); CONSISTENT (every two of the three claims)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Vagueness/Sorites.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean vagueness/snippets/A0110.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Vagueness.Classical

/-- The tolerance principle applied k times (finite chain, one premise per step below `top`):
    if every step below `top` passes "heap" down, a heap at n + k <= top gives a heap at n. -/
theorem chain_down (Heap : Nat -> Prop) (top : Nat)
    (tolerance : forall n, n < top -> Heap (n + 1) -> Heap n) :
    forall k n, n + k <= top -> Heap (n + k) -> Heap n := by
  intro k
  induction k with
  | zero => intro n _ h; exact h
  | succ k ih =>
    intro n hle h
    have h1 : Heap (n + k + 1) := by rw [Nat.add_assoc]; exact h
    exact ih n (by omega) (tolerance (n + k) (by omega) h1)

/-- A0110 (INCONSISTENT) The conditional form: 9999 premises "if n + 1 grains make a heap, so do n
    grains" (n < 10000), with 10000 grains a heap, contradict "a single grain is not a heap". -/
theorem V1_conditional_sorites (Heap : Nat -> Prop)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [tolerance] one grain less never turns a heap into a non-heap (one premise per n < 10000)
    (tolerance : forall n, n < 10000 -> Heap (n + 1) -> Heap n)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    False :=
  oneGrain (chain_down Heap 10000 tolerance 9999 1 (by omega) base)

/-- A0110 (INCONSISTENT) The inductive form: the same with the tolerance principle universally
    quantified. It is weaker to state and as fatal: only its instances below 10000 are used. -/
theorem V1_inductive_sorites (Heap : Nat -> Prop)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [tolerance] for every n: if n + 1 grains make a heap, so do n grains
    (tolerance : forall n, Heap (n + 1) -> Heap n)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    False :=
  V1_conditional_sorites Heap base (fun n _ h => tolerance n h) oneGrain

/-- A0110 (INCONSISTENT) The negative form, read upward: "if n grains are not a heap, neither are
    n + 1" (the shape in which the paradox is usually told). Same three claims. Turning the
    upward form into the downward one uses excluded middle (`Classical.byContradiction`). -/
theorem V1_negative_sorites (Heap : Nat -> Prop)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [tolerance] for every n: if n grains are not a heap, n + 1 grains are not one either
    (toleranceUp : forall n, Not (Heap n) -> Not (Heap (n + 1)))
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    False :=
  V1_inductive_sorites Heap base
    (fun n h => Classical.byContradiction fun hn => toleranceUp n hn h) oneGrain

/-- A0110 (CONSISTENT, three times) Every TWO of the three claims hold together: the set is
    minimally inconsistent, so logic says that one must go, not which. Each response below
    keeps two and drops (or reinterprets) the third.
    (a) without the base: nothing is a heap (A0116, nihilism);
    (b) without "a single grain is not a heap": everything is a heap;
    (c) without tolerance: a sharp cutoff, here at 5000 grains (A0112, epistemicism). -/
theorem V1_every_pair_consistent :
    ((forall n : Nat, (fun _ => False) (n + 1) -> (fun _ => False) n) /\
      Not ((fun (_ : Nat) => False) 1)) /\
    ((fun (_ : Nat) => True) 10000 /\
      (forall n : Nat, (fun _ => True) (n + 1) -> (fun _ => True) n)) /\
    ((fun (n : Nat) => 5000 <= n) 10000 /\ Not ((fun (n : Nat) => 5000 <= n) 1)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . exact And.intro (fun _ h => h) (fun h => h)
  . exact And.intro trivial (fun _ _ => trivial)
  . exact And.intro (by decide) (by decide)

end Vagueness.Classical

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Vagueness.Classical.chain_down
#print axioms Vagueness.Classical.V1_conditional_sorites
#print axioms Vagueness.Classical.V1_inductive_sorites
#print axioms Vagueness.Classical.V1_negative_sorites
#print axioms Vagueness.Classical.V1_every_pair_consistent
