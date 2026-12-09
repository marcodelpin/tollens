/-
  A0116 (was V7) - nihilism: "heap" applies to nothing
  Verdict: VALID (no heaps); CONSISTENT (nihilist model); INCONSISTENT (embracing both sorites)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Vagueness/Sorites.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean vagueness/snippets/A0116.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Vagueness.Nihilism

/-- A0116 (VALID) Accepting the negative sorites as sound (Unger 1979, Wheeler 1979): from "a
    single grain is not a heap" and upward tolerance, no number of grains (from 1 on) is a
    heap. -/
theorem V7_no_heaps (Heap : Nat -> Prop)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1))
    -- [tolerance] if n grains are not a heap, neither are n + 1
    (toleranceUp : forall n, Not (Heap n) -> Not (Heap (n + 1))) :
    forall k, Not (Heap (1 + k)) := by
  intro k
  induction k with
  | zero => exact oneGrain
  | succ k ih => rw [<- Nat.add_assoc]; exact toleranceUp (1 + k) ih

/-- A0116 (CONSISTENT) The nihilist premise set: tolerance in both directions and "a single grain
    is not a heap" hold when "heap" is empty; the base (10000 grains are a heap) is false. -/
theorem V7_nihilist_model :
    let Heap := fun (_ : Nat) => False
    Not (Heap 1) /\ (forall n, Not (Heap n) -> Not (Heap (n + 1))) /\
      (forall n, Heap (n + 1) -> Heap n) /\ Not (Heap 10000) :=
  And.intro (fun h => h) (And.intro (fun _ _ h => h) (And.intro (fun _ h => h) (fun h => h)))

/-- A0116 (INCONSISTENT) Embracing EVERY sorites (SEP 3.4): the positive sorites ("a single grain
    is a heap; adding one keeps a heap") and the negative one cannot both be sound, since their
    unconditional premises contradict each other. -/
theorem V7_embrace_both (Heap : Nat -> Prop)
    -- [premise of the positive sorites] a single grain is a heap
    (oneGrainHeap : Heap 1)
    -- [premise of the negative sorites] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    False :=
  oneGrain oneGrainHeap

end Vagueness.Nihilism

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Vagueness.Nihilism.V7_no_heaps
#print axioms Vagueness.Nihilism.V7_nihilist_model
#print axioms Vagueness.Nihilism.V7_embrace_both
