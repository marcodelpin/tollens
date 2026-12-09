/-
  NEGATIVE CONTROL for A0116 (was V7) - nihilism: "heap" applies to nothing

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the positive form of a countermodel. Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

theorem V7_no_heaps_twin (Heap : Nat -> Prop)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1))
    -- [tolerance] if n grains are not a heap, neither are n + 1
    (toleranceUp : forall n, Not (Heap n) -> Not (Heap (n + 1))) :
    forall k, Not (Heap (1 + k)) := by
  intro k
  induction k with
  | zero => exact oneGrain
  | succ k ih => rw [<- Nat.add_assoc]; exact toleranceUp (1 + k) ih

-- CONTROL A0116.1 V7_no_heaps: "a single grain is not a heap" weakened to "zero grains are not a heap"
theorem V7_no_heaps_control (Heap : Nat -> Prop)
    (oneGrain : Not (Heap 0))
    (toleranceUp : forall n, Not (Heap n) -> Not (Heap (n + 1))) :
    forall k, Not (Heap (1 + k)) := by
  intro k
  induction k with
  | zero => exact oneGrain
  | succ k ih => rw [<- Nat.add_assoc]; exact toleranceUp (1 + k) ih

-- CONTROL A0116.2 V7_nihilist_model: claim the empty "heap" satisfies the base
theorem V7_nihilist_base_control : (fun (_ : Nat) => False) 10000 := by decide

end Vagueness.Nihilism
