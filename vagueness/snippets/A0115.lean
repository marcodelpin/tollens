/-
  A0115 (was V6) - contextualism: each step true in its own context
  Verdict: VALID (each step true in some context); INVALID (shifting-context countermodel); INCONSISTENT (one context for the whole chain)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Vagueness/Sorites.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean vagueness/snippets/A0115.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Vagueness.Context

/-- A context fixes a cutoff c for "heap"; the admissible contexts are lo <= c <= hi. -/
def HeapAt (c n : Nat) : Prop := c <= n

/-- A0115 (VALID) Every instance of tolerance, the pair n, n + 1 considered together (Raffman), is
    true in SOME admissible context, and in fact both members get the same verdict there. -/
theorem V6_each_step_true_somewhere (lo hi : Nat)
    -- [contextualist premise] at least two admissible contexts
    (wide : lo < hi) :
    forall n, Exists fun c => lo <= c /\ c <= hi /\ (HeapAt c (n + 1) <-> HeapAt c n) := by
  intro n
  unfold HeapAt
  by_cases hn : n + 1 = lo
  . exact Exists.intro hi (And.intro (by omega) (And.intro (Nat.le_refl hi)
      (Iff.intro (fun _ => by omega) (fun h => by omega))))
  . exact Exists.intro lo (And.intro (Nat.le_refl lo) (And.intro (by omega)
      (Iff.intro (fun h => by omega) (fun h => by omega))))

/-- The context assignment of the countermodel below: the premise about n grains is read with
    cutoff 5000, except the premise about 4999 grains, read with cutoff 6000. -/
def shiftCtx (n : Nat) : Nat := if n = 4999 then 6000 else 5000

/-- A0115 (INVALID, countermodel) With each tolerance premise read in its own context (ctx n), the
    base and every premise hold while the conclusion "a single grain is a heap" fails: the
    argument EQUIVOCATES on context. Contexts: cutoff 5000 everywhere except at n = 4999,
    whose premise is read with cutoff 6000. -/
theorem V6_shifting_context_countermodel :
    HeapAt 5000 10000 /\
      (forall n, HeapAt (shiftCtx n) (n + 1) -> HeapAt (shiftCtx n) n) /\
      Not (HeapAt 5000 1) := by
  unfold HeapAt
  refine And.intro (by decide) (And.intro ?_ (by decide))
  intro n h
  unfold shiftCtx at *
  split at h <;> split <;> omega

/-- A0115 (INCONSISTENT) Stanley's objection (2003): read with ellipsis, the chain of conditionals
    keeps ONE context throughout; then every premise is evaluated with the same cutoff and the
    classical sorites returns. Raffman (2005) rejects `oneContext` (vague words are not
    indexicals: "that elephant is big, and so is that flea"). -/
theorem V6_one_context_restores_paradox (ctx : Nat -> Nat) (c0 : Nat)
    -- [Stanley's premise] one context for the whole chain, the one of the base and of 1 grain
    (oneContext : forall n, ctx n = c0)
    -- [fact, stipulated] 10000 grains make a heap in the context of utterance
    (base : HeapAt c0 10000)
    -- [tolerance] each conditional true in its context
    (tolerance : forall n, HeapAt (ctx n) (n + 1) -> HeapAt (ctx n) n)
    -- [fact] a single grain is not a heap in the context of utterance
    (oneGrain : Not (HeapAt c0 1)) :
    False := by
  have t : forall n, HeapAt c0 (n + 1) -> HeapAt c0 n := by
    intro n h; have := tolerance n; rw [oneContext n] at this; exact this h
  have chain : forall k, HeapAt c0 (1 + k) -> HeapAt c0 1 := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih => intro h; exact ih (t (1 + k) (by rw [Nat.add_assoc]; exact h))
  exact oneGrain (chain 9999 base)

end Vagueness.Context

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Vagueness.Context.HeapAt
#print axioms Vagueness.Context.V6_each_step_true_somewhere
#print axioms Vagueness.Context.shiftCtx
#print axioms Vagueness.Context.V6_shifting_context_countermodel
#print axioms Vagueness.Context.V6_one_context_restores_paradox
