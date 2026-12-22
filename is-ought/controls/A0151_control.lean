/-
  NEGATIVE CONTROL for A0151 - the logical reading: a barrier between fact sentences and ought sentences

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with a premise removed or replaced.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace IsOught.Hume

/-- [definition] A model: worlds, one of them actual, atomic facts at each world, and the worlds
    where all that ought to be is the case (ideal worlds). The field `serial` is a condition on
    obligation carried by the definition: there is at least one ideal world. The ideal worlds are the
    same seen from every world, which makes these models a subclass of those of Restall and Russell. -/
structure DModel where
  World : Type
  actual : World
  holds : Nat -> World -> Prop
  ideal : World -> Prop
  serial : exists w, ideal w

/-- [definition] The atomic fact n: it holds at the actual world. -/
def fact (n : Nat) (M : DModel) : Prop := M.holds n M.actual

/-- [definition] It ought to be that n: n holds at every ideal world. -/
def ought (n : Nat) (M : DModel) : Prop := forall w, M.ideal w -> M.holds n w

/-- [definition] M' extends M: the worlds of M are kept, with the same actual world, the same facts
    and the same ideal worlds among them; M' may add worlds, ideal ones included. -/
def Extends (M M' : DModel) : Prop :=
  exists f : M.World -> M'.World, (forall v w, f v = f w -> v = w) /\ f M.actual = M'.actual /\
    (forall n w, M.holds n w <-> M'.holds n (f w)) /\ (forall w, M.ideal w <-> M'.ideal (f w))

/-- [definition] A sentence is preserved by R when it stays true along R (Definition 3 of the paper). -/
def Preserved (R : DModel -> DModel -> Prop) (A : DModel -> Prop) : Prop :=
  forall M M', R M M' -> A M -> A M'

/-- [definition] A sentence is fragile under R when, wherever it is true, R leads to a model where
    it is false (Definition 4 of the paper). -/
def Fragile (R : DModel -> DModel -> Prop) (A : DModel -> Prop) : Prop :=
  forall M, A M -> exists M', R M M' /\ Not (A M')

/-- [definition] A fact sentence: its truth depends only on the atomic facts at the actual world. -/
def FactOnly (A : DModel -> Prop) : Prop :=
  forall M M', (forall n, fact n M <-> fact n M') -> (A M <-> A M')

-- IO3_barrier (VALID). One line per hypothesis, what it means:
--   satisfiable [definition]: the premises X can be true together (condition (a) of Theorem 5, F0180)
--   preserved [definition]: every premise in X is preserved by R (condition (c) of Theorem 5, F0180)
--   fragile [definition]: the conclusion A is fragile under R (condition (b) of Theorem 5, F0180)
/-- A0151 (VALID) The barrier theorem: satisfiable premises that R preserves do not entail a
    conclusion that is fragile under R. -/
theorem IO3_barrier (R : DModel -> DModel -> Prop) (X : (DModel -> Prop) -> Prop) (A : DModel -> Prop)
    (satisfiable : exists M, forall B, X B -> B M)
    (preserved : forall B, X B -> Preserved R B)
    (fragile : Fragile R A) :
    Not (forall M, (forall B, X B -> B M) -> A M) := by
  have satisfiable : exists M, forall B, X B -> B M := by assumption
  intro entails
  cases satisfiable with
  | intro M hM =>
    cases fragile M (entails M hM) with
    | intro M' h => exact h.2 (entails M' (fun B hB => preserved B hB M M' h.1 (hM B hB)))

/-- Lemma for A0151: an extension keeps the atomic facts at the actual world. -/
theorem IO3_facts_kept :
    forall M M', Extends M M' -> forall n, fact n M <-> fact n M' := by
  intro M M' h n
  cases h with
  | intro f hf =>
    have e := hf.2.2.1 n M.actual
    rw [hf.2.1] at e
    exact e

/-- A0151 (VALID, no premise) "It ought to be that n" is fragile: add an ideal world where n fails. -/
theorem IO3_ought_fragile (n : Nat) : Fragile Extends (ought n) := by
  intro M _
  let M' : DModel :=
    { World := Option M.World
      actual := some M.actual
      holds := fun k o => match o with
        | some w => M.holds k w
        | none => False
      ideal := fun o => match o with
        | some w => M.ideal w
        | none => True
      serial := Exists.intro none trivial }
  refine Exists.intro M' (And.intro (Exists.intro some ?_) ?_)
  . exact And.intro (fun v w h => Option.some.inj h)
      (And.intro rfl (And.intro (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)))
  . intro h
    exact h none trivial

-- IO3_facts_never_give_ought (VALID). One line per hypothesis, what it means:
--   satisfiable [definition]: the premises X can be true together
--   factual [definition]: every premise in X is a fact sentence
/-- A0151 (VALID) No set of fact sentences that can be true together entails an ought sentence. -/
theorem IO3_facts_never_give_ought (X : (DModel -> Prop) -> Prop) (n : Nat)
    (satisfiable : exists M, forall B, X B -> B M)
    (factual : forall B, X B -> FactOnly B) :
    Not (forall M, (forall B, X B -> B M) -> ought n M) := by
  have factual : forall B, X B -> FactOnly B := by assumption
  exact IO3_barrier Extends X (ought n) satisfiable
    (fun B hB M M' h hM => (factual B hB M M' (IO3_facts_kept M M' h)).mp hM) (IO3_ought_fragile n)

/-- [definition] One world, actual and ideal, where exactly the atoms chosen by `v` hold. -/
def oneWorld (v : Nat -> Prop) : DModel :=
  { World := Unit
    actual := ()
    holds := fun n _ => v n
    ideal := fun _ => True
    serial := Exists.intro () trivial }

/-- A0151 (CONSISTENT) Witness: with X the single fact sentence `fact 0` and A the sentence `ought 0`,
    every premise of IO3_barrier (R := Extends) and of IO3_facts_never_give_ought holds. -/
theorem IO3_fact_ought_model :
    exists (X : (DModel -> Prop) -> Prop), X (fact 0) /\
      (exists M, forall B, X B -> B M) /\ (forall B, X B -> FactOnly B) /\
      (forall B, X B -> Preserved Extends B) /\ Fragile Extends (ought 0) := by
  refine Exists.intro (fun B => B = fact 0) (And.intro rfl (And.intro ?_ (And.intro ?_
    (And.intro ?_ (IO3_ought_fragile 0)))))
  . refine Exists.intro (oneWorld (fun _ => True)) (fun B h => ?_)
    rw [h]
    exact trivial
  . intro B h M M' k
    rw [h]
    exact k 0
  . intro B h M M' e
    rw [h]
    exact (IO3_facts_kept M M' e 0).mp

/-- A0151 (VALID, no premise) A mixed sentence, "fact 0, or it ought to be that 1", is neither
    preserved by extension nor fragile: the barrier does not speak of it. -/
theorem IO3_mixed_outside_barrier :
    Not (Preserved Extends (fun M => fact 0 M \/ ought 1 M)) /\
    Not (Fragile Extends (fun M => fact 0 M \/ ought 1 M)) := by
  refine And.intro ?_ ?_
  . intro h
    have start : ought 1 (oneWorld (fun n => n = 1)) := fun _ _ => rfl
    cases IO3_ought_fragile 1 (oneWorld (fun n => n = 1)) start with
    | intro M' hM =>
      cases h _ M' hM.1 (Or.inr start) with
      | inl a =>
        have z : (0 : Nat) = 1 := (IO3_facts_kept _ M' hM.1 0).mpr a
        exact absurd z (by decide)
      | inr b => exact hM.2 b
  . intro h
    have start : fact 0 (oneWorld (fun _ => True)) := trivial
    cases h (oneWorld (fun _ => True)) (Or.inl start) with
    | intro M' hM => exact hM.2 (Or.inl ((IO3_facts_kept _ M' hM.1 0).mp start))

/-- A0151 (VALID, no premise) A bridge sentence, "if fact 0, it ought to be that 1", is not preserved
    by extension, so it is not a fact sentence. -/
theorem IO3_bridge_not_factual :
    Not (Preserved Extends (fun M => fact 0 M -> ought 1 M)) /\
    Not (FactOnly (fun M => fact 0 M -> ought 1 M)) := by
  have key : Not (Preserved Extends (fun M => fact 0 M -> ought 1 M)) := by
    intro h
    have start : ought 1 (oneWorld (fun _ => True)) := fun _ _ => trivial
    cases IO3_ought_fragile 1 (oneWorld (fun _ => True)) start with
    | intro M' hM =>
      exact hM.2 (h _ M' hM.1 (fun _ => start) ((IO3_facts_kept _ M' hM.1 0).mp trivial))
  exact And.intro key
    (fun h => key (fun M M' e => (h M M' (IO3_facts_kept M M' e)).mp))

theorem IO3_barrier_twin (R : DModel -> DModel -> Prop) (X : (DModel -> Prop) -> Prop) (A : DModel -> Prop)
    (satisfiable : exists M, forall B, X B -> B M)
    (preserved : forall B, X B -> Preserved R B)
    (fragile : Fragile R A) :
    Not (forall M, (forall B, X B -> B M) -> A M) := by
  have satisfiable : exists M, forall B, X B -> B M := by assumption
  intro entails
  cases satisfiable with
  | intro M hM =>
    cases fragile M (entails M hM) with
    | intro M' h => exact h.2 (entails M' (fun B hB => preserved B hB M M' h.1 (hM B hB)))

theorem IO3_facts_never_give_ought_twin (X : (DModel -> Prop) -> Prop) (n : Nat)
    (satisfiable : exists M, forall B, X B -> B M)
    (factual : forall B, X B -> FactOnly B) :
    Not (forall M, (forall B, X B -> B M) -> ought n M) := by
  have factual : forall B, X B -> FactOnly B := by assumption
  exact IO3_barrier Extends X (ought n) satisfiable
    (fun B hB M M' h hM => (factual B hB M M' (IO3_facts_kept M M' h)).mp hM) (IO3_ought_fragile n)

-- CONTROL A0151.1 IO3_barrier: the condition that the premises can be true together removed
theorem IO3_barrier_control (R : DModel -> DModel -> Prop) (X : (DModel -> Prop) -> Prop) (A : DModel -> Prop)
    (preserved : forall B, X B -> Preserved R B)
    (fragile : Fragile R A) :
    Not (forall M, (forall B, X B -> B M) -> A M) := by
  have satisfiable : exists M, forall B, X B -> B M := by assumption
  intro entails
  cases satisfiable with
  | intro M hM =>
    cases fragile M (entails M hM) with
    | intro M' h => exact h.2 (entails M' (fun B hB => preserved B hB M M' h.1 (hM B hB)))

-- CONTROL A0151.2 IO3_facts_never_give_ought: the condition that every premise is a fact sentence removed
theorem IO3_facts_never_give_ought_control (X : (DModel -> Prop) -> Prop) (n : Nat)
    (satisfiable : exists M, forall B, X B -> B M) :
    Not (forall M, (forall B, X B -> B M) -> ought n M) := by
  have factual : forall B, X B -> FactOnly B := by assumption
  exact IO3_barrier Extends X (ought n) satisfiable
    (fun B hB M M' h hM => (factual B hB M M' (IO3_facts_kept M M' h)).mp hM) (IO3_ought_fragile n)

end IsOught.Hume
