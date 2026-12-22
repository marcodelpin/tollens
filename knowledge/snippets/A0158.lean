/-
  A0158 - the Cartesian circle: Arnauld's objection
  Verdict: VALID (nobody is ever sure that God exists, nor of the rule); INCONSISTENT (the same premises and someone who is sure that God exists); CONSISTENT (with any one premise left out)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Knowledge/Classics.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean knowledge/snippets/A0158.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Knowledge.Classics

/-- Three claims: that God exists and is no deceiver; the rule that whatever is clearly and distinctly
    perceived is true; and a third one, a theorem of geometry. -/
inductive Truth where
  | god
  | rule
  | triangle

-- KN3_no_certainty (VALID). One line per hypothesis, what it means:
--   ruleThroughGod [Descartes's premise]: whoever is sure of the rule at a stage has been sure at an earlier stage that God exists (as Arnauld reports it, F0193: "the only secure reason we have for believing that what we clearly and distinctly perceive is true, is the fact that God exists"; the word "earlier" is RECONSTRUCTED)
--   godByPerception [Descartes's premise]: whoever is sure that God exists is so by clear perception (as Arnauld reports it, F0193: "only because we clearly and evidently perceive that")
--   perceptionThroughRule [Arnauld's premise]: whatever one is sure of by clear perception, one has been sure of the rule at an earlier stage; Arnauld draws it for God only, with a "therefore" (F0193: "prior to being certain that God exists"), the general law is RECONSTRUCTED
/-- A0158 (VALID) Arnauld's objection: on the three premises nobody is ever sure that God exists, nor of
    the rule. The stages of the inquiry are numbered from a first one. -/
theorem KN3_no_certainty (Sure ByPerception : Nat -> Truth -> Prop)
    (ruleThroughGod : forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god)
    (godByPerception : forall t, Sure t Truth.god -> ByPerception t Truth.god)
    (perceptionThroughRule : forall t c, ByPerception t c -> exists s, s < t /\ Sure s Truth.rule) :
    forall t, Not (Sure t Truth.god) /\ Not (Sure t Truth.rule) := by
  have perceptionThroughRule :
    forall t c, ByPerception t c -> exists s, s < t /\ Sure s Truth.rule := by assumption
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    exact And.intro
      (fun g => (perceptionThroughRule t Truth.god (godByPerception t g)).elim
        (fun s h => (ih s h.1).2 h.2))
      (fun r => (ruleThroughGod t r).elim (fun s h => (ih s h.1).1 h.2))

-- KN3_circle (INCONSISTENT). One line per hypothesis, what it means:
--   ruleThroughGod [Descartes's premise]: as in KN3_no_certainty (F0193); the word "earlier" is RECONSTRUCTED
--   godByPerception [Descartes's premise]: as in KN3_no_certainty (F0193)
--   perceptionThroughRule [Arnauld's premise]: as in KN3_no_certainty (F0193); the general law is RECONSTRUCTED
--   reached [Descartes's premise]: at some stage the meditator is sure that God exists (Meditation V, F0192: "after I have recognised that there is a God")
/-- A0158 (INCONSISTENT) The circle: Arnauld's three premises, and that someone is at some stage sure that
    God exists. -/
theorem KN3_circle (Sure ByPerception : Nat -> Truth -> Prop) (n : Nat)
    (ruleThroughGod : forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god)
    (godByPerception : forall t, Sure t Truth.god -> ByPerception t Truth.god)
    (perceptionThroughRule : forall t c, ByPerception t c -> exists s, s < t /\ Sure s Truth.rule)
    (reached : Sure n Truth.god) :
    False := by
  have reached : Sure n Truth.god := by assumption
  exact (KN3_no_certainty Sure ByPerception ruleThroughGod godByPerception perceptionThroughRule n).1
    reached

/-- A0158 (CONSISTENT) Witness: the three premises of KN3_no_certainty, with someone who is sure of a
    theorem, though not by clear perception as the premises understand it. -/
theorem KN3_sure_of_theorem_model :
    exists (Sure ByPerception : Nat -> Truth -> Prop),
      (forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god) /\
      (forall t, Sure t Truth.god -> ByPerception t Truth.god) /\
      (forall t c, ByPerception t c -> exists s, s < t /\ Sure s Truth.rule) /\
      Sure 0 Truth.triangle :=
  Exists.intro (fun _ c => c = Truth.triangle) (Exists.intro (fun _ _ => False)
    (And.intro (fun _ h => nomatch h) (And.intro (fun _ h => nomatch h)
      (And.intro (fun _ _ h => h.elim) rfl))))

/-- A0158 (CONSISTENT) Someone is sure that God exists, with any two of the three premises: without
    `ruleThroughGod` (the rule first, then God by perception); without `godByPerception` (God first, by
    another way, then the rule); without `perceptionThroughRule` (God first, by perception, then the rule). -/
theorem KN3_one_left_out_models :
    (exists (Sure ByPerception : Nat -> Truth -> Prop),
      (forall t, Sure t Truth.god -> ByPerception t Truth.god) /\
      (forall t c, ByPerception t c -> exists s, s < t /\ Sure s Truth.rule) /\
      Sure 1 Truth.god) /\
    (exists (Sure ByPerception : Nat -> Truth -> Prop),
      (forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god) /\
      (forall t c, ByPerception t c -> exists s, s < t /\ Sure s Truth.rule) /\
      Sure 0 Truth.god /\ Sure 1 Truth.rule) /\
    (exists (Sure ByPerception : Nat -> Truth -> Prop),
      (forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god) /\
      (forall t, Sure t Truth.god -> ByPerception t Truth.god) /\
      Sure 0 Truth.god /\ Sure 1 Truth.rule) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . exact Exists.intro (fun t c => c = Truth.rule \/ 0 < t) (Exists.intro (fun t _ => 0 < t)
      (And.intro (fun _ h => h.elim (fun e => nomatch e) id)
        (And.intro (fun _ _ h => Exists.intro 0 (And.intro h (Or.inl rfl)))
          (Or.inr Nat.zero_lt_one))))
  . exact Exists.intro (fun t c => c = Truth.god \/ 0 < t) (Exists.intro (fun _ _ => False)
      (And.intro (fun _ h => h.elim (fun e => nomatch e)
          (fun p => Exists.intro 0 (And.intro p (Or.inl rfl))))
        (And.intro (fun _ _ h => h.elim)
          (And.intro (Or.inl rfl) (Or.inr Nat.zero_lt_one)))))
  . exact Exists.intro (fun t c => c = Truth.god \/ 0 < t) (Exists.intro (fun _ _ => True)
      (And.intro (fun _ h => h.elim (fun e => nomatch e)
          (fun p => Exists.intro 0 (And.intro p (Or.inl rfl))))
        (And.intro (fun _ _ => trivial)
          (And.intro (Or.inl rfl) (Or.inr Nat.zero_lt_one)))))

end Knowledge.Classics

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Knowledge.Classics.KN3_no_certainty
#print axioms Knowledge.Classics.KN3_circle
#print axioms Knowledge.Classics.KN3_sure_of_theorem_model
#print axioms Knowledge.Classics.KN3_one_left_out_models
