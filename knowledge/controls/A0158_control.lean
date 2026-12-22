/-
  NEGATIVE CONTROL for A0158 - the Cartesian circle: Arnauld's objection

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with a premise removed or replaced.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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
--   ruleBeforeGod [Arnauld's premise]: whoever is sure at a stage that God exists has been sure of the rule at an earlier stage (F0193: "prior to being certain that God exists, we should be certain that whatever we clearly and evidently perceive is true"); he draws it, with a "therefore", from the claim that we are sure of God only by clear perception
--   the stages (natural numbers) [definition]: RECONSTRUCTED: the inquiry has a first stage; no source read here says so, and without it the premises are consistent (KN3_endless_stages_model)
/-- A0158 (VALID) On the two premises of Arnauld's objection nobody is ever sure that God exists, nor of the
    rule, if the inquiry has a first stage. Arnauld asks how the circle is to be avoided; that nobody is ever
    sure is the consequence drawn here. -/
theorem KN3_no_certainty (Sure : Nat -> Truth -> Prop)
    (ruleThroughGod : forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god)
    (ruleBeforeGod : forall t, Sure t Truth.god -> exists s, s < t /\ Sure s Truth.rule) :
    forall t, Not (Sure t Truth.god) /\ Not (Sure t Truth.rule) := by
  have ruleBeforeGod : forall t, Sure t Truth.god -> exists s, s < t /\ Sure s Truth.rule := by assumption
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    exact And.intro
      (fun g => (ruleBeforeGod t g).elim
        (fun s h => (ih s h.1).2 h.2))
      (fun r => (ruleThroughGod t r).elim (fun s h => (ih s h.1).1 h.2))

-- KN3_circle (INCONSISTENT). One line per hypothesis, what it means:
--   ruleThroughGod [Descartes's premise]: as in KN3_no_certainty (F0193); the word "earlier" is RECONSTRUCTED
--   ruleBeforeGod [Arnauld's premise]: as in KN3_no_certainty (F0193)
--   reached [Descartes's premise]: at some stage the meditator is sure that God exists (Meditation V, F0192: "after I have recognised that there is a God")
--   the stages (natural numbers) [definition]: RECONSTRUCTED: as in KN3_no_certainty, there is a first one
/-- A0158 (INCONSISTENT) The circle: the same two premises, and that someone is at some stage sure that God
    exists. -/
theorem KN3_circle (Sure : Nat -> Truth -> Prop) (n : Nat)
    (ruleThroughGod : forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god)
    (ruleBeforeGod : forall t, Sure t Truth.god -> exists s, s < t /\ Sure s Truth.rule)
    (reached : Sure n Truth.god) :
    False := by
  have reached : Sure n Truth.god := by assumption
  exact (KN3_no_certainty Sure ruleThroughGod ruleBeforeGod n).1 reached

/-- A0158 (CONSISTENT) Witness: the two premises of KN3_no_certainty, with someone who is sure of a
    theorem. -/
theorem KN3_sure_of_theorem_model :
    exists Sure : Nat -> Truth -> Prop,
      (forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god) /\
      (forall t, Sure t Truth.god -> exists s, s < t /\ Sure s Truth.rule) /\
      Sure 0 Truth.triangle :=
  Exists.intro (fun _ c => c = Truth.triangle)
    (And.intro (fun _ h => nomatch h) (And.intro (fun _ h => nomatch h) rfl))

/-- A0158 (CONSISTENT) Someone is sure that God exists, with either of the two premises left out: without
    `ruleThroughGod` (the rule first, then God); without `ruleBeforeGod` (God first, then the rule). In the
    second model both claims of Descartes hold, also that one is sure of God only by clear perception. -/
theorem KN3_one_left_out_models :
    (exists Sure : Nat -> Truth -> Prop,
      (forall t, Sure t Truth.god -> exists s, s < t /\ Sure s Truth.rule) /\
      Sure 1 Truth.god) /\
    (exists (Sure ByPerception : Nat -> Truth -> Prop),
      (forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god) /\
      (forall t, Sure t Truth.god -> ByPerception t Truth.god) /\
      Sure 0 Truth.god /\ Sure 1 Truth.rule) := by
  refine And.intro ?_ ?_
  . exact Exists.intro (fun t c => c = Truth.rule \/ 0 < t)
      (And.intro (fun _ h => h.elim (fun e => nomatch e)
          (fun p => Exists.intro 0 (And.intro p (Or.inl rfl))))
        (Or.inr Nat.zero_lt_one))
  . exact Exists.intro (fun t c => c = Truth.god \/ 0 < t) (Exists.intro (fun _ _ => True)
      (And.intro (fun _ h => h.elim (fun e => nomatch e)
          (fun p => Exists.intro 0 (And.intro p (Or.inl rfl))))
        (And.intro (fun _ _ => trivial)
          (And.intro (Or.inl rfl) (Or.inr Nat.zero_lt_one)))))

/-- A0158 (CONSISTENT) Without a first stage there is no contradiction: when every stage has an earlier one
    (here the stages are the integers), the two premises hold together with someone who is sure that God
    exists. -/
theorem KN3_endless_stages_model :
    exists Sure : Int -> Truth -> Prop,
      (forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god) /\
      (forall t, Sure t Truth.god -> exists s, s < t /\ Sure s Truth.rule) /\
      Sure 0 Truth.god :=
  Exists.intro (fun _ _ => True)
    (And.intro (fun t _ => Exists.intro (t - 1) (And.intro (by omega) trivial))
      (And.intro (fun t _ => Exists.intro (t - 1) (And.intro (by omega) trivial)) trivial))

theorem KN3_no_certainty_twin (Sure : Nat -> Truth -> Prop)
    (ruleThroughGod : forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god)
    (ruleBeforeGod : forall t, Sure t Truth.god -> exists s, s < t /\ Sure s Truth.rule) :
    forall t, Not (Sure t Truth.god) /\ Not (Sure t Truth.rule) := by
  have ruleBeforeGod : forall t, Sure t Truth.god -> exists s, s < t /\ Sure s Truth.rule := by assumption
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    exact And.intro
      (fun g => (ruleBeforeGod t g).elim
        (fun s h => (ih s h.1).2 h.2))
      (fun r => (ruleThroughGod t r).elim (fun s h => (ih s h.1).1 h.2))

theorem KN3_circle_twin (Sure : Nat -> Truth -> Prop) (n : Nat)
    (ruleThroughGod : forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god)
    (ruleBeforeGod : forall t, Sure t Truth.god -> exists s, s < t /\ Sure s Truth.rule)
    (reached : Sure n Truth.god) :
    False := by
  have reached : Sure n Truth.god := by assumption
  exact (KN3_no_certainty Sure ruleThroughGod ruleBeforeGod n).1 reached

-- CONTROL A0158.1 KN3_no_certainty: Arnauld's step removed; the second model of KN3_one_left_out_models satisfies the other premise
theorem KN3_no_certainty_control (Sure : Nat -> Truth -> Prop)
    (ruleThroughGod : forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god) :
    forall t, Not (Sure t Truth.god) /\ Not (Sure t Truth.rule) := by
  have ruleBeforeGod : forall t, Sure t Truth.god -> exists s, s < t /\ Sure s Truth.rule := by assumption
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    exact And.intro
      (fun g => (ruleBeforeGod t g).elim
        (fun s h => (ih s h.1).2 h.2))
      (fun r => (ruleThroughGod t r).elim (fun s h => (ih s h.1).1 h.2))

-- CONTROL A0158.2 KN3_circle: the certainty of God removed; KN3_sure_of_theorem_model satisfies every other premise
theorem KN3_circle_control (Sure : Nat -> Truth -> Prop) (n : Nat)
    (ruleThroughGod : forall t, Sure t Truth.rule -> exists s, s < t /\ Sure s Truth.god)
    (ruleBeforeGod : forall t, Sure t Truth.god -> exists s, s < t /\ Sure s Truth.rule) :
    False := by
  have reached : Sure n Truth.god := by assumption
  exact (KN3_no_certainty Sure ruleThroughGod ruleBeforeGod n).1 reached

end Knowledge.Classics
