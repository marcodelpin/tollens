/-
  What we can know, two classics. Hume on induction (Treatise 1.3.6, F0189; Enquiry 4, F0190) with
  Reichenbach's reply (F0191); the Cartesian circle: Arnauld's objection (F0193) and Descartes's
  replies (F0194), on Meditations III and V (F0192). One block per row (A0156-A0159) of
  knowledge/README.md.

  Lean checks what follows from which premises; it does not say which premises are true.
-/

namespace Knowledge.Classics

/-! ## A0156 - Hume: from the observed cases to an unobserved one -/

/-- Two loaves alike in their sensible qualities: one eaten in the past, one not yet. -/
inductive Loaf where
  | eaten
  | fresh

/-- A0156 (INVALID) The step from past experience alone: a loaf was eaten and nourished, every loaf eaten so far
    nourished, the new loaf has the same sensible qualities and has not been tried; it does not nourish. -/
theorem KN1_observed_countermodel :
    exists (Observed Like Nourishes : Loaf -> Prop),
      (Observed Loaf.eaten /\ Like Loaf.eaten) /\
      (forall x, Observed x -> Like x -> Nourishes x) /\
      (Like Loaf.fresh /\ Not (Observed Loaf.fresh)) /\
      Not (Nourishes Loaf.fresh) :=
  Exists.intro (fun x => x = Loaf.eaten) (Exists.intro (fun _ => True)
    (Exists.intro (fun x => x = Loaf.eaten)
      (And.intro (And.intro rfl trivial) (And.intro (fun _ h _ => h)
        (And.intro (And.intro trivial (fun h => nomatch h)) (fun h => nomatch h))))))

-- KN1_with_uniformity (VALID). One line per hypothesis, what it means:
--   experience [fact, stipulated]: every loaf observed so far, with these sensible qualities, nourished (Enquiry 4.16, F0190: "The bread, which I formerly eat, nourished me")
--   uniformity [Hume's premise]: if the observed cases with these qualities had this effect, the unobserved ones have it too; the principle Hume says reason "wou'd proceed upon" (Treatise 1.3.6.4, F0189), applied to one pair of features; he does not assert it as proved
--   alike [fact, stipulated]: the new loaf has the same sensible qualities (Enquiry 4.16, F0190)
--   untried [fact, stipulated]: the new loaf has not been observed (Enquiry 4.16, F0190)
/-- A0156 (VALID) The same step with the premise that the unobserved cases resemble the observed ones. -/
theorem KN1_with_uniformity {Thing : Type} (Observed Like Nourishes : Thing -> Prop) (new : Thing)
    (experience : forall x, Observed x -> Like x -> Nourishes x)
    (uniformity : (forall x, Observed x -> Like x -> Nourishes x) ->
      forall x, Not (Observed x) -> Like x -> Nourishes x)
    (alike : Like new)
    (untried : Not (Observed new)) :
    Nourishes new := by
  have uniformity : (forall x, Observed x -> Like x -> Nourishes x) ->
      forall x, Not (Observed x) -> Like x -> Nourishes x := by assumption
  exact uniformity experience new untried alike

/-- A0156 (CONSISTENT) Witness: the four premises of KN1_with_uniformity, with one loaf already eaten. -/
theorem KN1_uniform_model :
    exists (Observed Like Nourishes : Loaf -> Prop),
      (Observed Loaf.eaten /\ Like Loaf.eaten) /\
      (forall x, Observed x -> Like x -> Nourishes x) /\
      ((forall x, Observed x -> Like x -> Nourishes x) ->
        forall x, Not (Observed x) -> Like x -> Nourishes x) /\
      (Like Loaf.fresh /\ Not (Observed Loaf.fresh)) :=
  Exists.intro (fun x => x = Loaf.eaten) (Exists.intro (fun _ => True) (Exists.intro (fun _ => True)
    (And.intro (And.intro rfl trivial) (And.intro (fun _ _ _ => trivial)
      (And.intro (fun _ _ _ _ => trivial) (And.intro trivial (fun h => nomatch h)))))))

-- KN1_uniformity_for_every_feature (INCONSISTENT). One line per hypothesis, what it means:
--   everyFeature [definition]: RECONSTRUCTED: the widest reading of uniformity, for every pair of features whatever: if some Q has been observed, and every observed Q was P, then every unobserved Q is P (no author read here states it)
--   seen [fact, stipulated]: something has been observed (the case of Enquiry 4.16, F0190)
--   unseen [fact, stipulated]: something has not been observed (the case of Enquiry 4.16, F0190)
/-- A0156 (INCONSISTENT) Uniformity read of every feature whatever, with one observed thing and one unobserved:
    "has been observed" is itself a feature that all the observed cases share. -/
theorem KN1_uniformity_for_every_feature {Thing : Type} (Observed : Thing -> Prop) (a b : Thing)
    (everyFeature : forall Q P : Thing -> Prop, (exists x, Observed x /\ Q x) ->
      (forall x, Observed x -> Q x -> P x) -> forall x, Not (Observed x) -> Q x -> P x)
    (seen : Observed a)
    (unseen : Not (Observed b)) :
    False := by
  have everyFeature : forall Q P : Thing -> Prop, (exists x, Observed x /\ Q x) ->
      (forall x, Observed x -> Q x -> P x) -> forall x, Not (Observed x) -> Q x -> P x := by assumption
  exact unseen (everyFeature (fun _ => True) Observed (Exists.intro a (And.intro seen trivial))
    (fun _ h _ => h) b unseen trivial)

/-- A0156 (CONSISTENT) Any two of the three premises of KN1_uniformity_for_every_feature hold together:
    one thing seen and one unseen; nothing unseen; nothing seen. -/
theorem KN1_two_of_three_models :
    (exists Observed : Loaf -> Prop, Observed Loaf.eaten /\ Not (Observed Loaf.fresh)) /\
    (exists Observed : Loaf -> Prop, (forall Q P : Loaf -> Prop, (exists x, Observed x /\ Q x) ->
      (forall x, Observed x -> Q x -> P x) -> forall x, Not (Observed x) -> Q x -> P x) /\
      Observed Loaf.eaten) /\
    (exists Observed : Loaf -> Prop, (forall Q P : Loaf -> Prop, (exists x, Observed x /\ Q x) ->
      (forall x, Observed x -> Q x -> P x) -> forall x, Not (Observed x) -> Q x -> P x) /\
      Not (Observed Loaf.fresh)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . exact Exists.intro (fun x => x = Loaf.eaten) (And.intro rfl (fun h => nomatch h))
  . exact Exists.intro (fun _ => True)
      (And.intro (fun _ _ _ _ _ unseen _ => absurd trivial unseen) trivial)
  . exact Exists.intro (fun _ => False)
      (And.intro (fun _ _ some _ _ _ _ => some.elim (fun _ h => h.1.elim)) (fun h => h))

/-! ## A0157 - Hume: no argument for uniformity; Reichenbach's reply -/

-- KN2_no_argument_for_uniformity (VALID). One line per hypothesis, what it means:
--   twoKinds [Hume's premise]: every argument is demonstrative or from experience (Enquiry 4.18, F0190: "All reasonings may be divided into two kinds"; 4.19 on the second kind)
--   conceivable [Hume's premise]: a change in the course of nature can be conceived (Treatise 1.3.6.5, F0189; Enquiry 4.18, F0190)
--   noRefutation [Hume's premise]: no demonstrative argument proves a claim whose contrary can be conceived (Enquiry 4.18, F0190; Treatise 1.3.6.5, F0189)
--   experienceSupposes [Hume's premise]: every argument from experience supposes uniformity (Enquiry 4.19 and 4.21, F0190: "all these arguments are founded on the supposition of that resemblance")
--   noCircle [Hume's premise]: an argument that supposes a claim does not prove that claim; Enquiry 4.19 (F0190) says it of uniformity ("taking that for granted, which is the very point in question"), the general law is RECONSTRUCTED
/-- A0157 (VALID) Hume's fork closed on both sides: no argument proves that the unobserved cases resemble
    the observed ones. -/
theorem KN2_no_argument_for_uniformity {Arg Claim : Type}
    (Demonstrative FromExperience : Arg -> Prop) (Proves Supposes : Arg -> Claim -> Prop)
    (ContraryConceivable : Claim -> Prop) (uniformity : Claim)
    (twoKinds : forall a, Demonstrative a \/ FromExperience a)
    (conceivable : ContraryConceivable uniformity)
    (noRefutation : forall a c, Demonstrative a -> ContraryConceivable c -> Not (Proves a c))
    (experienceSupposes : forall a, FromExperience a -> Supposes a uniformity)
    (noCircle : forall a c, Supposes a c -> Not (Proves a c)) :
    forall a, Not (Proves a uniformity) := by
  have noCircle : forall a c, Supposes a c -> Not (Proves a c) := by assumption
  exact fun a => (twoKinds a).elim (fun d => noRefutation a uniformity d conceivable)
    (fun e => noCircle a uniformity (experienceSupposes a e))

/-- Two arguments: a demonstration in geometry, and one from past meals to the next. -/
inductive Reasoning where
  | geometry
  | meals

/-- Three claims: a theorem, "this bread will nourish", and that the unobserved resembles the observed. -/
inductive Thesis where
  | theorem_
  | bread
  | uniformity

/-- A0157 (CONSISTENT) Witness: Hume's five premises hold together while a demonstration proves a theorem and
    an argument from experience proves that the bread will nourish, on the supposition of uniformity. -/
theorem KN2_hume_model :
    exists (Demonstrative FromExperience : Reasoning -> Prop)
      (Proves Supposes : Reasoning -> Thesis -> Prop) (ContraryConceivable : Thesis -> Prop),
      (forall a, Demonstrative a \/ FromExperience a) /\
      ContraryConceivable Thesis.uniformity /\
      (forall a c, Demonstrative a -> ContraryConceivable c -> Not (Proves a c)) /\
      (forall a, FromExperience a -> Supposes a Thesis.uniformity) /\
      (forall a c, Supposes a c -> Not (Proves a c)) /\
      (Proves Reasoning.geometry Thesis.theorem_ /\ Proves Reasoning.meals Thesis.bread) := by
  refine Exists.intro (fun a => a = Reasoning.geometry) (Exists.intro (fun a => a = Reasoning.meals)
    (Exists.intro (fun a c => (a = Reasoning.geometry /\ c = Thesis.theorem_) \/
        (a = Reasoning.meals /\ c = Thesis.bread))
      (Exists.intro (fun a c => a = Reasoning.meals /\ c = Thesis.uniformity)
        (Exists.intro (fun c => Not (c = Thesis.theorem_)) ?_))))
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  . intro a; cases a
    . exact Or.inl rfl
    . exact Or.inr rfl
  . exact fun h => nomatch h
  . intro a c d k p
    cases p with
    | inl h => exact k h.2
    | inr h => exact nomatch d.symm.trans h.1
  . exact fun _ h => And.intro h rfl
  . intro a c s p
    cases p with
    | inl h => exact nomatch s.2.symm.trans h.2
    | inr h => exact nomatch s.2.symm.trans h.2
  . exact And.intro (Or.inl (And.intro rfl rfl)) (Or.inr (And.intro rfl rfl))

/-- A0157 (CONSISTENT) Without `noCircle` the other four premises of Hume allow an argument from experience
    that proves uniformity while supposing it. -/
theorem KN2_circle_allowed_model :
    exists (Demonstrative FromExperience : Reasoning -> Prop)
      (Proves Supposes : Reasoning -> Thesis -> Prop) (ContraryConceivable : Thesis -> Prop),
      (forall a, Demonstrative a \/ FromExperience a) /\
      ContraryConceivable Thesis.uniformity /\
      (forall a c, Demonstrative a -> ContraryConceivable c -> Not (Proves a c)) /\
      (forall a, FromExperience a -> Supposes a Thesis.uniformity) /\
      (Supposes Reasoning.meals Thesis.uniformity /\ Proves Reasoning.meals Thesis.uniformity) := by
  refine Exists.intro (fun a => a = Reasoning.geometry) (Exists.intro (fun a => a = Reasoning.meals)
    (Exists.intro (fun a _ => a = Reasoning.meals) (Exists.intro (fun a _ => a = Reasoning.meals)
      (Exists.intro (fun _ => True) ?_))))
  refine And.intro ?_ (And.intro trivial (And.intro ?_ (And.intro (fun _ h => h) (And.intro rfl rfl))))
  . intro a; cases a
    . exact Or.inl rfl
    . exact Or.inr rfl
  . exact fun _ _ d _ p => nomatch d.symm.trans p

/-- A frequency or a posited value, as a fraction: `num` cases out of `den`. -/
structure Ratio where
  num : Int
  den : Int

/-- The two fractions differ by less than 1/d (cross-multiplied, for positive denominators). -/
def Near (d : Int) (x y : Ratio) : Prop :=
  (x.num * y.den - y.num * x.den) * d < x.den * y.den /\
  (y.num * x.den - x.num * y.den) * d < x.den * y.den

/-- The values settle on p: for every d, from some place on they all differ from p by less than 1/d. -/
def Settles (value : Nat -> Ratio) (p : Ratio) : Prop :=
  forall d : Int, 0 < d -> exists n, forall m, n <= m -> Near d (value m) p

-- KN2_rule_finds_limit (VALID). One line per hypothesis, what it means:
--   rule [definition]: the rule of induction: at every place the value posited for the limit is the frequency observed up to there (Reichenbach 1938, section 39, F0191: "consider the last h^n obtained as our best value")
--   someMethod [Reichenbach's premise]: the frequency has a limit, and some method of positing values leads to it (Reichenbach 1938, section 39, F0191: "if there is any method which leads to the limit of the frequency")
/-- A0157 (VALID) Reichenbach's reply to Hume: if any method leads to the limit of the frequency, the
    rule of induction does. No premise says that there is a limit. -/
theorem KN2_rule_finds_limit (frequency posit : Nat -> Ratio)
    (rule : forall n, posit n = frequency n)
    (someMethod : exists (other : Nat -> Ratio) (p : Ratio), Settles frequency p /\ Settles other p) :
    exists p, Settles frequency p /\ Settles posit p := by
  have rule : forall n, posit n = frequency n := by assumption
  exact someMethod.elim (fun _ h => h.elim (fun p both => Exists.intro p (And.intro both.1
    (fun d pos => (both.1 d pos).elim (fun n near => Exists.intro n
      (fun m le => by rw [rule m]; exact near m le))))))

/-- One success at the first trial and none after: the frequency after n + 1 trials is 1/(n + 1). -/
def oneSuccess (n : Nat) : Ratio := Ratio.mk 1 (Int.ofNat n + 1)

/-- The frequency of `oneSuccess` settles on 0. -/
theorem KN2_oneSuccess_settles : Settles oneSuccess (Ratio.mk 0 1) := by
  intro d pos
  refine Exists.intro d.toNat (fun m le => ?_)
  have h : d <= Int.ofNat m := by
    have := Int.self_le_toNat d
    simp only [Int.ofNat_eq_natCast]
    omega
  simp only [Near, oneSuccess, Int.ofNat_eq_natCast] at *
  omega

/-- A0157 (INVALID) What the reply does not give: the rule is followed and the limit exists, and yet the value
    posited now is not near the limit. After one trial, a success, the rule posits 1; the limit is 0. The
    same model satisfies the premises of KN2_rule_finds_limit. -/
theorem KN2_present_value_countermodel :
    exists (frequency posit : Nat -> Ratio) (p : Ratio),
      (forall n, posit n = frequency n) /\ Settles frequency p /\ Settles posit p /\
      Not (Near 1 (posit 0) p) := by
  refine Exists.intro oneSuccess (Exists.intro oneSuccess (Exists.intro (Ratio.mk 0 1)
    (And.intro (fun _ => rfl) (And.intro KN2_oneSuccess_settles
      (And.intro KN2_oneSuccess_settles ?_)))))
  intro h
  have := h.1
  simp [oneSuccess] at this

/-! ## A0158 - the Cartesian circle: Arnauld's objection -/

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

/-! ## A0159 - Descartes's reply: what is perceived now and what is remembered -/

-- KN4_present_without_rule (VALID). One line per hypothesis, what it means:
--   presentSure [Descartes's premise]: whoever clearly perceives something, while attending to it, is sure of it (Second Replies, F0194: "we cannot then be in doubt about them"; Fourth Replies, F0194)
--   attended [fact, stipulated]: at stage s the meditator attends to the proofs that God exists (Fourth Replies, F0194: "we have attended to the proofs that established this fact")
--   ruleNotYet [fact, stipulated]: before stage s the meditator is not sure of the rule (the situation Arnauld describes, F0193)
/-- A0159 (VALID) Descartes's reply to Arnauld, first half: the meditator is sure that God exists while
    attending to the proofs, and Arnauld's step, that certainty by clear perception needs the rule
    first, fails for what is perceived now. -/
theorem KN4_present_without_rule (Sure Attends : Nat -> Truth -> Prop) (s : Nat)
    (presentSure : forall t c, Attends t c -> Sure t c)
    (attended : Attends s Truth.god)
    (ruleNotYet : forall r, r < s -> Not (Sure r Truth.rule)) :
    Sure s Truth.god /\
      Not (forall t c, Attends t c -> Sure t c -> exists r, r < t /\ Sure r Truth.rule) := by
  have presentSure : forall t c, Attends t c -> Sure t c := by assumption
  have sure : Sure s Truth.god := presentSure s Truth.god attended
  exact And.intro sure (fun step => (step s Truth.god attended sure).elim
    (fun r h => ruleNotYet r h.1 h.2))

-- KN4_remembered_after_god (VALID). One line per hypothesis, what it means:
--   presentSure [Descartes's premise]: as in KN4_present_without_rule (Second and Fourth Replies, F0194)
--   rememberedSure [Descartes's premise]: whoever remembers having clearly perceived something, and has at an earlier stage been sure that God exists, is sure of it (Fourth Replies, F0194: "it is enough for us to remember that we have perceived something clearly"; that being sure of God once, earlier, suffices is RECONSTRUCTED from "after I have recognised that there is a God", Meditation V, F0192)
--   attended [fact, stipulated]: at stage s the meditator attends to the proofs that God exists (Fourth Replies, F0194)
--   later [fact, stipulated]: stage t comes after stage s ("afterwards", Fourth Replies, F0194)
--   recalled [fact, stipulated]: at t the meditator remembers having clearly perceived c (Fourth Replies, F0194)
/-- A0159 (VALID) Descartes's reply to Arnauld, second half: after the proof of God, what is remembered as
    clearly perceived is certain, without attending to its proof again. -/
theorem KN4_remembered_after_god (Sure Attends Recalls : Nat -> Truth -> Prop) (s t : Nat) (c : Truth)
    (presentSure : forall t c, Attends t c -> Sure t c)
    (rememberedSure : forall t c, Recalls t c -> (exists r, r < t /\ Sure r Truth.god) -> Sure t c)
    (attended : Attends s Truth.god)
    (later : s < t)
    (recalled : Recalls t c) :
    Sure t c := by
  have rememberedSure : forall t c, Recalls t c -> (exists r, r < t /\ Sure r Truth.god) -> Sure t c := by
    assumption
  exact rememberedSure t c recalled
    (Exists.intro s (And.intro later (presentSure s Truth.god attended)))

/-- A0159 (INVALID) The same conclusion when memory needs a certainty of God that holds at that very
    moment. Stage 0: God and the theorem are both perceived. Stage 1: both are only remembered, and the
    meditator is sure of neither. -/
theorem KN4_remembered_now_countermodel :
    exists (Sure Attends Recalls : Nat -> Truth -> Prop),
      (forall t c, Attends t c -> Sure t c) /\
      (forall t c, Recalls t c -> Sure t Truth.god -> Sure t c) /\
      (Attends 0 Truth.god /\ Attends 0 Truth.triangle) /\
      (Recalls 1 Truth.god /\ Recalls 1 Truth.triangle) /\
      Not (Sure 1 Truth.triangle) :=
  Exists.intro (fun t _ => t = 0) (Exists.intro (fun t _ => t = 0) (Exists.intro (fun t _ => t = 1)
    (And.intro (fun _ _ h => h) (And.intro (fun _ _ _ h => h)
      (And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl) (fun h => nomatch h)))))))

/-- A0159 (INVALID) From being sure to being true: present perception makes sure, memory after God makes sure, God (if
    he exists) makes every clear perception true, the proofs are attended to; and God does not exist. -/
theorem KN4_sure_not_true_countermodel :
    exists (Sure Attends Recalls : Nat -> Truth -> Prop) (Holds : Truth -> Prop),
      (forall t c, Attends t c -> Sure t c) /\
      (forall t c, Recalls t c -> (exists r, r < t /\ Sure r Truth.god) -> Sure t c) /\
      (Holds Truth.god -> forall t c, Attends t c -> Holds c) /\
      Attends 0 Truth.god /\
      Not (Holds Truth.god) :=
  Exists.intro (fun _ _ => True) (Exists.intro (fun _ _ => True) (Exists.intro (fun _ _ => True)
    (Exists.intro (fun _ => False)
      (And.intro (fun _ _ _ => trivial) (And.intro (fun _ _ _ _ => trivial)
        (And.intro (fun h => h.elim) (And.intro trivial (fun h => h))))))))

-- KN4_true_with_rule (VALID). One line per hypothesis, what it means:
--   clearTrue [Descartes's premise]: whatever is clearly and distinctly perceived is true (Meditation III, F0192: "all things which I perceive very clearly and very distinctly are true")
--   attended [fact, stipulated]: at stage s the meditator attends to the proofs that God exists (Fourth Replies, F0194)
/-- A0159 (VALID) With the rule itself as a premise, and not only the certainty of the one who perceives, it
    follows that God exists. -/
theorem KN4_true_with_rule (Attends : Nat -> Truth -> Prop) (Holds : Truth -> Prop) (s : Nat)
    (clearTrue : forall t c, Attends t c -> Holds c)
    (attended : Attends s Truth.god) :
    Holds Truth.god := by
  have clearTrue : forall t c, Attends t c -> Holds c := by assumption
  exact clearTrue s Truth.god attended

/-- The order of the reply: the theorem is perceived at stage 0, God at stage 1. -/
def Perceived : Nat -> Truth -> Prop
  | 0, Truth.triangle => True
  | 1, Truth.god => True
  | _, _ => False

/-- Remembered: the theorem after stage 0, God after stage 1. -/
def Remembered : Nat -> Truth -> Prop
  | 1, Truth.triangle => True
  | _ + 2, Truth.triangle => True
  | _ + 2, Truth.god => True
  | _, _ => False

/-- Certain: what is perceived now, and everything from stage 2 on. -/
def Certain : Nat -> Truth -> Prop
  | 0, Truth.triangle => True
  | 1, Truth.god => True
  | _ + 2, _ => True
  | _, _ => False

/-- A0159 (CONSISTENT) Witness: the premises of the three VALID theorems hold together (s = 1, t = 2). At
    stage 1, before God has been known, the theorem is only remembered and is not certain; at stage 2 it is, and
    so is the rule. -/
theorem KN4_reply_model :
    (forall t c, Perceived t c -> Certain t c) /\
    (forall t c, Remembered t c -> (exists r, r < t /\ Certain r Truth.god) -> Certain t c) /\
    (forall t c, Perceived t c -> (fun _ : Truth => True) c) /\
    Perceived 1 Truth.god /\
    (forall r, r < 1 -> Not (Certain r Truth.rule)) /\
    Remembered 2 Truth.triangle /\
    (Remembered 1 Truth.triangle /\ Not (Certain 1 Truth.triangle)) /\
    (Certain 2 Truth.triangle /\ Certain 2 Truth.rule) := by
  refine And.intro ?_ (And.intro ?_ (And.intro (fun _ _ _ => trivial) (And.intro trivial
    (And.intro ?_ (And.intro trivial (And.intro (And.intro trivial (fun h => h))
      (And.intro trivial trivial)))))))
  . intro t c h
    match t, c, h with
    | 0, Truth.triangle, _ => exact trivial
    | 1, Truth.god, _ => exact trivial
  . intro t c h k
    match t, c, h, k with
    | 1, Truth.triangle, _, Exists.intro 0 k => exact k.2.elim
    | 1, Truth.triangle, _, Exists.intro (r + 1) k => exact absurd k.1 (by omega)
    | _ + 2, _, _, _ => exact trivial
  . intro r h k
    match r, h, k with
    | 0, _, k => exact k

end Knowledge.Classics
