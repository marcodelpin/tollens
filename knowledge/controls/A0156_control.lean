/-
  NEGATIVE CONTROL for A0156 - Hume: from the observed cases to an unobserved one

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with a premise removed or replaced.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Knowledge.Classics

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

theorem KN1_with_uniformity_twin {Thing : Type} (Observed Like Nourishes : Thing -> Prop) (new : Thing)
    (experience : forall x, Observed x -> Like x -> Nourishes x)
    (uniformity : (forall x, Observed x -> Like x -> Nourishes x) ->
      forall x, Not (Observed x) -> Like x -> Nourishes x)
    (alike : Like new)
    (untried : Not (Observed new)) :
    Nourishes new := by
  have uniformity : (forall x, Observed x -> Like x -> Nourishes x) ->
      forall x, Not (Observed x) -> Like x -> Nourishes x := by assumption
  exact uniformity experience new untried alike

theorem KN1_uniformity_for_every_feature_twin {Thing : Type} (Observed : Thing -> Prop) (a b : Thing)
    (everyFeature : forall Q P : Thing -> Prop, (exists x, Observed x /\ Q x) ->
      (forall x, Observed x -> Q x -> P x) -> forall x, Not (Observed x) -> Q x -> P x)
    (seen : Observed a)
    (unseen : Not (Observed b)) :
    False := by
  have everyFeature : forall Q P : Thing -> Prop, (exists x, Observed x /\ Q x) ->
      (forall x, Observed x -> Q x -> P x) -> forall x, Not (Observed x) -> Q x -> P x := by assumption
  exact unseen (everyFeature (fun _ => True) Observed (Exists.intro a (And.intro seen trivial))
    (fun _ h _ => h) b unseen trivial)

-- CONTROL A0156.1 KN1_with_uniformity: the uniformity premise removed; KN1_observed_countermodel satisfies every other premise
theorem KN1_with_uniformity_control {Thing : Type} (Observed Like Nourishes : Thing -> Prop) (new : Thing)
    (experience : forall x, Observed x -> Like x -> Nourishes x)
    (alike : Like new)
    (untried : Not (Observed new)) :
    Nourishes new := by
  have uniformity : (forall x, Observed x -> Like x -> Nourishes x) ->
      forall x, Not (Observed x) -> Like x -> Nourishes x := by assumption
  exact uniformity experience new untried alike

-- CONTROL A0156.2 KN1_uniformity_for_every_feature: uniformity of every feature removed; KN1_two_of_three_models satisfies the other two premises
theorem KN1_uniformity_for_every_feature_control {Thing : Type} (Observed : Thing -> Prop) (a b : Thing)
    (seen : Observed a)
    (unseen : Not (Observed b)) :
    False := by
  have everyFeature : forall Q P : Thing -> Prop, (exists x, Observed x /\ Q x) ->
      (forall x, Observed x -> Q x -> P x) -> forall x, Not (Observed x) -> Q x -> P x := by assumption
  exact unseen (everyFeature (fun _ => True) Observed (Exists.intro a (And.intro seen trivial))
    (fun _ h _ => h) b unseen trivial)

end Knowledge.Classics
