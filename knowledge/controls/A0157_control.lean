/-
  NEGATIVE CONTROL for A0157 - Hume: no argument for uniformity; Reichenbach's reply

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with a premise removed or replaced.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Knowledge.Classics

-- KN2_no_argument_for_uniformity (VALID). One line per hypothesis, what it means:
--   twoKinds [Hume's premise]: every argument is demonstrative or from experience (Enquiry 4.18, F0190: "All reasonings may be divided into two kinds"; 4.19 on the second kind)
--   conceivable [Hume's premise]: a change in the course of nature can be conceived (Treatise 1.3.6.5, F0189; Enquiry 4.18, F0190)
--   noRefutation [Hume's premise]: no demonstrative argument proves a claim whose contrary can be conceived (Enquiry 4.18, F0190; Treatise 1.3.6.5, F0189)
--   experienceSupposes [Hume's premise]: every argument from experience supposes uniformity (Enquiry 4.19 and 4.21, F0190: "all these arguments are founded on the supposition of that resemblance")
--   noCircle [Hume's premise]: an argument that supposes uniformity does not prove it (Enquiry 4.19, F0190: "going in a circle, and taking that for granted, which is the very point in question"; 4.21: "It is impossible, therefore, that any arguments from experience can prove this resemblance")
/-- A0157 (VALID) Hume's fork closed on both sides: no argument proves that the unobserved cases resemble
    the observed ones. -/
theorem KN2_no_argument_for_uniformity {Arg Claim : Type}
    (Demonstrative FromExperience : Arg -> Prop) (Proves Supposes : Arg -> Claim -> Prop)
    (ContraryConceivable : Claim -> Prop) (uniformity : Claim)
    (twoKinds : forall a, Demonstrative a \/ FromExperience a)
    (conceivable : ContraryConceivable uniformity)
    (noRefutation : forall a c, Demonstrative a -> ContraryConceivable c -> Not (Proves a c))
    (experienceSupposes : forall a, FromExperience a -> Supposes a uniformity)
    (noCircle : forall a, Supposes a uniformity -> Not (Proves a uniformity)) :
    forall a, Not (Proves a uniformity) := by
  have noCircle : forall a, Supposes a uniformity -> Not (Proves a uniformity) := by assumption
  exact fun a => (twoKinds a).elim (fun d => noRefutation a uniformity d conceivable)
    (fun e => noCircle a (experienceSupposes a e))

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
      (forall a, Supposes a Thesis.uniformity -> Not (Proves a Thesis.uniformity)) /\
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
  . intro a _ p
    cases p with
    | inl h => exact nomatch h.2
    | inr h => exact nomatch h.2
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
--   someMethod [Reichenbach's premise]: the frequency has a limit, and some method of positing values leads to it (Reichenbach 1938, section 39, F0191: "if there is any method which leads to the limit of the frequency"; "if there is a limit of the frequency"); limits that are fractions only
/-- A0157 (VALID) Reichenbach's reply to Hume: if any method leads to the limit of the frequency, the
    rule of induction does. That there is a limit is part of the hypothesis: `someMethod` contains it, as in
    his "if there is a limit of the frequency". The posits settle because the frequencies do; the other
    method does no work in the proof. -/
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

theorem KN2_no_argument_for_uniformity_twin {Arg Claim : Type}
    (Demonstrative FromExperience : Arg -> Prop) (Proves Supposes : Arg -> Claim -> Prop)
    (ContraryConceivable : Claim -> Prop) (uniformity : Claim)
    (twoKinds : forall a, Demonstrative a \/ FromExperience a)
    (conceivable : ContraryConceivable uniformity)
    (noRefutation : forall a c, Demonstrative a -> ContraryConceivable c -> Not (Proves a c))
    (experienceSupposes : forall a, FromExperience a -> Supposes a uniformity)
    (noCircle : forall a, Supposes a uniformity -> Not (Proves a uniformity)) :
    forall a, Not (Proves a uniformity) := by
  have noCircle : forall a, Supposes a uniformity -> Not (Proves a uniformity) := by assumption
  exact fun a => (twoKinds a).elim (fun d => noRefutation a uniformity d conceivable)
    (fun e => noCircle a (experienceSupposes a e))

theorem KN2_rule_finds_limit_twin (frequency posit : Nat -> Ratio)
    (rule : forall n, posit n = frequency n)
    (someMethod : exists (other : Nat -> Ratio) (p : Ratio), Settles frequency p /\ Settles other p) :
    exists p, Settles frequency p /\ Settles posit p := by
  have rule : forall n, posit n = frequency n := by assumption
  exact someMethod.elim (fun _ h => h.elim (fun p both => Exists.intro p (And.intro both.1
    (fun d pos => (both.1 d pos).elim (fun n near => Exists.intro n
      (fun m le => by rw [rule m]; exact near m le))))))

-- CONTROL A0157.1 KN2_no_argument_for_uniformity: the premise against circles removed; KN2_circle_allowed_model satisfies every other premise
theorem KN2_no_argument_for_uniformity_control {Arg Claim : Type}
    (Demonstrative FromExperience : Arg -> Prop) (Proves Supposes : Arg -> Claim -> Prop)
    (ContraryConceivable : Claim -> Prop) (uniformity : Claim)
    (twoKinds : forall a, Demonstrative a \/ FromExperience a)
    (conceivable : ContraryConceivable uniformity)
    (noRefutation : forall a c, Demonstrative a -> ContraryConceivable c -> Not (Proves a c))
    (experienceSupposes : forall a, FromExperience a -> Supposes a uniformity) :
    forall a, Not (Proves a uniformity) := by
  have noCircle : forall a, Supposes a uniformity -> Not (Proves a uniformity) := by assumption
  exact fun a => (twoKinds a).elim (fun d => noRefutation a uniformity d conceivable)
    (fun e => noCircle a (experienceSupposes a e))

-- CONTROL A0157.2 KN2_rule_finds_limit: the rule of induction removed: any values may be posited
theorem KN2_rule_finds_limit_control (frequency posit : Nat -> Ratio)
    (someMethod : exists (other : Nat -> Ratio) (p : Ratio), Settles frequency p /\ Settles other p) :
    exists p, Settles frequency p /\ Settles posit p := by
  have rule : forall n, posit n = frequency n := by assumption
  exact someMethod.elim (fun _ h => h.elim (fun p both => Exists.intro p (And.intro both.1
    (fun d pos => (both.1 d pos).elim (fun n near => Exists.intro n
      (fun m le => by rw [rule m]; exact near m le))))))

end Knowledge.Classics
