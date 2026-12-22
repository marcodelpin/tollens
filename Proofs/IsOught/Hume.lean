/-
  Is and ought: Hume, Treatise 3.1.1.27 (F0178), Reid's reply (F0179), and the barrier theorem of
  Restall and Russell (F0180). One block per row (A0149-A0151) of is-ought/README.md.

  Lean checks what follows from which premises; it does not say which premises are true.
-/

namespace IsOught.Hume

/-! ## A0149 - Hume's step from facts to an ought, without and with the bridge premise -/

/-- An act is given to be judged; one act is enough for the countermodel. -/
inductive OneAct where
  | act

/-- A0149 (INVALID) The step Hume describes, from facts alone: God exists and the act has the observed
    feature, in both cases; in the first case the act ought to be done, in the second it is not the
    case that it ought to be done. The same facts go with either answer. -/
theorem IO1_facts_alone_countermodel :
    exists (God : Prop) (Observed Ought OtherOught : OneAct -> Prop),
      (God /\ Observed OneAct.act /\ Ought OneAct.act) /\
      (God /\ Observed OneAct.act /\ Not (OtherOught OneAct.act)) :=
  Exists.intro True (Exists.intro (fun _ => True) (Exists.intro (fun _ => True)
    (Exists.intro (fun _ => False)
      (And.intro (And.intro trivial (And.intro trivial trivial))
        (And.intro trivial (And.intro trivial (fun h => h)))))))

-- IO1_with_bridge (VALID). One line per hypothesis, what it means:
--   being [fact, stipulated]: a God exists (a premise of the systems Hume describes, T 3.1.1.27, F0178; not asserted here)
--   observation [fact, stipulated]: the act has the observed feature (one of the "observations concerning human affairs", T 3.1.1.27, F0178)
--   bridge [moral premise]: RECONSTRUCTED: if a God exists, every act with that feature ought to be done
/-- A0149 (VALID) The same step with the bridge premise named. -/
theorem IO1_with_bridge {Act : Type} (God : Prop) (Observed Ought : Act -> Prop) (a : Act)
    (being : God)
    (observation : Observed a)
    (bridge : God -> forall x, Observed x -> Ought x) :
    Ought a := by
  have bridge : God -> forall x, Observed x -> Ought x := by assumption
  exact bridge being a observation

/-- A0149 (CONSISTENT) Witness: the three premises of IO1_with_bridge hold together. -/
theorem IO1_bridge_model :
    exists (God : Prop) (Observed Ought : OneAct -> Prop),
      God /\ Observed OneAct.act /\ (God -> forall x, Observed x -> Ought x) :=
  Exists.intro True (Exists.intro (fun _ => True) (Exists.intro (fun _ => True)
    (And.intro trivial (And.intro trivial (fun _ _ _ => trivial)))))

/-! ## A0150 - Reid's reply: first principles of morals are not deductions -/

/-- Three claims: a fact, a first principle of morals, a moral truth deduced from the principle. -/
inductive Claim where
  | fact
  | principle
  | derived

-- IO2_hume_not_by_reason (VALID). One line per hypothesis, what it means:
--   twoKinds [Hume's premise]: what reason perceives is a relation or a matter of fact discoverable by the understanding (NonMoral), two operations and no third (T 3.1.1.18, F0178); the clause "or is deduced from one" is RECONSTRUCTED and makes the premise weaker
--   newRelation [Hume's premise]: a moral claim is not itself such a relation or matter of fact (T 3.1.1.26-27, F0178, where vice is a matter of fact only as "the object of feeling, not of reason")
--   noDeduction [Hume's premise]: no moral claim is deduced from such relations or matters of fact (T 3.1.1.27, F0178, where it "seems altogether inconceivable")
/-- A0150 (VALID) Hume: the distinction of vice and virtue is not perceived by reason. -/
theorem IO2_hume_not_by_reason {C : Type} (Reason NonMoral Moral : C -> Prop)
    (DeducedFrom : C -> C -> Prop)
    (twoKinds : forall c, Reason c -> NonMoral c \/ exists p, NonMoral p /\ DeducedFrom p c)
    (newRelation : forall c, Moral c -> Not (NonMoral c))
    (noDeduction : forall c, Moral c -> Not (exists p, NonMoral p /\ DeducedFrom p c)) :
    forall c, Moral c -> Not (Reason c) := by
  have twoKinds : forall c, Reason c -> NonMoral c \/ exists p, NonMoral p /\ DeducedFrom p c := by
    assumption
  intro c moral reason
  cases twoKinds c reason with
  | inl h => exact newRelation c moral h
  | inr h => exact noDeduction c moral h

/-- A0150 (CONSISTENT) Witness: Hume's three premises hold together, with moral claims present
    (`principle` and `derived`); reason perceives only the fact. -/
theorem IO2_hume_model :
    exists (Reason NonMoral Moral : Claim -> Prop) (DeducedFrom : Claim -> Claim -> Prop),
      (forall c, Reason c -> NonMoral c \/ exists p, NonMoral p /\ DeducedFrom p c) /\
      (forall c, Moral c -> Not (NonMoral c)) /\
      (forall c, Moral c -> Not (exists p, NonMoral p /\ DeducedFrom p c)) /\
      Moral Claim.principle /\ Moral Claim.derived := by
  refine Exists.intro (fun c => c = Claim.fact) (Exists.intro (fun c => c = Claim.fact)
    (Exists.intro (fun c => Not (c = Claim.fact))
      (Exists.intro (fun p c => p = Claim.principle /\ c = Claim.derived) ?_)))
  refine And.intro (fun c h => Or.inl h) (And.intro (fun c h => h) (And.intro ?_ (And.intro ?_ ?_)))
  . intro c _ h
    cases h with
    | intro p hp => exact Claim.noConfusion (hp.1.symm.trans hp.2.1)
  . intro h; exact Claim.noConfusion h
  . intro h; exact Claim.noConfusion h

-- IO2_reid_by_reason (VALID). One line per hypothesis, what it means:
--   selfEvident [Reid's premise]: the first principles of morals are self-evident, perceived without deduction, and it is by reason that we judge of what we ought to do (essay V, ch. VII, F0179)
--   deduced [Reid's premise]: a moral claim that is not a first principle is deduced from one (essay V, ch. VII, F0179)
--   carries [inference rule]: RECONSTRUCTED: what is deduced from a claim perceived by reason is perceived by reason
/-- A0150 (VALID) Reid's reply: moral truths are perceived by reason, the first principles directly
    and the others by deduction from them. -/
theorem IO2_reid_by_reason {C : Type} (Reason Moral First : C -> Prop)
    (DeducedFrom : C -> C -> Prop)
    (selfEvident : forall c, First c -> Reason c)
    (deduced : forall c, Moral c -> First c \/ exists p, First p /\ DeducedFrom p c)
    (carries : forall p c, Reason p -> DeducedFrom p c -> Reason c) :
    forall c, Moral c -> Reason c := by
  have selfEvident : forall c, First c -> Reason c := by assumption
  intro c moral
  cases deduced c moral with
  | inl h => exact selfEvident c h
  | inr h =>
    cases h with
    | intro p hp => exact carries p c (selfEvident p hp.1) hp.2

/-- A0150 (INVALID) Hume's conclusion without the premise on what reason discovers. The model grants
    Hume that no moral claim is a fact or is deduced from one, and satisfies Reid's three
    premises; the moral claims are perceived by reason, and Hume's premise `twoKinds` fails. -/
theorem IO2_first_principles_countermodel :
    exists (Reason NonMoral Moral First : Claim -> Prop) (DeducedFrom : Claim -> Claim -> Prop),
      (forall c, Moral c -> Not (NonMoral c)) /\
      (forall c, Moral c -> Not (exists p, NonMoral p /\ DeducedFrom p c)) /\
      (forall c, First c -> Reason c) /\
      (forall c, Moral c -> First c \/ exists p, First p /\ DeducedFrom p c) /\
      (forall p c, Reason p -> DeducedFrom p c -> Reason c) /\
      (First Claim.principle /\ Moral Claim.principle /\ Reason Claim.principle) /\
      (Moral Claim.derived /\ Reason Claim.derived) /\
      Not (forall c, Reason c -> NonMoral c \/ exists p, NonMoral p /\ DeducedFrom p c) := by
  have isPrinciple : forall c : Claim, Not (c = Claim.fact) ->
      c = Claim.principle \/ c = Claim.derived := by
    intro c h
    cases c with
    | fact => exact absurd rfl h
    | principle => exact Or.inl rfl
    | derived => exact Or.inr rfl
  have noStep : forall c : Claim, Not (exists p, p = Claim.fact /\
      (p = Claim.principle /\ c = Claim.derived)) := by
    intro c h
    cases h with
    | intro p hp => exact Claim.noConfusion (hp.1.symm.trans hp.2.1)
  refine Exists.intro (fun _ => True) (Exists.intro (fun c => c = Claim.fact)
    (Exists.intro (fun c => Not (c = Claim.fact)) (Exists.intro (fun c => c = Claim.principle)
      (Exists.intro (fun p c => p = Claim.principle /\ c = Claim.derived) ?_))))
  refine And.intro (fun c h => h) (And.intro (fun c _ => noStep c) (And.intro (fun _ _ => trivial)
    (And.intro ?_ (And.intro (fun _ _ _ _ => trivial) (And.intro ?_ (And.intro ?_ ?_))))))
  . intro c h
    cases isPrinciple c h with
    | inl e => exact Or.inl e
    | inr e => exact Or.inr (Exists.intro Claim.principle (And.intro rfl (And.intro rfl e)))
  . exact And.intro rfl (And.intro (fun h => Claim.noConfusion h) trivial)
  . exact And.intro (fun h => Claim.noConfusion h) trivial
  . intro h
    cases h Claim.principle trivial with
    | inl e => exact Claim.noConfusion e
    | inr e => exact noStep Claim.principle e

-- IO2_where_they_part (INCONSISTENT). One line per hypothesis, what it means:
--   twoKinds [Hume's premise]: as in IO2_hume_not_by_reason (T 3.1.1.18, F0178)
--   newRelation [Hume's premise]: as in IO2_hume_not_by_reason (T 3.1.1.26-27, F0178)
--   noDeduction [Hume's premise]: as in IO2_hume_not_by_reason (T 3.1.1.27, F0178); Reid grants it for first principles
--   selfEvident [Reid's premise]: as in IO2_reid_by_reason (essay V, ch. VII, F0179)
--   first [Reid's premise]: this claim is a first principle of morals (essay V, ch. VII, F0179)
--   moral [definition]: a first principle of morals is a moral claim
/-- A0150 (INCONSISTENT) Hume's premises and one self-evident first principle of morals. -/
theorem IO2_where_they_part {C : Type} (Reason NonMoral Moral First : C -> Prop)
    (DeducedFrom : C -> C -> Prop) (c : C)
    (twoKinds : forall c, Reason c -> NonMoral c \/ exists p, NonMoral p /\ DeducedFrom p c)
    (newRelation : forall c, Moral c -> Not (NonMoral c))
    (noDeduction : forall c, Moral c -> Not (exists p, NonMoral p /\ DeducedFrom p c))
    (selfEvident : forall c, First c -> Reason c)
    (first : First c)
    (moral : Moral c) :
    False := by
  have twoKinds : forall c, Reason c -> NonMoral c \/ exists p, NonMoral p /\ DeducedFrom p c := by
    assumption
  cases twoKinds c (selfEvident c first) with
  | inl h => exact newRelation c moral h
  | inr h => exact noDeduction c moral h

/-! ## A0151 - the logical reading: a barrier between fact sentences and ought sentences -/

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

end IsOught.Hume
