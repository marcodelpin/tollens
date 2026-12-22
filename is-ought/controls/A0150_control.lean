/-
  NEGATIVE CONTROL for A0150 - Reid's reply: first principles of morals are not deductions

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with a premise removed or replaced.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace IsOught.Hume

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

theorem IO2_hume_not_by_reason_twin {C : Type} (Reason NonMoral Moral : C -> Prop)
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

theorem IO2_reid_by_reason_twin {C : Type} (Reason Moral First : C -> Prop)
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

theorem IO2_where_they_part_twin {C : Type} (Reason NonMoral Moral First : C -> Prop)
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

-- CONTROL A0150.1 IO2_hume_not_by_reason: the premise on what reason discovers removed; IO2_first_principles_countermodel satisfies every other premise and falsifies the conclusion
theorem IO2_hume_not_by_reason_control {C : Type} (Reason NonMoral Moral : C -> Prop)
    (DeducedFrom : C -> C -> Prop)
    (newRelation : forall c, Moral c -> Not (NonMoral c))
    (noDeduction : forall c, Moral c -> Not (exists p, NonMoral p /\ DeducedFrom p c)) :
    forall c, Moral c -> Not (Reason c) := by
  have twoKinds : forall c, Reason c -> NonMoral c \/ exists p, NonMoral p /\ DeducedFrom p c := by
    assumption
  intro c moral reason
  cases twoKinds c reason with
  | inl h => exact newRelation c moral h
  | inr h => exact noDeduction c moral h

-- CONTROL A0150.2 IO2_reid_by_reason: the premise that first principles are self-evident removed
theorem IO2_reid_by_reason_control {C : Type} (Reason Moral First : C -> Prop)
    (DeducedFrom : C -> C -> Prop)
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

-- CONTROL A0150.3 IO2_where_they_part: the premise on what reason discovers removed; IO2_first_principles_countermodel satisfies every other premise
theorem IO2_where_they_part_control {C : Type} (Reason NonMoral Moral First : C -> Prop)
    (DeducedFrom : C -> C -> Prop) (c : C)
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

end IsOught.Hume
