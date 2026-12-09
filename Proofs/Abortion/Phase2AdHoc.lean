/-
  PHASE 2 - is "has HAD consciousness" an escamotage?
  Lean 4, core only.

  Claim examined: saying "the fetus has never been conscious, an adult
  has" is an escamotage: who decides that this criterion is valid? It rests on
  consensus, not on an objective fact or a coherent logical process. And the
  occurrent version would make it acceptable to eliminate every non-conscious subject.
-/

namespace Phase2AdHoc

variable {Being : Type}

/-- F1 (VALID) Any set of desired verdicts is matched exactly by SOME criterion: take
    the verdicts themselves as the criterion. So "this criterion gives the verdicts we
    want" is no evidence for it. A criterion needs an INDEPENDENT reason - and this
    cuts against EVERY criterion, the root-capacity one included. -/
theorem F1_a_criterion_can_always_be_fitted
    (WantedVerdict : Being -> Prop) :
    Exists (fun (Criterion : Being -> Prop) => forall x, Criterion x <-> WantedVerdict x) :=
  Exists.intro WantedVerdict (fun _ => Iff.rfl)

/-- F2 (VALID) The reach of the "dangerous" worry. The OCCURRENT
    criterion (lacks consciousness now) denies the right to every unconscious person
    (Phase2Criteria M1). The premise here is one direction of the HAS-HAD criterion:
    a right to life requires having been conscious. From it, every human being who
    was NEVER conscious lacks the right: the early fetus, and any born human never
    conscious. It does not say that everyone who has been conscious has the right
    (the converse direction, assumed in L2 and M2). A smaller class, but not empty
    in principle: that consequence is its price. -/
theorem F2_has_had_criterion_reaches_the_never_conscious
    (HasBeenConscious RightToLife : Being -> Prop) (x : Being)
    (criterion : forall y, RightToLife y -> HasBeenConscious y)
    (neverConscious : Not (HasBeenConscious x)) :
    Not (RightToLife x) :=
  fun h => neverConscious (criterion x h)

/-- F3 (INVALID) "Its boundary is not fixed by an objective fact, so the criterion is
    false." What an arbitrary boundary shows is that the criterion is UNSUPPORTED near
    the line (Phase2Arbitrariness Q1-Q3), not that it is false. -/
theorem F3_not_fact_fixed_is_not_false :
    Not (forall (CriterionTrue BoundaryFixedByFact : Prop),
      Not BoundaryFixedByFact -> Not CriterionTrue) := by
  intro h
  exact h True False (fun x => x) trivial

/- F4 (NOTE, not a theorem: stating it as one would only restate its premises)
   The asymmetry that does hold is about the BOUNDARY: the root-capacity criterion has a
   boundary fixed by an event (Definitions.C3: fertilization), the has-had criterion one
   fixed by a chosen threshold (Phase2Criteria.M4). Whether either criterion is MORALLY
   RELEVANT is a separate question that neither biology nor logic settles, for either
   side (Definitions.C5; F1 above). -/

/- ============ properties discovered missing years after birth ============ -/

/-- L1 (INCONSISTENT) The argument against criteria based on a
    property ACQUIRED LATER (rationality, self-awareness, language: Warren, Tooley).
    A child whose severe condition is found at three years will never acquire it;
    the criterion then denies it the right to life at three, against "a three-year-old
    has the right to life". The same contradiction arises for every such criterion. -/
theorem L1_acquired_property_and_the_child_diagnosed_late
    (WillAcquireP RightToLife : Being -> Prop) (childAtThree : Being)
    (criterion : forall y, RightToLife y -> WillAcquireP y)
    (neverWill : Not (WillAcquireP childAtThree))
    (hasRight : RightToLife childAtThree) :
    False :=
  neverWill (criterion childAtThree hasRight)

/-- L2 (VALID) Its limit: it does NOT reach the has-had-CONSCIOUSNESS criterion (M2):
    that child has been conscious, so that criterion protects it. The results that
    bear on that criterion are F2 (the never-conscious) and M4 (its boundary). -/
theorem L2_has_had_consciousness_protects_that_child
    (HasBeenConscious RightToLife : Being -> Prop) (childAtThree : Being)
    (criterion : forall y, RightToLife y <-> HasBeenConscious y)
    (wasConscious : HasBeenConscious childAtThree) :
    RightToLife childAtThree :=
  (criterion childAtThree).mpr wasConscious

/-- L3 (VALID) The epistemic side: under an acquired-property criterion the newborn's
    status is UNKNOWN for years. With the precaution principle (Abortion.A5: no killing
    unless it is established that the being has no right to life), a being whose status
    is not established may not be killed - at birth, and by the same words before it. -/
theorem L3_unknown_status_and_precaution
    (EstablishedNoRight : Being -> Prop) (MayBeKilled : Being -> Prop) (newborn : Being)
    (precaution : forall y, MayBeKilled y -> EstablishedNoRight y)
    (notEstablished : Not (EstablishedNoRight newborn)) :
    Not (MayBeKilled newborn) :=
  fun h => notEstablished (precaution newborn h)

end Phase2AdHoc
