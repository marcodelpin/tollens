/-
  A0008 (was C3) - Developed rationality or self-awareness (Warren, Tooley)
  Verdict: INCONSISTENT with protecting newborns

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0008.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Criteria

variable {Being : Type}

-- M3_developed_capacity_and_the_newborn (INCONSISTENT). One line per hypothesis, what it means:
--   rule [moral premise]: the right to life holds exactly for those who have HAD P
--   neverHad [fact]: the newborn has never had P (P = rationality or self-awareness)
--   hasRight [moral premise]: the newborn has the right to life
/-- M3 (INCONSISTENT) The refined version still fails when P is a capacity that some
    born humans have NEVER had: with P = rationality or self-awareness, a newborn has
    never had it. (With P = consciousness the newborn passes: it has been conscious.) -/
theorem M3_developed_capacity_and_the_newborn
    (HasHadP RightToLife : Being -> Prop) (newborn : Being)
    (rule : forall x, RightToLife x <-> HasHadP x)
    (neverHad : Not (HasHadP newborn)) (hasRight : RightToLife newborn) :
    False :=
  neverHad ((rule newborn).mp hasRight)

end Phase2Criteria

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

-- B1b_newborn_inconsistent (INCONSISTENT). One line per hypothesis, what it means:
--   Q1 [moral premise]: a person must be capable of reasoning
--   lacks [fact]: the newborn cannot reason
--   newbornIsPerson [moral premise]: the newborn is a person
/-- B1b (for-side) Warren's criterion Q1 + "newborns cannot reason" + "a newborn is
    a person": INCONSISTENT. Q1 also denies personhood to newborns, a consequence
    some philosophers accept (Giubilini and Minerva 2012) and most people reject. -/
theorem B1b_newborn_inconsistent
    (Person Rational : Being -> Prop) (newborn : Being)
    (Q1 : forall x, Person x -> Rational x)
    (lacks : Not (Rational newborn))
    (newbornIsPerson : Person newborn) :
    False :=
  lacks (Q1 newborn newbornIsPerson)

end Arguments

end Abortion

namespace Phase2AdHoc

variable {Being : Type}

-- L1_acquired_property_and_the_child_diagnosed_late (INCONSISTENT). One line per hypothesis, what it means:
--   criterion [moral premise]: the right to life requires that the being will acquire P
--   neverWill [fact]: a three-year-old with a severe condition will never acquire P
--   hasRight [moral premise]: a three-year-old has the right to life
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

end Phase2AdHoc

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Criteria.M3_developed_capacity_and_the_newborn
#print axioms Abortion.B1b_newborn_inconsistent
#print axioms Phase2AdHoc.L1_acquired_property_and_the_child_diagnosed_late
