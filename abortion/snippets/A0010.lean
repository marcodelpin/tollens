/-
  A0010 (was C5) - Birth as the line
  Verdict: INCONSISTENT with intrinsic or "inherent" status

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0010.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Gradualism

-- G2_birth_cutoff_vs_intrinsic_status (INCONSISTENT). One line per hypothesis, what it means:
--   moreDevelopedNotLess [moral premise]: a being at least as developed has at least as much status (status depends on development only)
--   pretermBornIsFull [moral premise]: a baby born at day 210 has full status
--   fetusIsBelowFull [moral premise]: a fetus still in the womb at day 224 has less than full status
/-- G2 (INCONSISTENT) The usual escape: growth stops at birth, from where status is
    full. Birth is a sharp event, so this is not arbitrary in the sense of M4. But
    if status depends only on development (an intrinsic property, where more
    developed means at least as much status), a preterm baby born at day 210 and a
    fetus still in the womb at day 224 contradict it: the more developed one would
    have less status. Same structure as Abortion.C3 (viability): birth is a change
    of PLACE, not of the being. -/
theorem G2_birth_cutoff_vs_intrinsic_status
    (status : Nat -> Bool -> Nat) (full : Nat)
    (moreDevelopedNotLess : forall d1 d2 b1 b2, d1 <= d2 -> status d1 b1 <= status d2 b2)
    (pretermBornIsFull : full <= status 210 true)
    (fetusIsBelowFull : status 224 false < full) :
    False := by
  have h := moreDevelopedNotLess 210 224 true false (by omega)
  omega

end Phase2Gradualism

namespace Phase2UniversalRights

variable {Being : Type}

-- U4_inherent_vs_born_reading (INCONSISTENT). One line per hypothesis, what it means:
--   inherent [moral premise]: a being at least as developed as one that has the right has it too (the right is inherent)
--   bornReading [moral premise]: the right to life holds exactly for the born
--   pretermBorn [fact]: the 30-week preterm baby is born
--   fetusUnborn [fact]: the 32-week fetus is not born
--   moreDeveloped [fact]: the 32-week fetus is at least as developed as the 30-week baby
/-- U4 (INCONSISTENT) But the same texts call the right and the dignity INHERENT: they
    belong to the being by what it is, not by where it is. With "a being at least as
    developed as one that has the right has it too", a preterm baby born at 30 weeks
    (has the right) and a fetus of 32 weeks still in the womb contradict the born
    reading. With that added premise, the documents' own word contradicts the escape
    of U3 (same structure as Phase2Gradualism.G2). -/
theorem U4_inherent_vs_born_reading
    (RightToLife Born : Being -> Prop) (AtLeastAsDeveloped : Being -> Being -> Prop)
    (preterm30w fetus32w : Being)
    (inherent : forall x y, AtLeastAsDeveloped y x -> RightToLife x -> RightToLife y)
    (bornReading : forall x, RightToLife x <-> Born x)
    (pretermBorn : Born preterm30w) (fetusUnborn : Not (Born fetus32w))
    (moreDeveloped : AtLeastAsDeveloped fetus32w preterm30w) :
    False :=
  fetusUnborn ((bornReading fetus32w).mp
    (inherent preterm30w fetus32w moreDeveloped ((bornReading preterm30w).mpr pretermBorn)))

end Phase2UniversalRights

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Gradualism.G2_birth_cutoff_vs_intrinsic_status
#print axioms Phase2UniversalRights.U4_inherent_vs_born_reading
