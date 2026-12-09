/-
  A0017 (was C12) - "Legal, so moral"; "it happens anyway, so moral"
  Verdict: INVALID inference

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0017.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Abortion

-- B6_legal_hence_moral_invalid (INVALID): the theorem states that the inference does NOT hold for all
-- cases, by exhibiting a countermodel (premises true, conclusion false).
/-- B6 (for-side) "It should be legal, so it is moral": INVALID (B5 reaches
    legality only). -/
theorem B6_legal_hence_moral_invalid :
    Not (forall (Act : Type) (ShouldBeLegal Permissible : Act -> Prop) (a : Act),
      ShouldBeLegal a -> Permissible a) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial

-- B7_happens_anyway_invalid (INVALID): the theorem states that the inference does NOT hold for all
-- cases, by exhibiting a countermodel (premises true, conclusion false).
/-- B7 (for-side) "Women abort anyway, bans do not stop it, so it is moral":
    INVALID. It can support legality (B5), not morality. -/
theorem B7_happens_anyway_invalid :
    Not (forall (Act : Type) (HappensEvenIfBanned Permissible : Act -> Prop) (a : Act),
      HappensEvenIfBanned a -> Permissible a) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial

end Abortion

namespace Phase2Arbitrariness

-- Q5_unpunished_is_not_permissible (INVALID): the theorem states that the inference does NOT hold for all
-- cases, by exhibiting a countermodel (premises true, conclusion false).
/-- Q5 (INVALID) "It goes unpunished, so it is morally permissible." -/
theorem Q5_unpunished_is_not_permissible :
    Not (forall (Act : Type) (Unpunished Permissible : Act -> Prop) (a : Act),
      Unpunished a -> Permissible a) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial

end Phase2Arbitrariness

namespace Phase2Rights

variable {Act : Type}

-- DR4_not_punishable_is_not_a_right (INVALID): the theorem states that the inference does NOT hold for all
-- cases, by exhibiting a countermodel (premises true, conclusion false).
/-- DR4 (INVALID) "Not punishable, so it is a right": countermodel = DR3. -/
theorem DR4_not_punishable_is_not_a_right :
    Not (forall (Act : Type) (Punishable MoralRight : Act -> Prop) (a : Act),
      Not (Punishable a) -> MoralRight a) := by
  intro h
  exact h Unit (fun _ => False) (fun _ => False) () (fun x => x)

end Phase2Rights

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Abortion.B6_legal_hence_moral_invalid
#print axioms Abortion.B7_happens_anyway_invalid
#print axioms Phase2Arbitrariness.Q5_unpunished_is_not_permissible
#print axioms Phase2Rights.DR4_not_punishable_is_not_a_right
