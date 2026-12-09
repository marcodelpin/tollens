/-
  A0016 (was C11) - Wrong, but should not be criminalised (harm reduction)
  Verdict: CONSISTENT

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0016.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Rights

variable {Act : Type}

/-- DR3 (CONSISTENT, model) "Wrong but not punished" is a coherent position: an act
    can be not permissible and not punishable at once (an excuse). -/
structure ExcusedButWrong (Act : Type) where
  act : Act
  Permissible : Act -> Prop
  Punishable : Act -> Prop
  wrong : Not (Permissible act)
  notPunished : Not (Punishable act)

-- DR3_excuse_model (MODEL). One line per field, what it means:
--   wrong [moral premise]: the act is not permissible
--   notPunished [moral premise]: the act is not punishable (an excuse)
def DR3_excuse_model : ExcusedButWrong Unit where
  act := ()
  Permissible := fun _ => False
  Punishable := fun _ => False
  wrong := fun h => h
  notPunished := fun h => h

end Phase2Rights

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

-- B5_harm_reduction (VALID). One line per hypothesis, what it means:
--   H1 [moral premise]: a ban that increases harm should not be enacted (the act should be legal)
--   H2 [fact]: a ban on abortion increases harm (EMPIRICAL premise, disputed in the literature)
/-- B5 Harm reduction (VALID). Its conclusion is about LEGALITY, not morality:
    a ban that increases harm (unsafe abortions) should not be enacted.
    H2 is an empirical premise. Using this conclusion as a MORAL one is B6. -/
theorem B5_harm_reduction
    (BanIncreasesHarm ShouldBeLegal : Act -> Prop)
    (H1 : forall a, BanIncreasesHarm a -> ShouldBeLegal a)
    (H2 : BanIncreasesHarm abortion) :
    ShouldBeLegal abortion :=
  H1 abortion H2

end Arguments

-- A10_immoral_hence_banned_invalid (INVALID): the theorem states that the inference does NOT hold for all
-- cases, by exhibiting a countermodel (premises true, conclusion false).
/-- A10 (against-side) "It is immoral, so it must be banned": INVALID. -/
theorem A10_immoral_hence_banned_invalid :
    Not (forall (Act : Type) (Permissible ShouldBeBanned : Act -> Prop) (a : Act),
      Not (Permissible a) -> ShouldBeBanned a) := by
  intro h
  exact h Unit (fun _ => False) (fun _ => False) () (fun hp => hp)

end Abortion

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Rights.DR3_excuse_model
#print axioms Abortion.B5_harm_reduction
#print axioms Abortion.A10_immoral_hence_banned_invalid
