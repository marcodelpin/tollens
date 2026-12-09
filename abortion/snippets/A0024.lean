/-
  A0024 (was C15) - Contractarianism (rights only for parties to agreement)
  Verdict: INCONSISTENT with protecting infants

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0024.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Additional

variable {Act Being : Type}

-- CT1_contractarianism_proves_too_much (INCONSISTENT). One line per hypothesis, what it means:
--   rule [moral premise]: rights exist only for those who can be party to an agreement
--   cannot [fact]: an infant cannot be party to an agreement
--   infantHasRight [moral premise]: an infant has the right to life
/-- CT1 (INCONSISTENT) Contractarianism (Gauthier, per IEP): rights exist only for those
    who can be party to an agreement; a fetus cannot. It proves too much: an infant
    cannot be party to an agreement either. -/
theorem CT1_contractarianism_proves_too_much
    (RightToLife CanBePartyToAgreement : Being -> Prop) (infant : Being)
    (rule : forall x, RightToLife x -> CanBePartyToAgreement x)
    (cannot : Not (CanBePartyToAgreement infant))
    (infantHasRight : RightToLife infant) :
    False :=
  cannot (rule infant infantHasRight)

end Phase2Additional

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Additional.CT1_contractarianism_proves_too_much
