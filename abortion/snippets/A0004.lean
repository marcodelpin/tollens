/-
  A0004 (was L4) - Root capacity plus IVF that discards embryos
  Verdict: INCONSISTENT with three premises: a categorical prohibition on killing innocents,
  permission for discarding spare embryos, and the premise that discarding spare embryos kills
  an innocent (IVF1)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0004.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Remaining

variable {Act : Type}

-- IVF1_ivf_with_discarding (INCONSISTENT). One line per hypothesis, what it means:
--   noKillingInnocents [moral premise]: killing an innocent is never permissible
--   kills [fact]: discarding spare embryos kills an innocent
--   accepted [moral premise]: discarding spare embryos is accepted (permissible)
/-- IVF1 (INCONSISTENT) A categorical prohibition on killing innocents
    (`noKillingInnocents`) + permission for the particular discard (`accepted`) + the
    premise that discarding spare embryos kills an innocent (`kills`, where equal status
    or root capacity enters). Root capacity is not itself a premise. Consistent
    positions: reject discarding (the Catholic position rejects IVF), or drop equal
    status. -/
theorem IVF1_ivf_with_discarding
    (KillsAnInnocent Permissible : Act -> Prop) (discardSpareEmbryos : Act)
    (noKillingInnocents : forall b, KillsAnInnocent b -> Not (Permissible b))
    (kills : KillsAnInnocent discardSpareEmbryos)
    (accepted : Permissible discardSpareEmbryos) :
    False :=
  noKillingInnocents discardSpareEmbryos kills accepted

end Phase2Remaining

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Remaining.IVF1_ivf_with_discarding
