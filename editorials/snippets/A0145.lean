/-
  A0145 - renewables with storage are enough (against)
  Verdict: VALID only with the added premise `volume`; INVALID from availability alone (countermodel `N3_availability_alone_countermodel`)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Editorials/Nuclear.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean editorials/snippets/A0145.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Editorials.Sufficiency

/-- A0145 (VALID only with the added premise) Ambrosi: renewables "possono tranquillamente essere
    disponibili grazie ai sistemi di accumulo" (availability, explicit). The conclusion that a
    supply meeting demand exists with no nuclear power needs the RECONSTRUCTED premise that the
    non-nuclear low-carbon sources with storage deliver at least the demand (`volume`): demand
    `D` and non-nuclear supply `N` in TWh per year, for one year. F0176 names no year and no
    figure, so `volume` is a reconstruction as a comparison of annual totals. The proof uses
    `volume`, not `available`. -/
theorem N3_no_nuclear_needed (Available : Prop) (D N : Nat)
    -- [fact] renewables are available when needed thanks to storage and smart grids (F0176, 2026; no source given)
    (available : Available)
    -- [Ambrosi's premise] RECONSTRUCTED (implicit): non-nuclear low-carbon supply with storage covers demand
    (volume : D <= N) :
    Exists fun nuc : Nat => nuc = 0 /\ D <= N + nuc :=
  Exists.intro 0 (And.intro rfl (by omega))

/-- A0145 (countermodel) What `volume` does for `N3_no_nuclear_needed`: availability holds, demand
    is 391 TWh (the Terna figure cited by F0177) and the non-nuclear supply is 300: no supply with
    no nuclear power meets demand. Availability alone does not give the conclusion. -/
theorem N3_availability_alone_countermodel :
    True /\ Not (Exists fun nuc : Nat => nuc = 0 /\ 391 <= 300 + nuc) :=
  And.intro trivial (fun h => match h with
    | Exists.intro nuc hn => by have := hn.1; have := hn.2; omega)

end Editorials.Sufficiency

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Editorials.Sufficiency.N3_no_nuclear_needed
#print axioms Editorials.Sufficiency.N3_availability_alone_countermodel
