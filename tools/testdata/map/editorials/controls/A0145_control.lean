/-
  NEGATIVE CONTROL for A0145 - renewables with storage are enough (against)

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

-- CONTROL A0145.1 N3_no_nuclear_needed without `volume` (N3_availability_alone_countermodel is a countermodel)
theorem N3_no_nuclear_needed_control (Available : Prop) (D N : Nat)
    (available : Available) :
    Exists fun nuc : Nat => nuc = 0 /\ D <= N + nuc :=
  Exists.intro 0 (And.intro rfl (by omega))

end Editorials.Sufficiency
