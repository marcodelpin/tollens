/-
  NEGATIVE CONTROL for A0147 - where the two editorials disagree

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Editorials.Disagreement

/-- A0147 (INCONSISTENT) The two sufficiency premises contradict each other: Ambrosi's `volume`
    (the non-nuclear supply covers demand, A0145) and Sola's `mixShort` (it does not, A0146).
    This is a disagreement on an EMPIRICAL quantity, the supply the non-nuclear mix can deliver. -/
theorem N5_sufficiency_inconsistent (D N : Nat)
    -- [Ambrosi's premise] RECONSTRUCTED: non-nuclear supply covers demand (F0176, 2026)
    (volume : D <= N)
    -- [Sola's premise] the non-nuclear mix does not cover demand (F0177, 2026)
    (mixShort : N < D) :
    False := by
  omega

/-- A0147 (INCONSISTENT) The two horizon premises contradict each other: Ambrosi's (under eight
    years, A0144) and Sola's (eight years acceptable, A0144). A disagreement on a VALUE: how long
    a wait is acceptable, for goals the two pieces name differently. -/
theorem N5_horizon_inconsistent (H : Nat)
    -- [Ambrosi's premise] RECONSTRUCTED: the acceptable horizon is under eight years (F0176, 2026)
    (hA : H < 8)
    -- [Sola's premise] RECONSTRUCTED: an eight-year horizon is acceptable (F0177, 2026)
    (hS : 8 <= H) :
    False := by
  omega

/-- A0147 (CONSISTENT) The facts the two pieces share do not decide between them: with demand at
    391 TWh, the first reactor eight years away and the 2011 rejection, one choice of the
    disputed quantities (non-nuclear supply `N`, horizon `H`) gives both of Ambrosi's
    conclusions (no nuclear needed, delay too long) and another gives both of Sola's (nuclear
    needed, delay acceptable). -/
theorem N5_shared_facts_open :
    (Exists fun N : Nat => Exists fun H : Nat =>
      (391 <= N + 0) /\ Not (8 <= H)) /\
    (Exists fun N : Nat => Exists fun H : Nat =>
      (forall nuc : Nat, 391 <= N + nuc -> 0 < nuc) /\ 8 <= H) :=
  And.intro
    (Exists.intro 400 (Exists.intro 5 (And.intro (by decide) (by decide))))
    (Exists.intro 300 (Exists.intro 10 (And.intro (fun nuc h => by omega) (by decide))))

/-- A0147 (VALID) The shared facts plus the disputed premises decide everything: for ANY values,
    with demand 391 and the delay 8, the pair (`D <= N`, `H < 8`) gives Ambrosi's two
    conclusions and the pair (`N < D`, `8 <= H`) gives Sola's. The verdicts of the two pieces
    turn on these two quantities and on the referendum reading (A0143), on nothing else that
    the reconstruction found. -/
theorem N5_disputed_premises_decide (D N delay H : Nat)
    -- [fact] demand in 2035 is 391 TWh: Terna as cited by F0177 (2026); not contested by F0176
    (demand : D = 391)
    -- [fact] the first reactor in 2034, eight years after the law: inside the ranges of F0176 and F0177 (2026)
    (dates : delay = 8) :
    ((D <= N /\ H < 8) ->
        (Exists fun nuc : Nat => nuc = 0 /\ D <= N + nuc) /\ Not (delay <= H)) /\
    ((N < D /\ 8 <= H) ->
        (forall nuc : Nat, D <= N + nuc -> 0 < nuc) /\ delay <= H) := by
  constructor
  . intro h
    exact And.intro (Exists.intro 0 (And.intro rfl (by omega))) (by omega)
  . intro h
    exact And.intro (fun nuc hn => by omega) (by omega)

-- CONTROL A0147.1 N5_sufficiency_inconsistent: Sola's `mixShort` weakened to "the mix covers at most demand"
theorem N5_sufficiency_inconsistent_control (D N : Nat)
    (volume : D <= N)
    (mixShort : N <= D) :
    False := by
  omega

-- CONTROL A0147.2 N5_horizon_inconsistent without Sola's horizon `hS`
theorem N5_horizon_inconsistent_control (H : Nat)
    (hA : H < 8) :
    False := by
  omega

-- CONTROL A0147.3 N5_disputed_premises_decide without the shared date premise `dates`
theorem N5_disputed_premises_decide_control (D N delay H : Nat)
    (demand : D = 391) :
    ((D <= N /\ H < 8) ->
        (Exists fun nuc : Nat => nuc = 0 /\ D <= N + nuc) /\ Not (delay <= H)) /\
    ((N < D /\ 8 <= H) ->
        (forall nuc : Nat, D <= N + nuc -> 0 < nuc) /\ delay <= H) := by
  constructor
  . intro h
    exact And.intro (Exists.intro 0 (And.intro rfl (by omega))) (by omega)
  . intro h
    exact And.intro (fun nuc hn => by omega) (by omega)

end Editorials.Disagreement
