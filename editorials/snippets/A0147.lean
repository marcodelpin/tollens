/-
  A0147 - where the two editorials disagree
  Verdict: INCONSISTENT (sufficiency, with the comparison premises); INCONSISTENT (horizon, only with `sameHorizon`); CONSISTENT (two different horizons); CONSISTENT (the inputs fixed for the comparison are open to both sides); VALID (the disputed premises decide)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Editorials/Nuclear.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean editorials/snippets/A0147.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Editorials.Disagreement

/-- A0147 (INCONSISTENT) The two sufficiency premises contradict each other once the two pieces
    are compared on the same terms: Ambrosi's `volume` (the non-nuclear supply covers demand,
    A0145) and Sola's `mixShort` (it does not, A0146), with the comparison premises that both
    speak of the same year and demand (`sameDemand`) and of the same non-nuclear supply
    (`sameSupply`). Neither piece states these; they are added to compare them. On those terms the
    disagreement is on an EMPIRICAL quantity, the supply the non-nuclear mix can deliver. -/
theorem N5_sufficiency_inconsistent (DA NA DS NS : Nat)
    -- [Ambrosi's premise] RECONSTRUCTED: non-nuclear supply covers demand, annual totals (F0176, 2026; no year or figure given)
    (volume : DA <= NA)
    -- [Sola's premise] RECONSTRUCTED: the non-nuclear mix does not cover demand (F0177, 2026; no figure given)
    (mixShort : NS < DS)
    -- [definition] RECONSTRUCTED, a comparison premise: the two pieces speak of the same year and the same demand
    (sameDemand : DA = DS)
    -- [definition] RECONSTRUCTED, a comparison premise: and of the same non-nuclear supply
    (sameSupply : NA = NS) :
    False := by
  omega

/-- A0147 (INCONSISTENT) The two horizon premises contradict each other only if the two horizons
    are one: Ambrosi's (under eight years, A0144, for emission cuts) and Sola's (eight years
    acceptable, A0144, for a supply without fossil fuels), with the comparison premise that the two
    acceptable waits are the same (`sameHorizon`). The pieces judge the delay against different
    goals, and two different horizons satisfy both (`N5_two_horizons_model`). -/
theorem N5_horizon_inconsistent (HA HS : Nat)
    -- [Ambrosi's premise] RECONSTRUCTED: the acceptable horizon for emission cuts is under eight years (F0176, 2026)
    (hA : HA < 8)
    -- [Sola's premise] RECONSTRUCTED: an eight-year horizon is acceptable for a supply without fossil fuels (F0177, 2026)
    (hS : 8 <= HS)
    -- [moral premise] RECONSTRUCTED, a comparison premise: the two horizons are one and the same
    (sameHorizon : HA = HS) :
    False := by
  omega

/-- A0147 (model) Without `sameHorizon` the two horizon premises are compatible: a horizon of 7
    years for Ambrosi's goal and one of 8 years for Sola's satisfy both. -/
theorem N5_two_horizons_model : Exists fun HA : Nat => Exists fun HS : Nat => HA < 8 /\ 8 <= HS :=
  Exists.intro 7 (Exists.intro 8 (And.intro (by decide) (by decide)))

/-- A0147 (CONSISTENT) The quantitative facts the two pieces share do not decide between them:
    with demand at 391 TWh and the first reactor eight years away, one choice of the disputed
    quantities (non-nuclear supply `N`, horizon `H`) gives both of Ambrosi's conclusions (no
    nuclear needed, delay too long) and another gives both of Sola's (nuclear needed, delay
    acceptable). The referendum is not in this theorem (see A0143). -/
theorem N5_shared_facts_open :
    (Exists fun N : Nat => Exists fun H : Nat =>
      (391 <= N + 0) /\ Not (8 <= H)) /\
    (Exists fun N : Nat => Exists fun H : Nat =>
      (forall nuc : Nat, 391 <= N + nuc -> 0 < nuc) /\ 8 <= H) :=
  And.intro
    (Exists.intro 400 (Exists.intro 5 (And.intro (by decide) (by decide))))
    (Exists.intro 300 (Exists.intro 10 (And.intro (fun nuc h => by omega) (by decide))))

/-- A0147 (VALID) The inputs fixed for the comparison plus the disputed premises decide the
    quantitative conclusions: for ANY values, with demand 391 and the delay 8, the pair
    (`D <= N`, `H < 8`) gives Ambrosi's two conclusions and the pair (`N < D`, `8 <= H`) gives
    Sola's. The two pairs are separate hypotheses, so `N` and `H` may stand for different values
    in each; the theorem compares annual totals for one year and demand. The referendum is not in
    this theorem (see A0143). -/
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

end Editorials.Disagreement

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Editorials.Disagreement.N5_sufficiency_inconsistent
#print axioms Editorials.Disagreement.N5_horizon_inconsistent
#print axioms Editorials.Disagreement.N5_two_horizons_model
#print axioms Editorials.Disagreement.N5_shared_facts_open
#print axioms Editorials.Disagreement.N5_disputed_premises_decide
