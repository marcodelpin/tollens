/-
  A0146 - demand grows, solar alone is not enough (for)
  Verdict: VALID with `mixShort` (RECONSTRUCTED, no figure given); INVALID without it (countermodel `N4_solar_short_countermodel`)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Editorials/Nuclear.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean editorials/snippets/A0146.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Editorials.Demand

/-- A0146 (VALID only with the added premise) Sola: demand in 2035 is 391 TWh (Terna's projection,
    as cited by F0177); solar alone is not enough ("Non basta l'energia solare"); so a supply that
    meets demand needs nuclear power (`nuc > 0`). From these premises it follows only with the
    premise that the WHOLE non-nuclear mix `N` (solar, wind, hydro, storage) falls short of
    demand (`mixShort`), RECONSTRUCTED as a bound on annual totals from F0177 ("senza il piatto
    forte ... non si va da nessuna parte"), which gives no figure for the whole mix. Of the
    stated premises only `mixShort` is needed. -/
theorem N4_nuclear_needed (D S N : Nat)
    -- [fact] demand in 2035 is 391 TWh per year: Terna, "Adeguatezza Italia", as cited by F0177 (2026); not checked here
    (demand : D = 391)
    -- [fact] solar alone does not cover demand (F0177, 2026; no figure given)
    (solarShort : S < D)
    -- [definition] solar is part of the non-nuclear mix
    (solarInMix : S <= N)
    -- [Sola's premise] RECONSTRUCTED as a bound on annual totals: the whole non-nuclear mix does not cover demand (F0177, 2026; no figure given)
    (mixShort : N < D) :
    forall nuc : Nat, D <= N + nuc -> 0 < nuc := by
  intro nuc h
  omega

/-- A0146 (countermodel) What `mixShort` does for `N4_nuclear_needed`: demand 391, solar 300 (short
    of demand), the non-nuclear mix 400 (solar included): every other premise holds and a supply
    with no nuclear power meets demand. "Solar is not enough" does not give "nuclear is needed". -/
theorem N4_solar_short_countermodel :
    (391 : Nat) = 391 /\ (300 : Nat) < 391 /\ (300 : Nat) <= 400 /\
      Not (forall nuc : Nat, 391 <= 400 + nuc -> 0 < nuc) :=
  And.intro rfl (And.intro (by decide) (And.intro (by decide)
    (fun h => absurd (h 0 (by decide)) (by decide))))

end Editorials.Demand

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Editorials.Demand.N4_nuclear_needed
#print axioms Editorials.Demand.N4_solar_short_countermodel
