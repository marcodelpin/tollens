/-
  A0089 (was X3) - E5 against C5: the channels of adjustment under a fixed exchange rate
  Verdict: VALID with the two-channel premise, INVALID without it (productivity countermodel), VALID with labour shedding; both VALID results assume a positive competitiveness gain (hgain)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Economics/Euro.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean economics/snippets/A0089.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Economics.Euro.Channels

/-- An economy over one adjustment period, relative to its trading partners. Changes in
    percentage points: nominal depreciation, wage growth, productivity growth. Unemployment
    and its natural rate in tenths of a point. -/
structure Economy where
  devaluation : Int
  wageGrowth : Int
  productivityGrowth : Int
  unemployment : Int
  natural : Int

/-- Competitiveness gain: the fall in relative unit labour cost in foreign currency. Unit
    labour cost is wage over productivity (C5 P1, DEFINITION), so in log-changes the gain is
    devaluation - wage growth + productivity growth. -/
def gain (e : Economy) : Int := e.devaluation - e.wageGrowth + e.productivityGrowth

/-- E5: the nominal exchange rate is fixed (monetary union). -/
def FixedRate (e : Economy) : Prop := e.devaluation = 0

/-- E5 P1 read as exhaustive: only the exchange rate and wages move; productivity is held
    fixed. This is the premise C5 rejects. -/
def TwoChannels (e : Economy) : Prop := e.productivityGrowth = 0

/-- E5 P2, the Phillips relation in monotone form: relative wages fall only if unemployment
    is above its natural rate. -/
def Phillips (e : Economy) : Prop := e.wageGrowth < 0 -> e.unemployment > e.natural

/-- A0089 (VALID) E5 P3: with a fixed rate, two exhaustive channels and the Phillips relation,
    any competitiveness gain comes with unemployment above its natural rate. -/
theorem e5_unemployment (e : Economy) (fixed : FixedRate e) (two : TwoChannels e)
    (phillips : Phillips e) (hgain : 0 < gain e) : e.unemployment > e.natural := by
  unfold FixedRate at fixed
  unfold TwoChannels at two
  unfold gain at hgain
  apply phillips
  omega

/-- C5's productivity channel (illustrative numbers): fixed rate, wages unchanged,
    productivity up 3 points, unemployment at its natural rate (6.0%). -/
def productivityEconomy : Economy :=
  { devaluation := 0, wageGrowth := 0, productivityGrowth := 3, unemployment := 60,
    natural := 60 }

/-- A0089 (INVALID) Without the exhaustiveness premise E5 P3 does not follow: a countermodel in
    which the rate is fixed, the Phillips relation holds, competitiveness improves, and
    unemployment is not above its natural rate. -/
theorem c5_countermodel :
    FixedRate productivityEconomy /\ Phillips productivityEconomy /\
      0 < gain productivityEconomy /\
      Not (productivityEconomy.unemployment > productivityEconomy.natural) := by
  unfold FixedRate Phillips gain productivityEconomy
  decide

/-- C5 P3 generalized into a premise: productivity rises only with labour shedding, i.e.
    with unemployment above its natural rate. -/
def LabourShedding (e : Economy) : Prop :=
  0 < e.productivityGrowth -> e.unemployment > e.natural

/-- A0089 (VALID) With the labour-shedding premise in place of exhaustiveness, E5's conclusion
    follows again: the two readings overlap where productivity gains come from job losses. -/
theorem e5_with_shedding (e : Economy) (fixed : FixedRate e) (phillips : Phillips e)
    (shedding : LabourShedding e) (hgain : 0 < gain e) : e.unemployment > e.natural := by
  unfold FixedRate at fixed
  unfold gain at hgain
  cases Classical.em (e.wageGrowth < 0) with
  | inl hw => exact phillips hw
  | inr hw => exact shedding (by omega)

end Economics.Euro.Channels

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Economics.Euro.Channels.e5_unemployment
#print axioms Economics.Euro.Channels.c5_countermodel
#print axioms Economics.Euro.Channels.e5_with_shedding
