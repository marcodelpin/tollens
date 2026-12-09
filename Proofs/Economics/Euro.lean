/-
  Economics and politics - the EU and the euro (topic 1).

  The theses E1..E15 of `economics/GOOFYNOMICS.md` (E16..E20 in part 2 of `economics/PRO-EURO.md`)
  and the answers C1..C20 of `economics/PRO-EURO.md`, formalized where logic can say something. One id per pair (A0087..A0099).
  As everywhere in this repository, a verdict says what FOLLOWS from which premises, never
  whether a premise is true: the empirical premises are tagged and sourced in the economics
  files and on the pages, not proved here.

  Numbers. Lean 4 core has no real numbers. Quantities are whole numbers (Int) on a scale
  chosen per item: multipliers and elasticities in hundredths (100 = 1), changes in
  percentage points or tenths of a point. Ratios are compared by cross-multiplication (with
  positive denominators, a / b > c / d exactly when a * d > c * b), so no division is taken.
  Where a theorem must not depend on the integers (A0088, Tinbergen), it is proved for any
  type that satisfies a short list of algebraic laws, declared as explicit hypotheses, and
  the integers are shown to satisfy them.

  Each block below (one per id) is self-contained: the snippet `economics/snippets/X<n>.lean` is the
  block copied unchanged.
-/

/-! ## A0087 - E7 against C7: the debt ratio after a spending cut -/

namespace Economics.Euro.DebtRatio

/-- The ratio D1 / Y1 is higher than D0 / Y0. With positive denominators this is the same as
    D1 * Y0 > D0 * Y1 (cross-multiplication), which is how it is stated: no division. -/
def RatioRises (D0 Y0 D1 Y1 : Int) : Prop := D1 * Y0 > D0 * Y1

/-- E7 P1-P2, the model: a spending cut g lowers public debt by g. Everything is multiplied
    by 100 (the scale of the multiplier below), which does not change the ratio. -/
def debtAfter (D g : Int) : Int := 100 * D - 100 * g

/-- E7 P1-P2, the model: GDP falls by m * g, where m is the spending multiplier in
    hundredths (m = 100 is a multiplier of 1, m = 0 a cut with no effect on GDP). -/
def gdpAfter (Y g m : Int) : Int := 100 * Y - m * g

/-- The model is meaningful: positive debt D, GDP Y and cut g, and GDP still positive after
    the cut (so both ratios have positive denominators). -/
def Meaningful (D Y g m : Int) : Prop := 0 < D /\ 0 < Y /\ 0 < g /\ m * g < 100 * Y

/-- Algebra: the gap between the two cross-products is g times (D * m - 100 * Y). -/
theorem gap_identity (D Y g m : Int) :
    debtAfter D g * Y - D * gdpAfter Y g m = g * (D * m - 100 * Y) := by
  unfold debtAfter gdpAfter
  grind

/-- A0087 (VALID) E7's threshold: in the model, the debt ratio rises after a spending cut
    exactly when D * m > 100 * Y, i.e. when the multiplier times the debt ratio exceeds 1.
    Premise `model`: the model of E7 P1-P2 with positive quantities. -/
theorem debt_ratio_threshold (D Y g m : Int) (model : Meaningful D Y g m) :
    RatioRises D Y (debtAfter D g) (gdpAfter Y g m) <-> D * m > 100 * Y := by
  have hg : 0 < g := by unfold Meaningful at model; omega
  have e := gap_identity D Y g m
  unfold RatioRises
  constructor
  . intro h
    have h1 : 0 < g * (D * m - 100 * Y) := by omega
    have h2 := Int.pos_of_mul_pos_right h1 hg
    omega
  . intro h
    have h1 : 0 < g * (D * m - 100 * Y) := Int.mul_pos hg (by omega)
    omega

/-- E7 P2, the blog's worked example (computed): debt 6, GDP 5, a cut of 1 with multiplier 1.
    The ratio goes from 6/5 = 120% to 5/4 = 125%: it rises. -/
theorem blog_example : RatioRises 6 5 (debtAfter 6 1) (gdpAfter 5 1 100) := by
  unfold RatioRises debtAfter gdpAfter
  decide

/-- E7 P2, the counter-case of the same post (computed): debt 4, GDP 5, same cut and
    multiplier. The ratio goes from 80% to 75%: it does not rise. -/
theorem counter_case : Not (RatioRises 4 5 (debtAfter 4 1) (gdpAfter 5 1 100)) := by
  unfold RatioRises debtAfter gdpAfter
  decide

/-- A0087, E7's reading (VALID from the threshold). Premise `multiplier_one`: the multiplier is 1
    (E7 P2). Premise `high_debt`: debt above GDP (ratio above 100%). Then the cut raises the
    ratio. -/
theorem e7_reading (D Y g m : Int) (model : Meaningful D Y g m) (multiplier_one : m = 100)
    (high_debt : Y < D) : RatioRises D Y (debtAfter D g) (gdpAfter Y g m) := by
  rw [debt_ratio_threshold D Y g m model]
  subst multiplier_one
  omega

/-- A0087, C7's reading (VALID from the threshold). Premise `nonpositive_multiplier`: the
    multiplier of a spending-based consolidation is zero or negative (C7 P1, in the reading
    "expansionary consolidation"). Then the cut does not raise the ratio, at any debt level. -/
theorem c7_reading (D Y g m : Int) (model : Meaningful D Y g m)
    (nonpositive_multiplier : m <= 0) :
    Not (RatioRises D Y (debtAfter D g) (gdpAfter Y g m)) := by
  rw [debt_ratio_threshold D Y g m model]
  have hD : 0 <= D := by unfold Meaningful at model; omega
  have h := Int.mul_le_mul_of_nonneg_left nonpositive_multiplier hD
  have hY : 0 < Y := by unfold Meaningful at model; omega
  rw [Int.mul_zero] at h
  omega

/-- A0087 (CONSISTENT) A state-dependent multiplier (C7 P1 for normal times, C7 P3 and E7 P2 for
    the 2010-2011 recession) makes the two readings hold together: at the same debt ratio of
    120%, the cut raises the ratio with multiplier 1 and does not with multiplier 0. -/
theorem state_dependent_model :
    RatioRises 6 5 (debtAfter 6 1) (gdpAfter 5 1 100) /\
      Not (RatioRises 6 5 (debtAfter 6 1) (gdpAfter 5 1 0)) := by
  unfold RatioRises debtAfter gdpAfter
  decide

end Economics.Euro.DebtRatio

/-! ## A0088 - E13 against C13: Tinbergen, targets and instruments -/

namespace Economics.Euro.Tinbergen

/-- The algebra the impossibility theorem needs, declared as explicit hypotheses instead of
    taken from a library: a zero, a one, a product, and four laws. The integers satisfy them
    (`intScalars`), and so do the rationals and the reals: the theorem does not depend on
    instruments being whole numbers. -/
structure Scalars (S : Type) where
  zero : S
  one : S
  mul : S -> S -> S
  /-- Zero and one differ. -/
  zero_ne_one : Not (zero = one)
  /-- Anything times zero is zero. -/
  mul_zero : forall x, mul x zero = zero
  /-- Zero times anything is zero. -/
  zero_mul : forall x, mul zero x = zero
  /-- No zero divisors: a product is zero only if a factor is. -/
  no_zero_divisors : forall x y, mul x y = zero -> x = zero \/ y = zero

/-- The integers satisfy the laws (so the hypotheses are not vacuous). -/
def intScalars : Scalars Int where
  zero := 0
  one := 1
  mul := fun x y => x * y
  zero_ne_one := by decide
  mul_zero := Int.mul_zero
  zero_mul := Int.zero_mul
  no_zero_divisors := fun _ _ h => Int.mul_eq_zero.mp h

/-- One instrument u moves the two targets by a1 * u and a2 * u (a linear system). The
    target pair (t1, t2) is reachable when some setting of u gives both. -/
def ReachableOne {S : Type} (A : Scalars S) (a1 a2 t1 t2 : S) : Prop :=
  exists u, A.mul a1 u = t1 /\ A.mul a2 u = t2

/-- A0088 (VALID) E13 P1, Tinbergen with two targets and one instrument: whatever the effects
    a1, a2 of the instrument, some target pair is not reachable. Premise `A`: the algebraic
    laws above. -/
theorem one_instrument_not_all {S : Type} (A : Scalars S) (a1 a2 : S) :
    exists t1 t2, Not (ReachableOne A a1 a2 t1 t2) := by
  cases Classical.em (a1 = A.zero) with
  | inl h =>
    refine Exists.intro A.one (Exists.intro A.zero ?_)
    intro hr
    cases hr with
    | intro u hu =>
      apply A.zero_ne_one
      rw [<- hu.1, h, A.zero_mul]
  | inr h =>
    refine Exists.intro A.zero (Exists.intro A.one ?_)
    intro hr
    cases hr with
    | intro u hu =>
      cases A.no_zero_divisors a1 u hu.1 with
      | inl h1 => exact h h1
      | inr h2 =>
        apply A.zero_ne_one
        rw [<- hu.2, h2, A.mul_zero]

/-- Two instruments on the integers, as a model of C13: fiscal policy u1 raises output by u1
    and lowers the external balance by u1; a supply-side instrument u2 (productivity, wage
    coordination: C13 P1-P3) raises the balance by u2 and leaves output unchanged. -/
def reachC13 (t1 t2 : Int) : Prop := exists u1 u2, u1 = t1 /\ -u1 + u2 = t2

/-- A0088 (CONSISTENT) C13: with two independent instruments every target pair is reachable. -/
theorem c13_every_target (t1 t2 : Int) : reachC13 t1 t2 :=
  Exists.intro t1 (Exists.intro (t2 + t1) (And.intro rfl (by omega)))

/-- E13's implicit premise, as a model: the second instrument works like the first, through
    demand compression (internal devaluation lowers output and raises the balance by the same
    amount as a fiscal tightening). The two columns are collinear. -/
def reachCollinear (t1 t2 : Int) : Prop := exists u1 u2, u1 - u2 = t1 /\ -u1 + u2 = t2

/-- A0088 (VALID) With this collinear pair, raising output and improving the balance together
    (targets 1 and 1) is not reachable: each instrument moves the two targets by equal and
    opposite amounts, so the reachable targets always sum to zero. Collinearity alone does not
    exclude (1, 1): columns (1, 1) and (2, 2) reach it. -/
theorem collinear_not_both : Not (reachCollinear 1 1) := by
  intro h
  cases h with
  | intro u1 h1 =>
    cases h1 with
    | intro u2 h2 => omega

end Economics.Euro.Tinbergen

/-! ## A0089 - E5 against C5: the channels of adjustment under a fixed exchange rate -/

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

/-! ## A0090 - E11 against C11: the Marshall-Lerner condition -/

namespace Economics.Euro.MarshallLerner

/-- First-order change of the trade balance, in domestic currency, times 10,000 (one factor
    100 from the elasticities in hundredths, one from dev in whole percent), after a
    devaluation of dev percent. Exports X0 (value) grow in volume by ex * dev / 100 at fixed
    domestic prices; imports M0 cost dev percent more in domestic currency and fall in volume
    by em * dev / 100. Elasticities ex, em in hundredths and in absolute value. The standard
    approximation (E11 P1): supply prices fixed (infinite supply elasticities), first order
    (the product of two small changes dropped). -/
def balanceChange (X0 M0 ex em dev : Int) : Int := X0 * ex * dev - M0 * (100 - em) * dev

/-- Algebra: with balanced initial trade the change is (X0 * dev) times (ex + em - 100). -/
theorem balanced_identity (X0 ex em dev : Int) :
    balanceChange X0 X0 ex em dev = (X0 * dev) * (ex + em - 100) := by
  unfold balanceChange
  grind

/-- A0090 (VALID) Marshall-Lerner. Premise `balanced`: trade is balanced before the devaluation
    (X0 = M0). Premises `hX`, `hdev`: positive trade and a devaluation. Then the balance
    improves exactly when the two elasticities sum to more than 1 (100 in hundredths). -/
theorem marshall_lerner (X0 M0 ex em dev : Int) (balanced : X0 = M0) (hX : 0 < X0)
    (hdev : 0 < dev) : 0 < balanceChange X0 M0 ex em dev <-> ex + em > 100 := by
  subst balanced
  rw [balanced_identity]
  have hp : 0 < X0 * dev := Int.mul_pos hX hdev
  constructor
  . intro h
    have h2 := Int.pos_of_mul_pos_right h hp
    omega
  . intro h
    exact Int.mul_pos hp (by omega)

/-- A0090, E11 P2 (Greece): an export elasticity of 1.1, whatever the import elasticity (at
    least 0), satisfies the condition; with balanced trade the devaluation improves the
    balance. -/
theorem e11_greece (X0 em dev : Int) (hX : 0 < X0) (hdev : 0 < dev) (hem : 0 <= em) :
    0 < balanceChange X0 X0 110 em dev :=
  (marshall_lerner X0 X0 110 em dev rfl hX hdev).mpr (by omega)

/-- A0090 (INVALID without balanced trade) The condition is not sufficient when trade starts in
    deficit (illustrative numbers): imports ten times exports, elasticities 0.6 and 0.5 (sum
    1.1), a 10% devaluation, and the balance worsens. -/
theorem unbalanced_countermodel :
    60 + 50 > 100 /\ Not (0 < balanceChange 1 10 60 50 10) := by
  unfold balanceChange
  decide

end Economics.Euro.MarshallLerner

/-! ## A0091 - E9 against C9: exchange-rate pass-through -/

namespace Economics.Euro.PassThrough

/-- A devaluation episode: its size and the consumer-price inflation over the episode, in
    percent. -/
structure Episode where
  devaluation : Int
  inflation : Int

/-- E9 P2 (EMPIRICAL, IMF IFS as cited by the blog): in 1992-1993 the lira depreciated by
    20% and inflation was 4% (down from 5%). -/
def italy1992 : Episode := { devaluation := 20, inflation := 4 }

/-- The claim E9 rejects: every devaluation of k% produces k% inflation. -/
def OneForOne (record : List Episode) : Prop :=
  forall e, List.Mem e record -> e.inflation = e.devaluation

/-- A0091 (VALID) E9: one episode refutes the universal one-for-one claim, read as equality of
    observed inflation and depreciation; it says nothing about a causal pass-through coefficient. -/
theorem one_for_one_refuted : Not (OneForOne [italy1992]) := by
  intro h
  have h1 := h italy1992 (List.Mem.head _)
  unfold italy1992 at h1
  contradiction

/-- Two regimes: the record 1975-2009 (lira, then euro), and a future exit from the euro. -/
inductive Regime where
  | historical
  | exit

/-- A0091 (VALID) E9's inference to an exit, with its bridge. Premise `partial_hist`: historical
    pass-through below one-for-one (100 in hundredths; E9 P4 says about 40). Premise
    `invariance`: the monetary regime does not change pass-through. -/
theorem e9_with_invariance (pt : Regime -> Int) (partial_hist : pt .historical < 100)
    (invariance : pt .exit = pt .historical) : pt .exit < 100 := by
  omega

/-- C9's reading (illustrative number, C9 gives none): pass-through 40 historically, 100
    after an exit (loss of euro invoicing, a large move, lost credibility). -/
def c9Passthrough : Regime -> Int
  | .historical => 40
  | .exit => 100

/-- A0091 (INVALID without invariance) Historical pass-through partial, exit pass-through not:
    the premise holds and the conclusion fails. C9 P1-P2 deny the invariance premise. -/
theorem c9_countermodel :
    c9Passthrough .historical < 100 /\ Not (c9Passthrough .exit < 100) := by
  decide

end Economics.Euro.PassThrough

/-! ## A0092 - E2 against C2: a private foreign-debt crisis -/

namespace Economics.Euro.ForeignDebt

/-- Changes 2000-2007 in tenths of a point of GDP (600 = 60 points). -/
structure Changes where
  publicDebt : Int
  publicForeign : Int
  privateForeign : Int

/-- E2 P2 (DEFINITION): foreign debt is public foreign debt plus private foreign debt. -/
def foreign (c : Changes) : Int := c.publicForeign + c.privateForeign

/-- The bridge E2 leaves implicit (its own formalization note): while total public debt was
    flat or falling, the part of it held abroad did not grow. -/
def NoForeignShift (c : Changes) : Prop := c.publicDebt <= 0 -> c.publicForeign <= 0

/-- E2's conclusion, as a contribution inequality: the change in private foreign debt is at
    least the change in total foreign debt. It does not by itself say that foreign debt rose. -/
def PrivateIncrease (c : Changes) : Prop := c.privateForeign >= foreign c

/-- A0092 (VALID) E2 P1-P3 with the bridge. Premise `public_flat`: total public debt flat or
    falling (E2 P1, P3). Premise `bridge`: no shift of public debt to foreign holders. -/
theorem e2_private (c : Changes) (public_flat : c.publicDebt <= 0)
    (bridge : NoForeignShift c) : PrivateIncrease c := by
  have h := bridge public_flat
  unfold PrivateIncrease foreign
  omega

/-- Public debt flat, but foreigners buy 60 points of it (illustrative). -/
def shiftModel : Changes := { publicDebt := 0, publicForeign := 600, privateForeign := 0 }

/-- A0092 (INVALID without the bridge) Foreign debt up 60 points, public debt flat, and the
    increase is not private. -/
theorem shift_countermodel :
    foreign shiftModel = 600 /\ shiftModel.publicDebt <= 0 /\
      Not (PrivateIncrease shiftModel) := by
  unfold foreign PrivateIncrease shiftModel
  decide

/-- The joint claims of E2 and C2 on Spain. Spain's public debt from 62.4% to 36.3% of GDP
    (C2 P1, ECB): a change of -26.1 points. Foreign debt up about 60 points (E2 P1, Lane and
    Milesi-Ferretti, Greece, Portugal, Spain). Euro-area private debt up 27% (C2 P1, a
    different quantity, kept apart as `privateGrowth`). No source gives the split of foreign
    debt into public and private: that part of the model is illustrative. -/
structure Joint where
  c : Changes
  privateGrowth : Int

def spainModel : Joint :=
  { c := { publicDebt := 363 - 624, publicForeign := -100, privateForeign := 700 },
    privateGrowth := 27 }

/-- A0092 (CONSISTENT) The premises of both sides hold together, and both reach the same
    diagnosis: the increase in foreign debt was private. -/
theorem joint_model :
    spainModel.c.publicDebt = -261 /\ foreign spainModel.c = 600 /\
      0 < spainModel.privateGrowth /\ NoForeignShift spainModel.c /\
      PrivateIncrease spainModel.c := by
  unfold spainModel NoForeignShift PrivateIncrease foreign
  decide

end Economics.Euro.ForeignDebt

/-! ## A0093 - E1 against C1: optimum currency area and endogeneity -/

namespace Economics.Euro.OCA

/-- The ways an asymmetric shock can be absorbed (E1, formalization note): the four named
    channels, and `other` for any further channel (price flexibility outside wages, migration of
    capital, ...). That only the four are used is not built into this type: it is the premise
    `four_channels` of `e1_wages`. -/
inductive Channel where
  | mobility
  | transfers
  | wages
  | exchangeRate
  | other

/-- A currency area, described by yes/no facts. -/
structure Area where
  /-- one currency: no national exchange rate -/
  union : Bool
  /-- labour moves easily between regions -/
  mobility : Bool
  /-- large fiscal transfers or a common shock absorber -/
  transfers : Bool
  /-- trade integration has risen -/
  integrated : Bool
  /-- business cycles are synchronized -/
  synchronized : Bool
  /-- a large asymmetric shock hits -/
  asymmetricShock : Bool
  /-- the shock is absorbed through this channel -/
  adjustsBy : Channel -> Bool

/-- An asymmetric shock is absorbed through some channel, and a channel is used only if it
    exists (no exchange rate in a union). -/
def Absorbs (a : Area) : Prop :=
  (a.asymmetricShock = true -> exists c, a.adjustsBy c = true) /\
  (a.adjustsBy .mobility = true -> a.mobility = true) /\
  (a.adjustsBy .transfers = true -> a.transfers = true) /\
  (a.adjustsBy .exchangeRate = true -> a.union = false)

/-- A0093 (VALID) E1's core step (E1 P1-P3, E5). Premises: `absorbs` (the shock is absorbed
    through some channel, and only through a channel that exists), `union`, `no_mobility` and
    `no_transfers` (both conceded by C1 P4), `four_channels` (exhaustiveness: no channel besides
    mobility, transfers, wages and the exchange rate takes the shock), `shock`. Then the
    asymmetric shock is absorbed through wages. -/
theorem e1_wages (a : Area) (absorbs : Absorbs a) (union : a.union = true)
    (no_mobility : a.mobility = false) (no_transfers : a.transfers = false)
    (four_channels : a.adjustsBy .other = false)
    (shock : a.asymmetricShock = true) : a.adjustsBy .wages = true := by
  cases absorbs.1 shock with
  | intro c hc =>
    cases c with
    | mobility => rw [absorbs.2.1 hc] at no_mobility; contradiction
    | transfers => rw [absorbs.2.2.1 hc] at no_transfers; contradiction
    | wages => exact hc
    | exchangeRate => rw [absorbs.2.2.2 hc] at union; contradiction
    | other => rw [four_channels] at hc; contradiction

/-- C1 P1 (strong reading, a two-part assumption stronger than the correlation C1 P1 states):
    trade integration makes cycles synchronized; with synchronized cycles no large asymmetric
    shock arises. -/
def Endogeneity (a : Area) : Prop :=
  (a.integrated = true -> a.synchronized = true) /\
  (a.synchronized = true -> a.asymmetricShock = false)

/-- A0093 (VALID) C1's reading: with endogeneity and with integration actually achieved
    (`integrated`), the union faces no asymmetric shock, and E1's conclusion loses its
    antecedent. -/
theorem c1_no_shock (a : Area) (endo : Endogeneity a) (integrated : a.integrated = true) :
    a.asymmetricShock = false :=
  endo.2 (endo.1 integrated)

/-- A union under C1's premise: integrated, synchronized, no shock, nothing to absorb. -/
def endogenousUnion : Area :=
  { union := true, mobility := false, transfers := false, integrated := true,
    synchronized := true, asymmetricShock := false, adjustsBy := fun _ => false }

/-- A0093 (INVALID without the shock) In a union with no mobility and no transfers, adjustment
    through wages does not follow when integration has synchronized the cycles: the premise
    that decides E1 is whether integration raises synchronization (E1 P4 against C1 P1). -/
theorem endogeneity_countermodel :
    Absorbs endogenousUnion /\ Endogeneity endogenousUnion /\
      endogenousUnion.union = true /\ endogenousUnion.mobility = false /\
      endogenousUnion.transfers = false /\
      Not (endogenousUnion.adjustsBy .wages = true) := by
  unfold Absorbs Endogeneity endogenousUnion
  refine And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))) (And.intro ?_ ?_)
  all_goals first | decide | (intro h; exact absurd h (by decide))

/-- C1's proposal as a model: a common shock absorber (transfers := true) takes the shock. -/
def completedUnion : Area :=
  { union := true, mobility := false, transfers := true, integrated := true,
    synchronized := false, asymmetricShock := true,
    adjustsBy := fun c => match c with
      | .transfers => true
      | _ => false }

/-- A0093 (CONSISTENT) A union with a shock absorber: the shock hits, it is absorbed, and not
    through wages. E1's conclusion needs "no transfers", which is a fact about the present
    design (C1 P4), not about every union. -/
theorem completed_union_model :
    Absorbs completedUnion /\ completedUnion.asymmetricShock = true /\
      Not (completedUnion.adjustsBy .wages = true) := by
  unfold Absorbs completedUnion
  refine And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))) ?_
  . intro _
    exact Exists.intro .transfers rfl
  all_goals first | decide | (intro h; exact absurd h (by decide))

end Economics.Euro.OCA

/-! ## A0094 - E6 against C6: who adjusts -/

namespace Economics.Euro.Symmetry

/-- Trade balances of a core and a periphery, in tenths of a point of GDP of the area. -/
structure Balances where
  core : Int
  periphery : Int

/-- E6 P1 (DEFINITION, accepted by both sides): in an area closed to the rest of the world,
    one country's surplus is the other's deficit. -/
def Closed (b : Balances) : Prop := b.core + b.periphery = 0

/-- A0094 (VALID) E6: in a closed area, if the core's balance does not change, the periphery's
    cannot change either. Adjustment by the deficit country alone is impossible. -/
theorem periphery_needs_core (before after : Balances) (closed0 : Closed before)
    (closed1 : Closed after) (core_unchanged : after.core = before.core) :
    after.periphery = before.periphery := by
  unfold Closed at closed0 closed1
  omega

/-- Before: core +5, periphery -5 (illustrative). -/
def before0 : Balances := { core := 50, periphery := -50 }

/-- After: the periphery balances its trade with the rest of the world; the core is unchanged.
    The area is no longer closed. -/
def afterOpen : Balances := { core := 50, periphery := 0 }

/-- A0094 (INVALID without closure) Drop the premise that the area is closed after the
    adjustment: the core's balance is unchanged and the periphery's moves from -50 to 0. -/
theorem open_countermodel :
    Closed before0 /\ afterOpen.core = before0.core /\
      Not (afterOpen.periphery = before0.periphery) := by
  unfold Closed before0 afterOpen
  decide

/-- C6 P3 (DEFINITION, De Grauwe 2012): the scoreboard flags a current-account surplus above
    6% of GDP but a deficit beyond 4%. Values in tenths of a point. -/
def flagged (surplusLimit deficitLimit balance : Int) : Bool :=
  decide (balance > surplusLimit) || decide (balance < -deficitLimit)

/-- A0094 (computed) C6 P3: a core at +5% and a periphery at -5% of GDP. Under the asymmetric
    thresholds (6 and 4) only the periphery is flagged; under the original symmetric ones (4
    and 4) both are. -/
theorem scoreboard_asymmetry :
    flagged 60 40 50 = false /\ flagged 60 40 (-50) = true /\
      flagged 40 40 50 = true /\ flagged 40 40 (-50) = true := by
  decide

end Economics.Euro.Symmetry

/-! ## A0095 - E8 against C8: what "sustainable" means -/

namespace Economics.Euro.Backstop

/-- A member state of a monetary union at one date. `backstop`: the central bank stands ready
    to buy its bonds (C8 P1, P3). `badEquilibrium`: a self-fulfilling run with high spreads is
    possible under the same fundamentals (C8 P2). `imbalance`: the real imbalance to be
    corrected (a current-account deficit), in tenths of a point of GDP. -/
structure State where
  backstop : Bool
  badEquilibrium : Bool
  imbalance : Int

/-- C8's sense of "sustainable": no self-fulfilling run is possible (liquidity). -/
def SustainableLiquidity (s : State) : Prop := s.badEquilibrium = false

/-- E8's sense of "sustainable": the real imbalance is closed (competitiveness, solvency). -/
def SustainableReal (s : State) : Prop := s.imbalance <= 0

/-- C8 P2-P3, model premise (De Grauwe): with a backstop the bad equilibrium disappears. -/
def BackstopRemovesRun (s : State) : Prop := s.backstop = true -> s.badEquilibrium = false

/-- E8 P2 (and C8 P5, Draghi 2014), model premise: the backstop leaves the real imbalance
    where it was. -/
def ImbalanceUnmoved (before after : State) : Prop := after.imbalance = before.imbalance

/-- A0095 (VALID) C8's reading. Premise `model`: the backstop removes the bad equilibrium.
    Premise `backstop`: the backstop is in place. Then the state is sustainable in C8's sense. -/
theorem c8_reading (s : State) (model : BackstopRemovesRun s) (backstop : s.backstop = true) :
    SustainableLiquidity s := by
  unfold SustainableLiquidity
  unfold BackstopRemovesRun at model
  exact model backstop

/-- A0095 (VALID) E8's reading. Premise `unmoved`: the backstop does not move the imbalance.
    Premise `deficit`: there was an imbalance before. Then the state after the backstop is not
    sustainable in E8's sense. -/
theorem e8_reading (before after : State) (unmoved : ImbalanceUnmoved before after)
    (deficit : 0 < before.imbalance) : Not (SustainableReal after) := by
  unfold ImbalanceUnmoved at unmoved
  unfold SustainableReal
  omega

/-- Before the backstop: a run is possible, deficit of 5 points (illustrative). -/
def beforeBackstop : State := { backstop := false, badEquilibrium := true, imbalance := 50 }

/-- After the backstop: no run, same deficit (illustrative). -/
def afterBackstop : State := { backstop := true, badEquilibrium := false, imbalance := 50 }

/-- A0095 (CONSISTENT) The premises of both sides hold together, and so do both conclusions:
    after the backstop the state is sustainable in C8's sense and not in E8's. They contradict
    each other only if "sustainable" has one meaning. -/
theorem joint_model :
    BackstopRemovesRun afterBackstop /\ ImbalanceUnmoved beforeBackstop afterBackstop /\
      Not (SustainableLiquidity beforeBackstop) /\ SustainableLiquidity afterBackstop /\
      Not (SustainableReal afterBackstop) := by
  unfold BackstopRemovesRun ImbalanceUnmoved SustainableLiquidity SustainableReal
    beforeBackstop afterBackstop
  decide

/-- After a backstop accompanied by real adjustment (illustrative): the imbalance closes. -/
def adjustedAfter : State := { backstop := true, badEquilibrium := false, imbalance := 0 }

/-- A0095 (INVALID without `unmoved`) Deficit before, backstop, and the state after is
    sustainable in E8's sense: E8's conclusion needs the premise that the backstop does not
    move the imbalance. -/
theorem moved_countermodel :
    0 < beforeBackstop.imbalance /\ Not (ImbalanceUnmoved beforeBackstop adjustedAfter) /\
      SustainableReal adjustedAfter := by
  unfold ImbalanceUnmoved SustainableReal beforeBackstop adjustedAfter
  decide

end Economics.Euro.Backstop

/-! ## A0096 - E10 against C10: real wages after a devaluation -/

namespace Economics.Euro.RealWages

/-- A decade: average yearly inflation and the cumulative change in real wages, percent. -/
structure Decade where
  averageInflation : Int
  realWageChange : Int

/-- E10 P1 (EMPIRICAL, IMF IFS as cited by the blog): Italy in the 1970s, inflation about 12%
    a year, real wages up about 65% over the decade. -/
def italy1970s : Decade := { averageInflation := 12, realWageChange := 65 }

/-- The first claim E10 rejects: with inflation, real wages fall. -/
def InflationCutsRealWages (record : List Decade) : Prop :=
  forall d, List.Mem d record -> 0 < d.averageInflation -> d.realWageChange < 0

/-- A0096 (VALID) E10: one decade refutes the universal claim. -/
theorem inflation_claim_refuted : Not (InflationCutsRealWages [italy1970s]) := by
  intro h
  have h1 := h italy1970s (List.Mem.head _) (by decide)
  unfold italy1970s at h1
  contradiction

/-- A devaluation episode: its size and the change in real wages over the episode, percent. -/
structure Episode where
  size : Int
  realWageChange : Int

/-- E10 P3 (EMPIRICAL, IMF IFS as cited by the blog): Italy 1992, a 30% devaluation and a 5%
    fall in real wages. -/
def italy1992 : Episode := { size := 30, realWageChange := -5 }

/-- The second claim E10 rejects: a devaluation of k% cuts real wages by k%. -/
def OneForOneCut (record : List Episode) : Prop :=
  forall e, List.Mem e record -> e.realWageChange = -e.size

/-- A0096 (VALID) E10: one episode refutes the one-for-one cut. -/
theorem one_for_one_cut_refuted : Not (OneForOneCut [italy1992]) := by
  intro h
  have h1 := h italy1992 (List.Mem.head _)
  unfold italy1992 at h1
  contradiction

/-- The real wage over an episode, in tenths of a percent of its starting level: the actual
    change (observed, E10's quantity) and the change on the path without the devaluation
    (a counterfactual, C10's reference path; nobody observes it). -/
structure Path where
  actual : Int
  counterfactual : Int

/-- C10's quantity: the real wage at the end relative to the path without the devaluation. -/
def gap (p : Path) : Int := p.actual - p.counterfactual

/-- E10's conclusion on an episode: the fall is smaller than the devaluation (size in percent,
    so times 10 on this scale). -/
def SmallerThanDevaluation (size : Int) (p : Path) : Prop := p.actual > -(size * 10)

/-- C10's conclusion on an episode: the devaluation works through a real wage below the path
    without it. -/
def BelowCounterfactual (p : Path) : Prop := gap p < 0

/-- A0096 (VALID) C10's reading. Premise `flat_reference`: without the devaluation real wages
    would not have fallen (C10's no-adjustment path, an assumption). Premise `fall`: real
    wages fell. Then they are below the reference path. -/
theorem c10_reading (p : Path) (flat_reference : 0 <= p.counterfactual) (fall : p.actual < 0) :
    BelowCounterfactual p := by
  unfold BelowCounterfactual gap
  omega

/-- Italy 1992 with both quantities: actual -5% (E10 P3), reference path flat (illustrative,
    C10 gives no number). -/
def path1992 : Path := { actual := -50, counterfactual := 0 }

/-- A0096 (CONSISTENT) Both conclusions hold on the same episode: the fall is much smaller than
    the 30% devaluation (E10) and the real wage is below the reference path (C10). -/
theorem joint_model :
    SmallerThanDevaluation italy1992.size path1992 /\ BelowCounterfactual path1992 /\
      path1992.actual = italy1992.realWageChange * 10 := by
  unfold SmallerThanDevaluation BelowCounterfactual gap italy1992 path1992
  decide

/-- The same observed fall with a reference path of internal devaluation that would have cut
    real wages by 10% (illustrative). -/
def pathInternal : Path := { actual := -50, counterfactual := -100 }

/-- A0096 (INVALID: the observed change does not decide C10's quantity) Two episodes with the
    same observed change and gaps of opposite sign: what decides is the reference path. -/
theorem observed_does_not_decide :
    path1992.actual = pathInternal.actual /\ BelowCounterfactual path1992 /\
      Not (BelowCounterfactual pathInternal) := by
  unfold BelowCounterfactual gap path1992 pathInternal
  decide

end Economics.Euro.RealWages

/-! ## A0097 - E16 against C20: Italy and the EU budget -/

namespace Economics.Euro.Budget

/-- Italy and the EU budget, in tenths of a billion euro. `netExGrants`: cumulative net balance
    2000-2022, paid minus received, NGEU grants not counted (E16: 97 billion). `netWithGrants`:
    the same balance with the NGEU grants counted (E16: 64 billion). `grants`, `loans`: the
    recovery plan's allocation 2021-2026 (C20: 71.8 and 122.6 billion). -/
structure Flows where
  netExGrants : Int
  netWithGrants : Int
  grants : Int
  loans : Int

/-- E16 (EMPIRICAL, Commission data as cited by the blog) and C20 (EMPIRICAL, Commission
    country page as amended 2023-12-08), on one record. -/
def italy : Flows := { netExGrants := 970, netWithGrants := 640, grants := 718, loans := 1226 }

/-- C20's total: grants plus loans. -/
def allocation (f : Flows) : Int := f.grants + f.loans

/-- The counting rules (DEFINITION, the disputed part): whether the grants count as receipts
    (E16 counts them in its second figure and adds that they will be repaid through new own
    resources), and whether loans count as receipts (they are repaid). -/
def balance (countGrants countLoans : Bool) (f : Flows) : Int :=
  (if countGrants then f.netWithGrants else f.netExGrants) - (if countLoans then f.loans else 0)

/-- A net contributor: positive balance (paid minus received). -/
def NetContributor (b : Int) : Prop := 0 < b

/-- A0097 (computed) C20: 71.8 + 122.6 = 194.4 billion. -/
theorem c20_total : allocation italy = 1944 := by
  unfold allocation italy
  decide

/-- A0097 (CONSISTENT) Both sides' figures hold together: Italy is a net contributor under either
    grant rule while receiving a plan worth 194.4 billion. -/
theorem joint_model :
    NetContributor (balance false false italy) /\ NetContributor (balance true false italy) /\
      0 < allocation italy := by
  unfold NetContributor balance allocation italy
  decide

/-- A0097 (VALID) With loans counted as receipts, a net contributor exactly when the loans are
    smaller than the balance under the grant rule chosen. -/
theorem loans_rule (countGrants : Bool) (f : Flows) :
    NetContributor (balance countGrants true f) <->
      f.loans < (if countGrants then f.netWithGrants else f.netExGrants) := by
  unfold NetContributor balance
  cases countGrants <;> simp <;> omega

/-- A0097 (computed) The loan rule decides: counting the whole loan allocation as received (a
    reading that sets a 2021-2026 allocation against a 2000-2022 balance, shown only to expose
    the rule) turns the sign under both grant rules. -/
theorem counting_decides :
    NetContributor (balance true false italy) /\ Not (NetContributor (balance true true italy)) /\
      Not (NetContributor (balance false true italy)) := by
  unfold NetContributor balance italy
  decide

end Economics.Euro.Budget

/-! ## A0098 - E17 against C16: the single market in a recession -/

namespace Economics.Euro.SingleMarket

/-- One member's exports to a partner: the partner's import share (hundredths) times the
    partner's domestic demand. -/
def exportsTo (share demand : Int) : Int := share * demand

/-- A0098 (VALID) E17's step. Premise `share_pos`: partners import part of what they spend.
    Premise `cut`: partners respond to the shock by cutting domestic demand (E17, through C6 P4,
    a point of agreement). The same share at both dates (fixed share). Then intra-EU exports fall. -/
theorem e17_step (share d0 d1 : Int) (share_pos : 0 < share) (cut : d1 < d0) :
    exportsTo share d1 < exportsTo share d0 := by
  unfold exportsTo
  exact Int.mul_lt_mul_of_pos_left cut share_pos

/-- A0098 (INVALID without `cut`) Partners expand instead (illustrative): exports do not fall. -/
theorem expansion_countermodel : Not (exportsTo 20 1010 < exportsTo 20 1000) := by
  unfold exportsTo
  decide

/-- The area before and after a shock. GDP index (1000 = before the shock) with the single
    market and on C16's counterfactual with barriers; intra-EU exports of one member. -/
structure Area where
  gdpSingleMarket : Int
  gdpBarriers : Int
  intraExports : Int

/-- C16 (EMPIRICAL, model counterfactual, QUEST, in 't Veld 2019): the single market raises GDP
    by 8-9%; the lower end, 8%, is used. Numbers after the shock illustrative. -/
def beforeShock : Area := { gdpSingleMarket := 1000, gdpBarriers := 925, intraExports := 200 }
def afterShock : Area := { gdpSingleMarket := 970, gdpBarriers := 898, intraExports := 180 }

/-- C16's quantity: the level gain of the single market, GDP above the counterfactual by at
    least 8% (cross-multiplied, no division). -/
def LevelGain (a : Area) : Prop := a.gdpSingleMarket * 100 >= a.gdpBarriers * 108

/-- E17's quantity: intra-EU exports fall from one date to the next. -/
def IntraFalls (before after : Area) : Prop := after.intraExports < before.intraExports

/-- A0098 (CONSISTENT) The level gain holds before and after the shock, and intra-EU exports
    fall: the two claims are about different quantities and hold together. -/
theorem joint_model :
    LevelGain beforeShock /\ LevelGain afterShock /\ IntraFalls beforeShock afterShock := by
  unfold LevelGain IntraFalls beforeShock afterShock
  decide

end Economics.Euro.SingleMarket

/-! ## A0099 - E18 against C19: the euro's international role -/

namespace Economics.Euro.Reserves

/-- Shares in tenths of a percent (illustrative: C19 gives a rank, E18 a direction).
    Trading: the dollar, the euro, the largest other currency. Reserves: the euro's share of
    official reserves in 2009 and in 2016. -/
structure Shares where
  usdTrading : Int
  eurTrading : Int
  otherTrading : Int
  eurReserves2009 : Int
  eurReserves2016 : Int

/-- C19 (EMPIRICAL, Draghi 2019): the euro is the second most traded currency. -/
def SecondMostTraded (s : Shares) : Prop := s.usdTrading > s.eurTrading /\ s.eurTrading > s.otherTrading

/-- E18 (EMPIRICAL, IMF COFER as cited by the blog): the euro's reserve share fell 2009-2016. -/
def ReserveShareFell (s : Shares) : Prop := s.eurReserves2016 < s.eurReserves2009

def falling : Shares :=
  { usdTrading := 880, eurTrading := 320, otherTrading := 220, eurReserves2009 := 280,
    eurReserves2016 := 190 }

def steady : Shares :=
  { usdTrading := 880, eurTrading := 320, otherTrading := 220, eurReserves2009 := 280,
    eurReserves2016 := 280 }

/-- A0099 (CONSISTENT) Both data hold together; and (INVALID either way) the trading rank does
    not decide the reserve share: with the same rank, the share falls in one model and not in
    the other. -/
theorem joint_model :
    SecondMostTraded falling /\ ReserveShareFell falling /\
      SecondMostTraded steady /\ Not (ReserveShareFell steady) := by
  unfold SecondMostTraded ReserveShareFell falling steady
  decide

/-- C19 P2, two notions (THEORETICAL, Draghi 2019): policy independence (formal control of the
    instruments) and sovereignty (control of outcomes), on an ordinal scale. -/
structure Choice where
  independence : Int
  sovereignty : Int

/-- An illustrative pair: outside the union more independence, less control of outcomes. -/
def inside : Choice := { independence := 0, sovereignty := 1 }
def outside : Choice := { independence := 1, sovereignty := 0 }

/-- The inference C19 P2 denies: more independence gives more sovereignty. -/
def IndependenceGivesSovereignty (xs : List Choice) : Prop :=
  forall x y, List.Mem x xs -> List.Mem y xs ->
    x.independence > y.independence -> x.sovereignty > y.sovereignty

/-- A0099 (INVALID) C19 P2's "not necessarily": one model refutes the inference. Whether exit
    would in fact lower control of outcomes is the empirical premise, not decided here. -/
theorem independence_not_sovereignty : Not (IndependenceGivesSovereignty [inside, outside]) := by
  intro h
  have h1 := h outside inside (List.Mem.tail _ (List.Mem.head _)) (List.Mem.head _) (by decide)
  unfold outside inside at h1
  contradiction

end Economics.Euro.Reserves
