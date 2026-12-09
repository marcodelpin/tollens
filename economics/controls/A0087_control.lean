/-
  NEGATIVE CONTROL for A0087 (was X1) - E7 against C7: the debt ratio after a spending cut

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed, or the
  positive form of a countermodel, or an added premise a model violates.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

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

theorem debt_ratio_threshold_twin (D Y g m : Int) (model : Meaningful D Y g m) :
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

theorem c7_reading_twin (D Y g m : Int) (model : Meaningful D Y g m)
    (nonpositive_multiplier : m <= 0) :
    Not (RatioRises D Y (debtAfter D g) (gdpAfter Y g m)) := by
  rw [debt_ratio_threshold D Y g m model]
  have hD : 0 <= D := by unfold Meaningful at model; omega
  have h := Int.mul_le_mul_of_nonneg_left nonpositive_multiplier hD
  have hY : 0 < Y := by unfold Meaningful at model; omega
  rw [Int.mul_zero] at h
  omega

-- CONTROL A0087.1 debt_ratio_threshold: drop "the cut is positive" (0 < g) from the hypothesis
def MeaningfulNoCut (D Y g m : Int) : Prop := 0 < D /\ 0 < Y /\ m * g < 100 * Y

theorem debt_ratio_threshold_control (D Y g m : Int) (model : MeaningfulNoCut D Y g m) :
    RatioRises D Y (debtAfter D g) (gdpAfter Y g m) <-> D * m > 100 * Y := by
  have hg : 0 < g := by unfold MeaningfulNoCut at model; omega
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

-- CONTROL A0087.2 c7_reading: drop "the multiplier is zero or negative"
theorem c7_reading_control (D Y g m : Int) (model : Meaningful D Y g m) :
    Not (RatioRises D Y (debtAfter D g) (gdpAfter Y g m)) := by
  rw [debt_ratio_threshold D Y g m model]
  have hD : 0 <= D := by unfold Meaningful at model; omega
  have hY : 0 < Y := by unfold Meaningful at model; omega
  omega

-- CONTROL A0087.3 state_dependent_model: claim that with multiplier 0 the ratio also rises
theorem state_dependent_control :
    RatioRises 6 5 (debtAfter 6 1) (gdpAfter 5 1 0) := by
  unfold RatioRises debtAfter gdpAfter
  decide

end Economics.Euro.DebtRatio
