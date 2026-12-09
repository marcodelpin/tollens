/-
  NEGATIVE CONTROL for A0098 (was X12) - E17 against C16: the single market in a recession

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed, or the
  positive form of a countermodel, or an added premise a model violates.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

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

theorem e17_step_twin (share d0 d1 : Int) (share_pos : 0 < share) (cut : d1 < d0) :
    exportsTo share d1 < exportsTo share d0 := by
  unfold exportsTo
  apply Int.mul_lt_mul_of_pos_left <;> assumption

-- CONTROL A0098.1 e17_step: drop the premise that partners cut domestic demand
theorem e17_step_control (share d0 d1 : Int) (share_pos : 0 < share) :
    exportsTo share d1 < exportsTo share d0 := by
  unfold exportsTo
  apply Int.mul_lt_mul_of_pos_left <;> assumption

-- CONTROL A0098.2 the level gain rules out a fall in intra-EU exports (the two claims contradict)
theorem level_excludes_fall_control (b a : Area) (h : LevelGain a) : Not (IntraFalls b a) := by
  unfold LevelGain IntraFalls at *
  omega

-- CONTROL A0098.3 joint_model: add a premise the model violates (intra-EU exports did not fall)
theorem joint_model_control : Not (IntraFalls beforeShock afterShock) := by
  unfold IntraFalls beforeShock afterShock
  decide

end Economics.Euro.SingleMarket
