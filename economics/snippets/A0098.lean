/-
  A0098 (was X12) - E17 against C16: the single market in a recession
  Verdict: VALID E17's step with the demand cut and a fixed positive import share; INVALID without it; CONSISTENT (level gain and
  falling intra-EU exports)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Economics/Euro.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean economics/snippets/A0098.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Economics.Euro.SingleMarket

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Economics.Euro.SingleMarket.e17_step
#print axioms Economics.Euro.SingleMarket.expansion_countermodel
#print axioms Economics.Euro.SingleMarket.joint_model
