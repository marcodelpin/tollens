/-
  NEGATIVE CONTROL for A0094 (was X8) - E6 against C6: who adjusts

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed, or the
  positive form of a countermodel, or an added premise a model violates.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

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

theorem periphery_needs_core_twin (before after : Balances) (closed0 : Closed before)
    (closed1 : Closed after) (core_unchanged : after.core = before.core) :
    after.periphery = before.periphery := by
  unfold Closed at closed0 closed1
  omega

-- CONTROL A0094.1 periphery_needs_core: drop "the area is closed after the adjustment"
theorem periphery_needs_core_control (before after : Balances) (closed0 : Closed before)
    (core_unchanged : after.core = before.core) :
    after.periphery = before.periphery := by
  unfold Closed at closed0
  omega

-- CONTROL A0094.2 scoreboard_asymmetry: claim the core at +5% is flagged under 6 and 4
theorem scoreboard_control : flagged 60 40 50 = true := by
  decide

end Economics.Euro.Symmetry
