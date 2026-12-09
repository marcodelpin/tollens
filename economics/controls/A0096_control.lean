/-
  NEGATIVE CONTROL for A0096 (was X10) - E10 against C10: real wages after a devaluation

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed, or the
  positive form of a countermodel, or an added premise a model violates.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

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

theorem c10_reading_twin (p : Path) (flat_reference : 0 <= p.counterfactual)
    (fall : p.actual < 0) : BelowCounterfactual p := by
  unfold BelowCounterfactual gap
  omega

-- CONTROL A0096.1 c10_reading: drop the premise on the reference path
theorem c10_reading_control (p : Path) (fall : p.actual < 0) : BelowCounterfactual p := by
  unfold BelowCounterfactual gap
  omega

-- CONTROL A0096.2 one_for_one_cut_refuted: the positive form (1992 was a one-for-one cut)
theorem one_for_one_cut_control : OneForOneCut [italy1992] := by
  intro e he
  cases he with
  | head => unfold italy1992; decide
  | tail _ h => cases h

-- CONTROL A0096.3 observed_does_not_decide: the positive form (same observed change, same gap sign)
theorem observed_decides_control (p q : Path) (same : p.actual = q.actual)
    (h : BelowCounterfactual p) : BelowCounterfactual q := by
  unfold BelowCounterfactual gap at *
  omega

end Economics.Euro.RealWages
