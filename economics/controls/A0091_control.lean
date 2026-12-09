/-
  NEGATIVE CONTROL for A0091 (was X5) - E9 against C9: exchange-rate pass-through

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed, or the
  positive form of a countermodel, or an added premise a model violates.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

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

theorem e9_with_invariance_twin (pt : Regime -> Int) (partial_hist : pt .historical < 100)
    (invariance : pt .exit = pt .historical) : pt .exit < 100 := by
  omega

-- CONTROL A0091.1 e9_with_invariance: drop the invariance premise
theorem e9_with_invariance_control (pt : Regime -> Int) (partial_hist : pt .historical < 100) :
    pt .exit < 100 := by
  omega

-- CONTROL A0091.2 one_for_one_refuted: the positive form (the 1992 episode is one-for-one)
theorem one_for_one_control : OneForOne [italy1992] := by
  intro e he
  cases he with
  | head => unfold italy1992; decide
  | tail _ h => cases h

end Economics.Euro.PassThrough
