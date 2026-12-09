/-
  A0095 (was X9) - E8 against C8: what "sustainable" means
  Verdict: VALID each reading under its premise; CONSISTENT (joint model: two senses of
  "sustainable"); INVALID without the unmoved-imbalance premise

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Economics/Euro.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean economics/snippets/A0095.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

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

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Economics.Euro.Backstop.c8_reading
#print axioms Economics.Euro.Backstop.e8_reading
#print axioms Economics.Euro.Backstop.joint_model
#print axioms Economics.Euro.Backstop.moved_countermodel
