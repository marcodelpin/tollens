/-
  NEGATIVE CONTROL for A0135 - the conditional analysis of ability and Lehrer's objection

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the positive form of a countermodel. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace FreeWill.Conditional

/-- A0135 (CONSISTENT) The conditional analysis (Moore 1912, Ayer 1954): "could have done otherwise"
    read as "would have done otherwise if they had chosen otherwise". In this model the agent's
    actual choice and act are fixed (the actual world is the only one with the actual past and laws),
    the agent does not raise a hand, and in the closest world where the agent chooses to raise it the
    agent raises it: able, on the analysis, while determinism holds. -/
theorem FW6_conditional_model :
    let past : Bool -> Prop := fun w => w = false
    let raises : Bool -> Prop := fun w => w = true
    let choosesRaise : Bool -> Prop := fun w => w = true
    let closestChoice : Bool := true
    (forall w, past w -> Not (raises w)) /\ Not (raises false) /\
      choosesRaise closestChoice /\ raises closestChoice := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro w hp hr
    exact Bool.noConfusion (hp.symm.trans hr)
  . exact Bool.noConfusion
  . exact rfl
  . exact rfl

/-- A0135 (INCONSISTENT) Lehrer's objection (1968): the analysis (able to raise exactly when the
    conditional holds), the conditional (had the agent chosen to raise, the agent would have), the
    premise that one is able to do only what one is able to choose, and an agent who cannot choose
    to raise (Lehrer's example: a pathological aversion) cannot all hold. -/
theorem FW6_lehrer_objection (able ableToChoose conditional : Prop)
    -- [definition, Moore 1912 F0164] the conditional analysis: able to raise exactly when the conditional holds
    (analysis : able <-> conditional)
    -- [fact of the case, Lehrer 1968 F0166] had the agent chosen to raise, the agent would have raised
    (holds : conditional)
    -- [premise, Lehrer 1968 F0166] one is able to do only what one is able to choose
    (needsChoice : able -> ableToChoose)
    -- [fact of the case, Lehrer 1968 F0166] the agent is not able to choose to raise
    (cannotChoose : Not ableToChoose) :
    False :=
  cannotChoose (needsChoice (analysis.mpr holds))

/-- A0135 (CONSISTENT) The compatibilist's side of Lehrer's case: without the premise "one is
    able to do only what one is able to choose", the analysis, the conditional and "the agent cannot
    choose to raise" hold together (the analysis then counts the agent as able). -/
theorem FW6_analysis_model :
    let able := True
    let ableToChoose := False
    let conditional := True
    (able <-> conditional) /\ conditional /\ Not ableToChoose /\ able :=
  And.intro (Iff.intro (fun h => h) (fun h => h)) (And.intro trivial (And.intro (fun h => h) trivial))

end FreeWill.Conditional

namespace FreeWill.Conditional

theorem FW6_lehrer_objection_twin (able ableToChoose conditional : Prop)
    (analysis : able <-> conditional)
    (holds : conditional)
    (needsChoice : able -> ableToChoose)
    (cannotChoose : Not ableToChoose) :
    False := by
  have needsChoice : able -> ableToChoose := by assumption
  exact cannotChoose (needsChoice (analysis.mpr holds))

-- CONTROL A0135.1 FW6_lehrer_objection: "one is able to do only what one is able to choose" removed; FW6_analysis_model satisfies the other premises
theorem FW6_lehrer_objection_control (able ableToChoose conditional : Prop)
    (analysis : able <-> conditional)
    (holds : conditional)
    (cannotChoose : Not ableToChoose) :
    False := by
  have needsChoice : able -> ableToChoose := by assumption
  exact cannotChoose (needsChoice (analysis.mpr holds))

-- CONTROL A0135.2 FW6_conditional_model: the positive form, "the agent actually raises a hand", claimed against the model FW6_conditional_model
theorem FW6_actually_raises_control : (fun w : Bool => w = true) false := by
  exact rfl

end FreeWill.Conditional
