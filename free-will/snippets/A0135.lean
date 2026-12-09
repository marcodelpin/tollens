/-
  A0135 - the conditional analysis of ability and Lehrer's objection
  Verdict: CONSISTENT (the conditional model; the analysis without Lehrer's premise); INCONSISTENT
  (Lehrer's objection)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/FreeWill/Consequence.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean free-will/snippets/A0135.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms FreeWill.Conditional.FW6_conditional_model
#print axioms FreeWill.Conditional.FW6_lehrer_objection
#print axioms FreeWill.Conditional.FW6_analysis_model
