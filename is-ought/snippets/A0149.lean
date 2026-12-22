/-
  A0149 - Hume's step from facts to an ought, without and with the bridge premise
  Verdict: INVALID (from the facts alone); VALID (with the bridge premise named)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/IsOught/Hume.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean is-ought/snippets/A0149.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace IsOught.Hume

/-- An act is given to be judged; one act is enough for the countermodel. -/
inductive OneAct where
  | act

/-- A0149 (INVALID) The step Hume describes, from facts alone: God exists and the act has the observed
    feature, in both cases; in the first case the act ought to be done, in the second it is not the
    case that it ought to be done. The same facts go with either answer. -/
theorem IO1_facts_alone_countermodel :
    exists (God : Prop) (Observed Ought OtherOught : OneAct -> Prop),
      (God /\ Observed OneAct.act /\ Ought OneAct.act) /\
      (God /\ Observed OneAct.act /\ Not (OtherOught OneAct.act)) :=
  Exists.intro True (Exists.intro (fun _ => True) (Exists.intro (fun _ => True)
    (Exists.intro (fun _ => False)
      (And.intro (And.intro trivial (And.intro trivial trivial))
        (And.intro trivial (And.intro trivial (fun h => h)))))))

-- IO1_with_bridge (VALID). One line per hypothesis, what it means:
--   being [fact, stipulated]: a God exists (a premise of the systems Hume describes, T 3.1.1.27, F0178; not asserted here)
--   observation [fact, stipulated]: the act has the observed feature (one of the "observations concerning human affairs", T 3.1.1.27, F0178)
--   bridge [moral premise]: RECONSTRUCTED: if a God exists, every act with that feature ought to be done
/-- A0149 (VALID) The same step with the bridge premise named. -/
theorem IO1_with_bridge {Act : Type} (God : Prop) (Observed Ought : Act -> Prop) (a : Act)
    (being : God)
    (observation : Observed a)
    (bridge : God -> forall x, Observed x -> Ought x) :
    Ought a := by
  have bridge : God -> forall x, Observed x -> Ought x := by assumption
  exact bridge being a observation

/-- A0149 (CONSISTENT) Witness: the three premises of IO1_with_bridge hold together. -/
theorem IO1_bridge_model :
    exists (God : Prop) (Observed Ought : OneAct -> Prop),
      God /\ Observed OneAct.act /\ (God -> forall x, Observed x -> Ought x) :=
  Exists.intro True (Exists.intro (fun _ => True) (Exists.intro (fun _ => True)
    (And.intro trivial (And.intro trivial (fun _ _ _ => trivial)))))

end IsOught.Hume

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms IsOught.Hume.IO1_facts_alone_countermodel
#print axioms IsOught.Hume.IO1_with_bridge
#print axioms IsOught.Hume.IO1_bridge_model
