/-
  NEGATIVE CONTROL for A0149 - Hume's step from facts to an ought, without and with the bridge premise

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with a premise removed or replaced.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

theorem IO1_with_bridge_twin {Act : Type} (God : Prop) (Observed Ought : Act -> Prop) (a : Act)
    (being : God)
    (observation : Observed a)
    (bridge : God -> forall x, Observed x -> Ought x) :
    Ought a := by
  have bridge : God -> forall x, Observed x -> Ought x := by assumption
  exact bridge being a observation

-- CONTROL A0149.1 IO1_with_bridge: the bridge premise removed; IO1_facts_alone_countermodel satisfies every other premise and falsifies the conclusion
theorem IO1_with_bridge_control {Act : Type} (God : Prop) (Observed Ought : Act -> Prop) (a : Act)
    (being : God)
    (observation : Observed a)
    :
    Ought a := by
  have bridge : God -> forall x, Observed x -> Ought x := by assumption
  exact bridge being a observation

end IsOught.Hume
