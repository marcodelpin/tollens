/-
  NEGATIVE CONTROL for A0060 (was K33) - Genealogy of morals and the genetic fallacy

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): "not valid" from the origin alone, and from "unjustified"; genealogy_invalid and debunked_may_be_valid are countermodels, same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Classics.Nietzsche

/-! ### A0060 - Genealogy and the genetic fallacy

  `V`: values (moral precepts). `from_M v`: v originated from the motive M (in the Genealogy,
  for instance, the ressentiment of the weak, First Essay, par. 10); `valid v`: v is valid
  (has the worth or authority it claims). The step "v originated from M, therefore v is not
  valid" is the one Nietzsche finds in "the more subtle" of the earlier historians of morality:
  "they think that just by so doing they have criticised the morality itself" (Gay Science 345).
  For beliefs and their truth it is called the genetic fallacy: "to falsely suppose that there is
  a general entailment from a belief's origin to its truth-value" (Srinivasan 2019, Sec. 1, on
  Xenophanes' account of the Greek gods). No text read here gives the step to the Genealogy. -/

/-- A0060 (INVALID) From origin to invalidity, with no further premise. Countermodel: one value,
    which originated from M and is valid. Nietzsche himself, Gay Science 345: "A morality
    could even have grown out of an error: but with this knowledge the problem of its worth
    would not even be touched." -/
theorem genealogy_invalid :
    (fun (_ : Unit) => True) () /\ Not (Not ((fun (_ : Unit) => True) ())) :=
  And.intro trivial (fun h => h trivial)

/-- A0060 (VALID with the bridge) With `origin_defeats_validity` (whatever originates from M is not
    valid) the step is valid; the bridge then carries all the weight, and Gay Science 345
    denies it for at least one kind of origin (error). -/
theorem genealogy_valid_with_bridge {V : Type} (from_M valid : V -> Prop)
    (origin_defeats_validity : forall v, from_M v -> Not (valid v)) (v : V) (origin : from_M v) :
    Not (valid v) :=
  origin_defeats_validity v origin

/-- A0060 (VALID, Leiter's reading) Leiter (2002, pp. 177-178): the origin of a morality "has a
    special evidential status as to the effects (or causal powers) of that morality, for
    example, as to whether morality obstructs or promotes human flourishing". Two premises:
    `origin_reveals_effects` (what originates from M has harmful effects, e.g. it obstructs
    the flourishing of the highest types) and `harm_defeats_value` (a value with those
    effects lacks the worth it claims, by Nietzsche's own standard of evaluation). The
    origin is then evidence, not a ground. -/
theorem genealogy_valid_via_effects {V : Type} (from_M harmful valid : V -> Prop)
    (origin_reveals_effects : forall v, from_M v -> harmful v)
    (harm_defeats_value : forall v, harmful v -> Not (valid v)) (v : V) (origin : from_M v) :
    Not (valid v) :=
  harm_defeats_value v (origin_reveals_effects v origin)

/-- A0060 (VALID, the epistemic reading) Kail (2011), as reported by Srinivasan (2019, Sec. 5): the
    origin "calls into question" the beliefs' ability to track moral reality. Premise
    `origin_not_truth_tracking` (beliefs from M are formed by a process insensitive to their
    truth) and `tracking_needed` (a belief so formed is not justified). Conclusion: belief in
    v is not JUSTIFIED, which is weaker than "v is not valid". -/
theorem genealogy_epistemic {V : Type} (from_M tracks justified : V -> Prop)
    (origin_not_truth_tracking : forall v, from_M v -> Not (tracks v))
    (tracking_needed : forall v, justified v -> tracks v) (v : V) (origin : from_M v) :
    Not (justified v) :=
  fun hj => origin_not_truth_tracking v origin (tracking_needed v hj)

/-- A0060 (INVALID) From "belief in v is unjustified" to "v is not valid". Countermodel: one value,
    unjustified and valid. Srinivasan (2019, Sec. 1), on Xenophanes: his genealogy of Greek
    theology "does not entail" that the theology is false. -/
theorem debunked_may_be_valid :
    Not ((fun (_ : Unit) => False) ()) /\ Not (Not ((fun (_ : Unit) => True) ())) :=
  And.intro (fun h => h) (fun h => h trivial)

theorem genealogy_valid_with_bridge_twin {V : Type} (from_M valid : V -> Prop)
    (origin_defeats_validity : forall v, from_M v -> Not (valid v)) (v : V) (origin : from_M v) :
    Not (valid v) := by
  first | assumption | trivial | grind | solve_by_elim [genealogy_valid_with_bridge] | (apply genealogy_valid_with_bridge <;> assumption)

-- CONTROL A0060.1 genealogy_valid_with_bridge: drop premise "origin_defeats_validity" (genealogy_invalid is a countermodel)
theorem genealogy_control {V : Type} (from_M valid : V -> Prop) (v : V) (origin : from_M v) :
    Not (valid v) := by
  first | assumption | trivial | grind | solve_by_elim [genealogy_valid_with_bridge] | (apply genealogy_valid_with_bridge <;> assumption)

-- CONTROL A0060.2 "not valid" from the premises of genealogy_epistemic (debunked_may_be_valid is a countermodel)
theorem debunked_control {V : Type} (from_M tracks justified valid : V -> Prop)
    (origin_not_truth_tracking : forall v, from_M v -> Not (tracks v))
    (tracking_needed : forall v, justified v -> tracks v) (v : V) (origin : from_M v) :
    Not (valid v) := by
  first | assumption | trivial | grind | solve_by_elim [genealogy_valid_with_bridge] | (apply genealogy_valid_with_bridge <;> assumption)

end Classics.Nietzsche
