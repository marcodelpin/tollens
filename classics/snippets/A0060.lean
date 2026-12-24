/-
  A0060 (was K33) - Genealogy of morals and the genetic fallacy
  Verdict: INVALID: from "the value originated from motive M" to "the value is not valid" (countermodel; Gay Science 345); VALID with a bridge premise linking origin to validity, directly or through effects (Leiter's reading); VALID to "the belief is unjustified" with a truth-tracking premise (Kail's reading), and INVALID from there to "the value is not valid"
  Interpretive caveat: most of Nietzsche is not written as premise-conclusion arguments; this is one reconstruction from the secondary literature, an interpretive choice, and other readings exist. Whether the Genealogy argues from origin to invalidity at all is contested (Geuss, Srinivasan).

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Nietzsche.lean of the repository (same statements, same proofs);
  they use no definition from Proofs/Core/.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0060.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Classics.Nietzsche

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Nietzsche.genealogy_invalid
#print axioms Classics.Nietzsche.genealogy_valid_with_bridge
#print axioms Classics.Nietzsche.genealogy_valid_via_effects
#print axioms Classics.Nietzsche.genealogy_epistemic
#print axioms Classics.Nietzsche.debunked_may_be_valid
