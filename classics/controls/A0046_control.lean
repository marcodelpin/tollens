/-
  NEGATIVE CONTROL for A0046 (was K19) - Voltaire and Hume against Leibniz: much evil, so not the best possible world

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the positive form of the invalid step, and the valid form and the inconsistency without one premise each; each has a countermodel or model in the file, same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Greater

/-- Classical form: x is maximal, nothing is greater than x. -/
def Maximal {U : Type} (G : U -> U -> Prop) (x : U) : Prop := forall y, Not (G y x)

end Core.Greater

namespace Classics.Evil

/-! ### Vocabulary shared by A0043-A0046

  `W`: possible worlds. A world is "the whole succession and the whole agglomeration of all
  existent things" (Theodicy 8), so one world is actual. `better v w`: v is better than w.
  `actual`: the actual world. `Creates w`: God creates (actualizes) w. `CanCreate w`: it is
  within God's power to create w. `Evil w`: w contains evil. The divine attributes are
  propositions (`Omnipotent`, `Omniscient`, `WhollyGood`) whose content is given only by the
  premises that mention them: nothing about power, knowledge or goodness is built in. -/

/-- A best world: no possible world is better ("the best (optimum) among all possible worlds",
    Theodicy 8). Several worlds may be best in this sense; uniqueness is a separate matter.
    A maximal element in the classical form of Proofs/Core/Greater.lean (`Maximal`). -/
def Best {W : Type} (better : W -> W -> Prop) (w : W) : Prop := Core.Greater.Maximal better w

/-! ### A0043 - Leibniz: the actual world is the best of all possible worlds -/

/-- A0043 (VALID) "This supreme wisdom, united to a goodness that is no less infinite, cannot but
    have chosen the best" (Theodicy 8); "the actual existence of the best that wisdom makes
    known to God is due to this, that His goodness makes Him choose it, and His power makes Him
    produce it" (Monadology 55). Premises: `god` (God is omnipotent, omniscient and wholly
    good); `creates_best` (such a being creates every best world: power to produce it, wisdom to
    know it, goodness to choose it); `one_actual` ("only one of them can be actual",
    Monadology 53: whatever God creates is the actual world); `best_exists` (there is a best
    possible world). Conclusion: the actual world is a best possible world. -/
theorem leibniz_actual_is_best {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual)
    (best_exists : exists b, Best better b) :
    Best better actual := by
  cases best_exists with
  | intro b hb =>
    have h : b = actual := one_actual b (creates_best god b hb)
    rw [h] at hb
    exact hb

/-! ### A0046 - Voltaire and Hume: "so much evil, so not the best"

  Voltaire, Poem on the Lisbon Disaster: "Think ye this universe had been the worse / Without
  this hellish gulf in Portugal?"; Candide, ch. 6: "If this is the best of possible worlds,
  what then are the others?". Hume, Dialogues X: "Epicurus's old questions are yet unanswered.
  Is he willing to prevent evil, but not able? then is he impotent. Is he able, but not
  willing? then is he malevolent. Is he both able and willing? whence then is evil?".
  `LessEvil v w`: v contains less evil than w; `SameGoods v w`: v and w are equal in the other
  goods. -/

/-- A0046 (INVALID) "The actual world contains (much) evil" does not give "a better world is
    possible". Countermodel, Leibniz's reply (Theodicy 9-10): two worlds, the actual one
    (`true`) with evil, and one without evil (`false`) that is worse, because "these same worlds
    again would be very inferior to ours in goodness". The premise holds and the conclusion
    fails. -/
theorem voltaire_step_invalid :
    (fun w : Bool => w = true) true /\
    Not (exists v : Bool, (fun v w : Bool => v = true /\ w = false) v true) := by
  refine And.intro rfl ?_
  intro h
  cases h with
  | intro v hv => exact Bool.noConfusion hv.2

/-- A0046 (VALID) The step holds with a comparison premise: `comparison` (some possible world has
    less evil than the actual one and the same other goods) and `less_evil_better` (a world
    with less evil and the same other goods is better). The premise "much evil" itself carries
    no weight: only the comparison does. -/
theorem voltaire_valid_with_comparison {W : Type} (better LessEvil SameGoods : W -> W -> Prop)
    (actual : W)
    (comparison : exists v, LessEvil v actual /\ SameGoods v actual)
    (less_evil_better : forall v w, LessEvil v w -> SameGoods v w -> better v w) :
    exists v, better v actual := by
  cases comparison with
  | intro v hv => exact Exists.intro v (less_evil_better v actual hv.1 hv.2)

/-- A0046, `comparison` decisive (countermodel) Leibniz's world: the alternative (`false`) has less
    evil but fewer goods (Theodicy 10), so no world has less evil and the same goods;
    `less_evil_better` holds, and no world is better than the actual one. -/
theorem voltaire_needs_comparison :
    (forall v w : Bool, (v = false /\ w = true) -> v = w ->
      (fun v w : Bool => v = true /\ w = false) v w) /\
    Not (exists v : Bool, (fun v w : Bool => v = true /\ w = false) v true) := by
  refine And.intro ?_ ?_
  . intro v w h e
    rw [h.1, h.2] at e
    exact Bool.noConfusion e
  . intro h
    cases h with
    | intro v hv => exact Bool.noConfusion hv.2

/-- A0046, `less_evil_better` decisive (countermodel) A world with less evil and the same other
    goods exists, but in this ordering nothing is better than anything (evil does not count in
    the comparison). `comparison` holds; no world is better than the actual one. -/
theorem voltaire_needs_less_evil_better :
    (exists v : Bool, (v = false /\ true = true) /\ True) /\
    Not (exists v : Bool, (fun _ _ : Bool => False) v true) := by
  refine And.intro (Exists.intro false (And.intro (And.intro rfl rfl) trivial)) ?_
  intro h
  cases h with
  | intro _ hv => exact hv

/-- A0046 vs A0043 (INCONSISTENT) Leibniz's premises of A0043 and Voltaire's comparison premises
    cannot all hold: A0043 makes the actual world a best world, the comparison gives a better
    one. Logic does not say which premise to give up: Leibniz denies `comparison` (Theodicy 9:
    "I deny that then it would have been better"), the critic denies a premise of A0043. -/
theorem leibniz_voltaire_inconsistent {W : Type} (better LessEvil SameGoods : W -> W -> Prop)
    (Creates : W -> Prop) (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual)
    (best_exists : exists b, Best better b)
    (comparison : exists v, LessEvil v actual /\ SameGoods v actual)
    (less_evil_better : forall v w, LessEvil v w -> SameGoods v w -> better v w) : False := by
  have hbest : Best better actual :=
    leibniz_actual_is_best better Creates actual Omnipotent Omniscient WhollyGood god
      creates_best one_actual best_exists
  cases voltaire_valid_with_comparison better LessEvil SameGoods actual comparison
      less_evil_better with
  | intro v hv => exact hbest v hv

theorem voltaire_valid_with_comparison_twin {W : Type} (better LessEvil SameGoods : W -> W -> Prop)
    (actual : W)
    (comparison : exists v, LessEvil v actual /\ SameGoods v actual)
    (less_evil_better : forall v w, LessEvil v w -> SameGoods v w -> better v w) :
    exists v, better v actual := by
  first | assumption | trivial | grind | solve_by_elim [voltaire_valid_with_comparison] | (apply voltaire_valid_with_comparison <;> assumption)

theorem leibniz_voltaire_inconsistent_twin {W : Type} (better LessEvil SameGoods : W -> W -> Prop)
    (Creates : W -> Prop) (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual)
    (best_exists : exists b, Best better b)
    (comparison : exists v, LessEvil v actual /\ SameGoods v actual)
    (less_evil_better : forall v w, LessEvil v w -> SameGoods v w -> better v w) : False := by
  first | assumption | trivial | grind | solve_by_elim [leibniz_voltaire_inconsistent] | (apply leibniz_voltaire_inconsistent <;> assumption)

-- CONTROL A0046.1 the positive form of the invalid step: from "the actual world contains evil" to "a better world is possible" (voltaire_step_invalid is a countermodel)
theorem voltaire_control_step {W : Type} (better : W -> W -> Prop) (Evil : W -> Prop) (actual : W)
    (much_evil : Evil actual) :
    exists v, better v actual := by
  first | assumption | trivial | grind | solve_by_elim [voltaire_valid_with_comparison] | (apply voltaire_valid_with_comparison <;> assumption)

-- CONTROL A0046.2 voltaire_valid_with_comparison: drop premise "comparison" (voltaire_needs_comparison is a countermodel)
theorem voltaire_control_comparison {W : Type} (better LessEvil SameGoods : W -> W -> Prop)
    (actual : W)
    (less_evil_better : forall v w, LessEvil v w -> SameGoods v w -> better v w) :
    exists v, better v actual := by
  first | assumption | trivial | grind | solve_by_elim [voltaire_valid_with_comparison] | (apply voltaire_valid_with_comparison <;> assumption)

-- CONTROL A0046.3 voltaire_valid_with_comparison: drop premise "less_evil_better" (voltaire_needs_less_evil_better is a countermodel)
theorem voltaire_control_less_evil_better {W : Type} (better LessEvil SameGoods : W -> W -> Prop)
    (actual : W)
    (comparison : exists v, LessEvil v actual /\ SameGoods v actual)
     :
    exists v, better v actual := by
  first | assumption | trivial | grind | solve_by_elim [voltaire_valid_with_comparison] | (apply voltaire_valid_with_comparison <;> assumption)

-- CONTROL A0046.4 leibniz_voltaire_inconsistent: drop premise "comparison" (the one-world model of leibniz_premises_consistent, A0043, with no world having less evil, is a model)
theorem leibniz_voltaire_control_comparison {W : Type} (better LessEvil SameGoods : W -> W -> Prop)
    (Creates : W -> Prop) (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual)
    (best_exists : exists b, Best better b)
    (less_evil_better : forall v w, LessEvil v w -> SameGoods v w -> better v w) : False := by
  first | assumption | trivial | grind | solve_by_elim [leibniz_voltaire_inconsistent] | (apply leibniz_voltaire_inconsistent <;> assumption)

end Classics.Evil
