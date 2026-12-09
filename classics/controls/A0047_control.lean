/-
  NEGATIVE CONTROL for A0047 (was K20) - Paley, Natural Theology ch. 1-3: the watch and the works of nature, as a deduction

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the same statement with each premise removed in turn (paley_needs_design_principle: only the watch is given as designed; paley_needs_nature_adapted), same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Classics.Paley

/-! ### Vocabulary shared by A0047-A0049

  `U`: things (artifacts, organs, animals, the world). `Adapted x`: x shows "adaptation of the
  means to the end" (Paley, ch. 1, VIII): its parts are "framed and put together for a
  purpose". `HasDesigner x`: x had "an artificer or artificers, who formed it for the purpose
  which we find it actually to answer" (ch. 1). `nature`: a work of nature (the eye, an animal,
  the world). In A0049 `Designs a x` (agent a designed x) replaces `HasDesigner`, so that designers
  can be counted. No property of adaptation, design or designers is built in: each comes from a
  named premise. -/

/-! ### A0047 - Paley as a deduction -/

/-- A0047 (VALID) Paley, ch. 1: when we inspect the watch, "the inference, we think, is
    inevitable; that the watch must have had a maker"; ch. 2: "contrivance must have had a
    contriver; design, a designer"; ch. 3: "every indication of contrivance, every manifestation
    of design, which existed in the watch, exists in the works of nature". Read as a deduction
    (SEP, Teleological Arguments, Sec. 2.2, Schema 2). Premises: `design_principle` (whatever
    shows adaptation of parts to an end has a designer); `nature_adapted` (a work of nature
    shows it). Conclusion: that work of nature has a designer. -/
theorem paley_deductive_valid {U : Type} (Adapted HasDesigner : U -> Prop) (nature : U)
    (design_principle : forall x, Adapted x -> HasDesigner x)
    (nature_adapted : Adapted nature) :
    HasDesigner nature :=
  design_principle nature nature_adapted

/-- A0047, `design_principle` decisive (countermodel) Two things: the watch (`true`) and the eye
    (`false`). Both are adapted; the watch has a designer, the eye does not (the reading of
    Darwin, ch. 6, where the eye is formed by natural selection). The observation of the watch
    ("the watch is adapted and has a designer") and "the eye is adapted" hold; "the eye has a
    designer" fails. So what carries the conclusion from the watch to nature is the universal
    premise, not the example. -/
theorem paley_needs_design_principle :
    (fun _ : Bool => True) true /\ (fun x : Bool => x = true) true /\
    (fun _ : Bool => True) false /\
    Not ((fun x : Bool => x = true) false) := by
  refine And.intro trivial (And.intro rfl (And.intro trivial ?_))
  intro h
  exact Bool.noConfusion h

/-- A0047, `nature_adapted` decisive (countermodel) The adapted things are exactly the things with
    a designer (`true`), so `design_principle` holds; the work of nature (`false`) is not
    adapted, and it has no designer. -/
theorem paley_needs_nature_adapted :
    (forall x : Bool, (fun x : Bool => x = true) x -> (fun x : Bool => x = true) x) /\
    Not ((fun x : Bool => x = true) false) :=
  And.intro (fun _ h => h) (fun h => Bool.noConfusion h)

theorem paley_deductive_valid_twin {U : Type} (Adapted HasDesigner : U -> Prop) (nature : U)
    (design_principle : forall x, Adapted x -> HasDesigner x)
    (nature_adapted : Adapted nature) :
    HasDesigner nature := by
  first | assumption | trivial | grind | solve_by_elim [paley_deductive_valid] | (apply paley_deductive_valid <;> assumption)

-- CONTROL A0047.1 paley_deductive_valid: drop premise "design_principle", keep the watch (paley_needs_design_principle is a countermodel)
theorem paley_control_design_principle {U : Type} (Adapted HasDesigner : U -> Prop) (nature : U)
    (nature_adapted : Adapted nature)
    (watch : U)
    (watch_adapted : Adapted watch)
    (watch_designed : HasDesigner watch) :
    HasDesigner nature := by
  first | assumption | trivial | grind | solve_by_elim [paley_deductive_valid] | (apply paley_deductive_valid <;> assumption)

-- CONTROL A0047.2 paley_deductive_valid: drop premise "nature_adapted" (paley_needs_nature_adapted is a countermodel)
theorem paley_control_nature_adapted {U : Type} (Adapted HasDesigner : U -> Prop) (nature : U)
    (design_principle : forall x, Adapted x -> HasDesigner x) :
    HasDesigner nature := by
  first | assumption | trivial | grind | solve_by_elim [paley_deductive_valid] | (apply paley_deductive_valid <;> assumption)

end Classics.Paley
