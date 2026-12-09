/-
  A0047 (was K20) - Paley, Natural Theology ch. 1-3: the watch and the works of nature, as a deduction
  Verdict: VALID: "whatever shows adaptation of parts to an end has a designer" and "nature shows it" give "nature has a designer"; the universal premise is the contested one and is decisive (countermodel: the watch designed, the eye not)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Paley.lean of the repository (same statements, same proofs);
  they use no definition from Proofs/Core/.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0047.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Classics.Paley

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Paley.paley_deductive_valid
#print axioms Classics.Paley.paley_needs_design_principle
#print axioms Classics.Paley.paley_needs_nature_adapted
