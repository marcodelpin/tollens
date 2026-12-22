/-
  A0039 (was K12) - Descartes, Meditation V: a supremely perfect being exists (existence as a predicate)
  Verdict: VALID: with existence a predicate of objects of thought, "idea" and "necessary existence is a perfection" give a necessarily existing supremely perfect being; each premise decisive (countermodels); premises consistent

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Descartes.lean of the repository (same statements, same proofs);
  the shared definitions they use are inlined from Proofs/Core/Modal.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0039.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Core.Modal

/-- A modal proposition: true or false at each possible world. -/
abbrev MProp (W : Type) := W -> Prop

/-- Validity: true at every world. -/
def Valid {W : Type} (p : MProp W) : Prop := forall w, p w

end Core.Modal

namespace Classics.Descartes

open Core.Modal (MProp Valid)

/-! ### A0039 - Descartes, Meditation V (existence as a predicate)

  `D`: objects of thought, existent or not (the quantifier does not say "exists"). `W`:
  possible worlds. `E x w`: x exists in w - existence IS a predicate. `perfection P`: the
  property P is a perfection. -/

/-- Necessary existence: x exists in every world (validity of Proofs/Core/Modal.lean). -/
def NecessaryExistence {D W : Type} (E : D -> W -> Prop) (x : D) : Prop := Valid (E x)

/-- Supremely perfect: x has every perfection ("ens summe perfectum"). A premise sits in this
    definition: every perfection IS TRUE of x, not only contained in the idea of x. Descartes
    states the step himself: what I clearly and distinctly perceive to belong to a thing does
    belong to it ("revera ad illam pertinere"). Lean does not prove it. -/
def SupremelyPerfect {D : Type} (perfection : (D -> Prop) -> Prop) (x : D) : Prop :=
  forall P, perfection P -> P x

/-- A0039 (VALID) Meditation V. Premises: "idea" (among the objects of thought there is a
    supremely perfect being: "ejus ideam, nempe entis summe perfecti ... apud me invenio")
    and "necessary existence is a perfection" (existence belongs to God's essence "ut semper
    existat"). Conclusion: a supremely perfect being exists necessarily, and so exists in the
    actual world. Verdict: VALID, with existence a predicate. Published verdict (informal):
    SEP, Ontological Arguments, Sec. 5, "the argument is valid". -/
theorem descartes_valid {D W : Type} (E : D -> W -> Prop)
    (perfection : (D -> Prop) -> Prop)
    (idea : exists g, SupremelyPerfect perfection g)
    (ne_perfection : perfection (NecessaryExistence E)) (actual : W) :
    exists g, SupremelyPerfect perfection g /\ NecessaryExistence E g /\ E g actual := by
  cases idea with
  | intro g hg =>
    have hne : NecessaryExistence E g := hg (NecessaryExistence E) ne_perfection
    exact Exists.intro g (And.intro hg (And.intro hne (hne actual)))

/-- "idea" is decisive. Model: one object of thought, every property is a perfection (so
    nothing has them all: the constantly false property is one), existence everywhere;
    "necessary existence is a perfection" holds, and no supremely perfect being exists. -/
theorem descartes_needs_idea :
    (fun (_ : Unit -> Prop) => True) (NecessaryExistence (fun (_ : Unit) (_ : Unit) => True)) /\
    Not (exists g : Unit, SupremelyPerfect (fun (_ : Unit -> Prop) => True) g) := by
  refine And.intro trivial ?_
  intro h
  cases h with
  | intro g hg => exact hg (fun _ => False) trivial

/-- "necessary existence is a perfection" is decisive. Model: one object of thought, nothing
    is a perfection (so the object is, vacuously, supremely perfect), nothing exists. "idea"
    holds, and the conclusion fails. -/
theorem descartes_needs_ne_perfection :
    (exists g : Unit, SupremelyPerfect (fun (_ : Unit -> Prop) => False) g) /\
    Not (exists g : Unit, NecessaryExistence (fun (_ : Unit) (_ : Unit) => False) g) := by
  refine And.intro (Exists.intro () (fun _ h => False.elim h)) ?_
  intro h
  cases h with
  | intro g hg => exact hg ()

/-- K12's premises are CONSISTENT: one object of thought, existing in every world, the only
    perfection necessary existence. -/
theorem descartes_premises_consistent :
    (exists g : Unit, SupremelyPerfect
      (fun (P : Unit -> Prop) => P = NecessaryExistence (fun (_ : Unit) (_ : Unit) => True)) g) /\
    (fun (P : Unit -> Prop) => P = NecessaryExistence (fun (_ : Unit) (_ : Unit) => True))
      (NecessaryExistence (fun (_ : Unit) (_ : Unit) => True)) := by
  refine And.intro (Exists.intro () ?_) rfl
  intro P hP
  rw [hP]
  exact fun _ => trivial

end Classics.Descartes

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Descartes.descartes_valid
#print axioms Classics.Descartes.descartes_needs_idea
#print axioms Classics.Descartes.descartes_needs_ne_perfection
#print axioms Classics.Descartes.descartes_premises_consistent
