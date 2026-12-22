import Proofs.Core.Modal

/-
  Classic arguments - Descartes, Meditation V (1641): the existence of a supremely perfect
  being from its idea; and Kant's objection, Critique of Pure Reason A592-602/B620-630:
  "being is evidently not a real predicate".

  Prior formalization: the search of 2026-12-07 found no machine-checked formalization of
  Meditation V or of Kant's objection. Since 15-20 December 2026 there are Lean 4 files on both
  (read on 2026-12-22, notes in classics/README.md): rravvenu-bot/Lean-PHI
  (https://github.com/rravvenu-bot/Lean-PHI) and
  superpeterlinkai-png/formalization-of-philosophical-arguments-public
  (https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public).
  The encodings here are older and independent; the statements that were compared agree with
  A0039 and A0040. The "published verdict" is the INFORMAL verdict of the literature, here the
  Stanford Encyclopedia of Philosophy, "Ontological Arguments" (G. Oppy), Sec. 5: the
  argument "God has every perfection; existence is a perfection; so God exists" is valid;
  read "BY DEFINITION, God has every perfection" it is invalid, and "the most that we can
  conclude" is that by definition God has existence.

  The two encodings differ in ONE choice, and the verdicts follow from it:
  - A0039 (Descartes): the quantifier ranges over objects of thought, which need not exist;
    existence is a PREDICATE `E` of them, and can be one of their perfections.
  - A0040 (Kant): existence is the quantifier itself ("the positing of a thing"); the things a
    quantifier ranges over in a world are the things that exist there, and there is no
    existence predicate to put among the perfections.

  Sources (checked 2026-12-07):
  - R. Descartes, Meditationes de prima philosophia (1641), Meditatio V, Latin text,
    Project Gutenberg eBook 23306, https://www.gutenberg.org/ebooks/23306 ("non magis posse
    existentiam ab essentia Dei separari, quam ab essentia trianguli magnitudinem trium ejus
    angulorum aequalium duobus rectis, sive ab idea montis ideam vallis")
  - I. Kant, Critique of Pure Reason, A592-602/B620-630, "Of the Impossibility of an
    Ontological Proof of the Existence of God", tr. J. M. D. Meiklejohn, Project Gutenberg
    eBook 4280, https://www.gutenberg.org/ebooks/4280
  - G. Oppy, "Ontological Arguments", Stanford Encyclopedia of Philosophy, Sec. 5,
    https://plato.stanford.edu/entries/ontological-arguments/

  Main declarations: A0039 descartes_valid (VALID), descartes_needs_idea,
  descartes_needs_ne_perfection (countermodels), descartes_premises_consistent (model);
  A0040 kant_conditional (VALID: only the conditional), kant_unconditional_invalid
  (countermodel), kant_idea_is_the_conclusion, existence_adds_nothing.
-/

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

/-! ### A0040 - Kant: existence is not a real predicate

  `D w` is the type of the things that exist in world w: existence is the quantifier
  ("merely the positing of a thing"). A concept is a property `G w x` of the things of w. "A
  G exists in w" is "some thing of w falls under G". There is no existence predicate: of a
  thing of w, "it exists" is always true, so it adds nothing to a concept (the hundred
  dollars). "Necessary existence", which Descartes puts in the concept as a predicate, can
  only be read here as a claim about the concept: it is instantiated in every world. -/

/-- The concept G is instantiated in w: something that exists in w falls under it. -/
def Instantiated {W : Type} {D : W -> Type} (G : (w : W) -> D w -> Prop) (w : W) : Prop :=
  exists x : D w, G w x

/-- The concept is instantiated in every world ("necessary existence", Kant's reading;
    validity of Proofs/Core/Modal.lean). -/
def NecessarilyInstantiated {W : Type} {D : W -> Type} (G : (w : W) -> D w -> Prop) : Prop :=
  Valid (Instantiated G)

/-- A0040 (VALID, conditional only) The "definitional" premise in this encoding: whatever falls
    under the concept of a supremely perfect being, in any world, the concept is instantiated
    in every world (`def_ne`, "necessary existence belongs to the concept"). What follows: IF
    a supremely perfect being exists in some world, it exists necessarily. Kant: "His
    omnipotence cannot be denied, if the existence of a Deity is posited". -/
theorem kant_conditional {W : Type} {D : W -> Type} (G : (w : W) -> D w -> Prop)
    (def_ne : forall w (x : D w), G w x -> NecessarilyInstantiated G) :
    forall w, Instantiated G w -> NecessarilyInstantiated G := by
  intro w h
  cases h with
  | intro x hx => exact def_ne w x hx

/-- A0040 (INVALID) The unconditional conclusion does not follow from the definitional premise.
    Countermodel: one world, one thing in it (so the world is not empty), nothing falls
    under the concept; `def_ne` holds vacuously, and the concept is instantiated nowhere.
    Published verdict (informal): SEP, Sec. 5, the "by definition" form "is now clearly
    invalid". -/
theorem kant_unconditional_invalid :
    (forall (w : Unit) (x : (fun (_ : Unit) => Unit) w),
      (fun (_ : Unit) (_ : Unit) => False) w x ->
      NecessarilyInstantiated (D := fun (_ : Unit) => Unit) (fun _ _ => False)) /\
    Not (NecessarilyInstantiated (D := fun (_ : Unit) => Unit) (fun _ _ => False)) /\
    (exists _ : (fun (_ : Unit) => Unit) (), True) := by
  refine And.intro (fun _ _ h => False.elim h) (And.intro ?_ (Exists.intro () trivial))
  intro h
  cases h () with
  | intro x hx => exact hx

/-- K12's decisive premise, "there is a supremely perfect being" among what the quantifier
    ranges over, says in this encoding exactly what was to be proved: it IS the conclusion
    (definitionally). The premise that did the work in A0039 cannot be stated here without
    assuming the existence it was meant to establish. -/
theorem kant_idea_is_the_conclusion {W : Type} {D : W -> Type} (G : (w : W) -> D w -> Prop)
    (w : W) : (exists x : D w, G w x) = Instantiated G w := rfl

/-- "A hundred real dollars contain no more than a hundred possible dollars" (Meiklejohn's
    translation): the only existence predicate available of a thing of w is the constantly
    true one, and adding it to a concept changes nothing. -/
theorem existence_adds_nothing {W : Type} {D : W -> Type} (G : (w : W) -> D w -> Prop)
    (w : W) (x : D w) : (G w x /\ (fun (_ : D w) => True) x) <-> G w x :=
  Iff.intro (fun h => h.1) (fun h => And.intro h trivial)

end Classics.Descartes
