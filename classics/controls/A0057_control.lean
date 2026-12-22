/-
  NEGATIVE CONTROL for A0057 (was K30) - Hegel against Kant, the empty formalism objection (Philosophy of Right, par. 135 remark)

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): theft prohibited without the premise "universal theft abolishes property", and without the premise "owning presupposes property"; theft_passes_test and theft_description_changes_verdict are models, same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Classics.Kant

/-- A maxim: in circumstances `circ`, do `act`, for the goal `goal`. -/
structure Maxim (P W : Type) where
  circ : P -> W -> Prop
  act : P -> W -> Prop
  goal : P -> W -> Prop

/-- The maxim is a universal law in world w: everyone in the circumstances does the act. -/
def Universal {P W : Type} (m : Maxim P W) (w : W) : Prop :=
  forall p, m.circ p w -> m.act p w

/-- Practical contradiction (Korsgaard's reading, the one Singh formalizes): in every world
    where the maxim is a universal law, no agent in the circumstances attains the goal. The
    maxim, universalized, defeats its own purpose. -/
def SelfDefeating {P W : Type} (m : Maxim P W) : Prop :=
  forall w, Universal m w -> forall p, m.circ p w -> Not (m.goal p w)

/-- Formula of Universal Law, practical contradiction reading, as a PREMISE about a primitive
    `prohibited` (Singh: an axiom added to the logic): every self-defeating maxim is
    prohibited. Only this direction is used; the formula as a test of permissibility (not
    self-defeating, hence permitted) is not assumed anywhere. -/
def FUL {P W : Type} (prohibited : Maxim P W -> Prop) : Prop :=
  forall m, SelfDefeating m -> prohibited m

/-- The lying-promise maxim (G 4:422): "when I think myself in want of money, I will borrow
    money and promise to repay it, although I know that I never can do so". Circumstances:
    in need of money; act: a false promise; goal: obtaining the loan. -/
def LyingPromise {P W : Type} (in_need promises_falsely gets_loan : P -> W -> Prop) :
    Maxim P W :=
  { circ := in_need, act := promises_falsely, goal := gets_loan }

/-- A0036 (VALID) The lying promise is prohibited. Premises: the Formula of Universal Law
    (`ful`); "trust collapses" (in a world where everyone in need promises falsely, no
    promise of the needy is believed: Kant, "no one would consider that anything was promised
    to him"; Singh's "convention of trust"); "the loan needs belief" (the lender lends only if
    the promise is believed). "Trust collapses" is Kant's own intermediate step (4:422), taken
    as a premise: Lean does not derive it from what a promise is. Our verdict: VALID. Calibration:
    Singh 2022, Sec. 4.2 and Fig. 1, proves in Isabelle that lying is prohibited from a "convention
    of trust" assumption and a definition of lying whose goal requires belief: AGREE. The SEP entry
    reaches the same verdict on the contradiction-in-conception reading (in the universalized world
    there would be no promises); that reading is not formalized here. -/
theorem lying_promise_prohibited {P W : Type} (prohibited : Maxim P W -> Prop)
    (in_need promises_falsely gets_loan believed : P -> W -> Prop)
    (ful : FUL prohibited)
    (trust_collapses : forall w, (forall p, in_need p w -> promises_falsely p w) ->
      forall p, in_need p w -> Not (believed p w))
    (loan_needs_belief : forall p w, gets_loan p w -> believed p w) :
    prohibited (LyingPromise in_need promises_falsely gets_loan) := by
  apply ful
  intro w hu p hc hg
  exact trust_collapses w hu p hc (loan_needs_belief p w hg)

end Classics.Kant

namespace Classics.Hegel

open Classics.Kant (Maxim Universal SelfDefeating FUL LyingPromise lying_promise_prohibited)

/-! ### A0057 - Hegel against Kant: the empty formalism objection

  Same vocabulary as A0036 (Proofs/Classics/Kant.lean): a maxim is circumstances, act, goal;
  `SelfDefeating` is the practical contradiction test; `FUL prohibited` says every
  self-defeating maxim is prohibited. In every model below `prohibited` is "self-defeating",
  the smallest relation satisfying `FUL`: a maxim that is not self-defeating is then not
  prohibited, i.e. the test alone does not exclude it. -/

/-- A maxim from its three parts (the same structure as K9's `LyingPromise`). -/
def MaximOf {P W : Type} (circ act goal : P -> W -> Prop) : Maxim P W :=
  { circ := circ, act := act, goal := goal }

/-- A0057 (CONSISTENT) Hegel, par. 135 remark: "The rule that there should be no private property
    contains of itself no contradiction". Model: one agent, one world; the maxim "always act
    so that there is no private property, in order that there be none"; in the world where it
    is universal, its goal is attained. `FUL` holds, the maxim is universal and NOT
    self-defeating, hence not prohibited by the test. -/
theorem no_property_passes :
    FUL (fun (m : Maxim Unit Unit) => SelfDefeating m) /\
    Universal (MaximOf (fun (_ _ : Unit) => True) (fun _ _ => True) (fun _ _ => True)) () /\
    Not (SelfDefeating (MaximOf (fun (_ _ : Unit) => True) (fun _ _ => True) (fun _ _ => True))) := by
  refine And.intro (fun _ h => h) (And.intro (fun _ _ => trivial) ?_)
  intro h
  exact h () (fun _ _ => trivial) () trivial trivial

/-- A0057 (CONSISTENT, the false positive) Freyenhagen's third claim: an immoral maxim can pass.
    Theft described without the institution: "when I want something, I take it, in order to
    have it". Model: one agent, one world, everyone takes, everyone has the goods. `FUL` holds
    and the maxim is not self-defeating: the test, by itself, does not rule it out. Whether
    theft is wrong is not decided here; the model shows only that the test does not decide it. -/
theorem theft_passes_test :
    FUL (fun (m : Maxim Unit Unit) => SelfDefeating m) /\
    Not (SelfDefeating (MaximOf (fun (_ _ : Unit) => True) (fun _ _ => True) (fun _ _ => True))) :=
  And.intro (fun _ h => h) (no_property_passes.2.2)

/-- A0057 (VALID with content premises) Hegel: "Only if it is really fixed and assumed that private
    property ... should exist and be respected, is it a contradiction to commit theft".
    Premises: `ful`; `owning_needs_property` (the goal is to OWN the goods, and owning
    presupposes that the institution of property exists, for the agent, in that world);
    `universal_theft_abolishes` (where everyone in the circumstances takes, property does not
    exist for them). Conclusion: the theft maxim is prohibited. The proof is K9's
    `lying_promise_prohibited`: the institution premise plays the role of "trust collapses". -/
theorem theft_prohibited_with_property {P W : Type} (prohibited : Maxim P W -> Prop)
    (wants takes owns property_exists : P -> W -> Prop)
    (ful : FUL prohibited)
    (universal_theft_abolishes : forall w, (forall p, wants p w -> takes p w) ->
      forall p, wants p w -> Not (property_exists p w))
    (owning_needs_property : forall p w, owns p w -> property_exists p w) :
    prohibited (MaximOf wants takes owns) :=
  lying_promise_prohibited prohibited wants takes owns property_exists ful
    universal_theft_abolishes owning_needs_property

/-- In world w, agent p takes what is not his. `true` is the world of universal theft. -/
def takesWorld (_ : Unit) (w : Bool) : Prop := w = true

/-- Property exists, and the goods can be owned, only where theft is not universal. -/
def ownsWorld (_ : Unit) (w : Bool) : Prop := w = false

/-- A0057 (model, link with A0038) Same act, two descriptions, two verdicts. One agent, two worlds:
    in `true` everyone takes and property does not exist; in `false` nobody takes. `FUL`
    holds; the content premise "universal theft abolishes property" holds; the maxim whose
    goal is OWNING the goods is self-defeating (prohibited, as in
    `theft_prohibited_with_property`), the maxim whose goal is merely HAVING them is not.
    As in A0038, logic does not choose the description; the description that makes the test
    bite is the one that already contains the institution (Hegel's point). -/
theorem theft_description_changes_verdict :
    FUL (fun (m : Maxim Unit Bool) => SelfDefeating m) /\
    (forall w, (forall p, (fun (_ : Unit) (_ : Bool) => True) p w -> takesWorld p w) ->
      forall p, (fun (_ : Unit) (_ : Bool) => True) p w -> Not (ownsWorld p w)) /\
    SelfDefeating (MaximOf (fun _ _ => True) takesWorld ownsWorld) /\
    Not (SelfDefeating (MaximOf (fun _ _ => True) takesWorld (fun _ _ => True))) := by
  have hab : forall w, (forall p, (fun (_ : Unit) (_ : Bool) => True) p w -> takesWorld p w) ->
      forall p, (fun (_ : Unit) (_ : Bool) => True) p w -> Not (ownsWorld p w) := by
    intro w hu p _ ho
    have h1 : w = true := hu () trivial
    have h2 : w = false := ho
    rw [h1] at h2
    exact Bool.noConfusion h2
  refine And.intro (fun _ h => h) (And.intro hab (And.intro ?_ ?_))
  case refine_1 => exact fun w hu p hc ho => hab w hu p hc ho
  case refine_2 =>
    intro h
    exact h true (fun _ _ => rfl) () trivial trivial

theorem theft_prohibited_with_property_twin {P W : Type} (prohibited : Maxim P W -> Prop)
    (wants takes owns property_exists : P -> W -> Prop)
    (ful : FUL prohibited)
    (universal_theft_abolishes : forall w, (forall p, wants p w -> takes p w) ->
      forall p, wants p w -> Not (property_exists p w))
    (owning_needs_property : forall p w, owns p w -> property_exists p w) :
    prohibited (MaximOf wants takes owns) := by
  first | assumption | trivial | grind | solve_by_elim [theft_prohibited_with_property] | (apply theft_prohibited_with_property <;> assumption)

-- CONTROL A0057.1 theft_prohibited_with_property: drop premise "universal_theft_abolishes" (the institution premise)
theorem theft_control_institution {P W : Type} (prohibited : Maxim P W -> Prop)
    (wants takes owns property_exists : P -> W -> Prop)
    (ful : FUL prohibited)
    (owning_needs_property : forall p w, owns p w -> property_exists p w) :
    prohibited (MaximOf wants takes owns) := by
  first | assumption | trivial | grind | solve_by_elim [theft_prohibited_with_property] | (apply theft_prohibited_with_property <;> assumption)

-- CONTROL A0057.2 theft_prohibited_with_property: drop premise "owning_needs_property" (the goal described without the institution; theft_passes_test is a model)
theorem theft_control_description {P W : Type} (prohibited : Maxim P W -> Prop)
    (wants takes owns property_exists : P -> W -> Prop)
    (ful : FUL prohibited)
    (universal_theft_abolishes : forall w, (forall p, wants p w -> takes p w) ->
      forall p, wants p w -> Not (property_exists p w)) :
    prohibited (MaximOf wants takes owns) := by
  first | assumption | trivial | grind | solve_by_elim [theft_prohibited_with_property] | (apply theft_prohibited_with_property <;> assumption)

end Classics.Hegel
