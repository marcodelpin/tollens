/-
  NEGATIVE CONTROL for A0036 (was K9) - Kant, Formula of Universal Law (practical contradiction reading): the lying promise

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): lying_promise_prohibited with a DECISIVE premise removed (ful; trust_collapses;
  loan_needs_belief), each has a model in the file, same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Classics.Kant

/-! ### Maxims and the universalization test

  Agents `P`, worlds (possible situations) `W`. A maxim, as in O'Neill and in Singh's
  Definition 1, is a triple: in circumstances `circ`, do `act`, for the goal `goal`; each
  component says of an agent in a world whether it holds. -/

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

/-! ### A0036 - Formula of Universal Law: the lying promise -/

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

/-- `ful` is decisive. Model: one agent, one world, everything true except "prohibited",
    which is false of every maxim; trust collapses (nothing is believed), the loan needs
    belief (no loan), the lying promise is self-defeating, and it is not prohibited. -/
theorem lying_promise_needs_ful :
    (forall (w : Unit), (forall (_ : Unit), True -> True) ->
      forall (p : Unit), True -> Not ((fun (_ _ : Unit) => False) p w)) /\
    (forall (p w : Unit), (fun (_ _ : Unit) => False) p w -> (fun (_ _ : Unit) => False) p w) /\
    Not ((fun (_ : Maxim Unit Unit) => False)
      (LyingPromise (fun _ _ => True) (fun _ _ => True) (fun _ _ => False))) :=
  And.intro (fun _ _ _ _ h => h) (And.intro (fun _ _ h => h) (fun h => h))

/-- "Trust collapses" is decisive. Model: one agent, one world, every promise believed,
    every loan obtained; `prohibited` is "self-defeating", so `ful` holds; the loan needs
    belief; the lying promise is not self-defeating, hence not prohibited. -/
theorem lying_promise_needs_trust_collapse :
    FUL (fun (m : Maxim Unit Unit) => SelfDefeating m) /\
    (forall (p w : Unit), (fun (_ _ : Unit) => True) p w -> (fun (_ _ : Unit) => True) p w) /\
    Not (SelfDefeating (LyingPromise (fun (_ _ : Unit) => True) (fun _ _ => True)
      (fun _ _ => True))) := by
  refine And.intro (fun _ h => h) (And.intro (fun _ _ h => h) ?_)
  intro h
  exact h () (fun _ _ => trivial) () trivial trivial

/-- "The loan needs belief" is decisive. Model: nothing is believed (so trust collapses),
    yet the loan is obtained; the lying promise is not self-defeating, hence not prohibited. -/
theorem lying_promise_needs_loan_needs_belief :
    FUL (fun (m : Maxim Unit Unit) => SelfDefeating m) /\
    (forall (w : Unit), (forall (_ : Unit), True -> True) ->
      forall (p : Unit), True -> Not ((fun (_ _ : Unit) => False) p w)) /\
    Not (SelfDefeating (LyingPromise (fun (_ _ : Unit) => True) (fun _ _ => True)
      (fun _ _ => True))) := by
  refine And.intro (fun _ h => h) (And.intro (fun _ _ _ _ h => h) ?_)
  intro h
  exact h () (fun _ _ => trivial) () trivial trivial

/-- Two worlds for K9's consistency model: in `true` every needy agent promises falsely, in
    `false` every needy agent promises honestly. -/
def falsePromiseWorld (_ : Unit) (w : Bool) : Prop := w = true

/-- An honest promise is made in the other world. -/
def honestPromiseWorld (_ : Unit) (w : Bool) : Prop := w = false

/-- Promises are believed, and loans obtained, exactly where promising is honest. -/
def believedWorld (_ : Unit) (w : Bool) : Prop := w = false

/-- A0036 premises are CONSISTENT and the test is not trivial. Model: one agent always in need,
    two worlds (above), `prohibited` = "self-defeating". `ful`, "trust collapses" and "the
    loan needs belief" hold; the lying promise is self-defeating (prohibited); the honest
    promise, same circumstances and goal, is not (not prohibited by `ful`). -/
theorem ful_model_lying_vs_honest :
    FUL (fun (m : Maxim Unit Bool) => SelfDefeating m) /\
    (forall w, (forall p, (fun (_ : Unit) (_ : Bool) => True) p w -> falsePromiseWorld p w) ->
      forall p, (fun (_ : Unit) (_ : Bool) => True) p w -> Not (believedWorld p w)) /\
    (forall p w, believedWorld p w -> believedWorld p w) /\
    SelfDefeating (LyingPromise (fun _ _ => True) falsePromiseWorld believedWorld) /\
    Not (SelfDefeating (LyingPromise (fun _ _ => True) honestPromiseWorld believedWorld)) := by
  have hl : forall w, (forall p, (fun (_ : Unit) (_ : Bool) => True) p w -> falsePromiseWorld p w) ->
      forall p, (fun (_ : Unit) (_ : Bool) => True) p w -> Not (believedWorld p w) := by
    intro w hu p _ hb
    have h1 : w = true := hu () trivial
    have h2 : w = false := hb
    rw [h1] at h2
    exact Bool.noConfusion h2
  refine And.intro (fun _ h => h) (And.intro hl (And.intro (fun _ _ h => h) (And.intro ?_ ?_)))
  case refine_1 => exact fun w hu p hc hb => hl w hu p hc hb
  case refine_2 =>
    intro h
    exact h false (fun _ _ => rfl) () trivial rfl

theorem lying_promise_prohibited_twin {P W : Type} (prohibited : Maxim P W -> Prop)
    (in_need promises_falsely gets_loan believed : P -> W -> Prop)
    (ful : FUL prohibited)
    (trust_collapses : forall w, (forall p, in_need p w -> promises_falsely p w) ->
      forall p, in_need p w -> Not (believed p w))
    (loan_needs_belief : forall p w, gets_loan p w -> believed p w) :
    prohibited (LyingPromise in_need promises_falsely gets_loan) := by
  first | assumption | trivial | grind | solve_by_elim [lying_promise_prohibited] | (apply lying_promise_prohibited <;> assumption)

-- CONTROL A0036.1 lying_promise_prohibited: drop premise "ful" (lying_promise_needs_ful is a model)
theorem lying_promise_control_ful {P W : Type} (prohibited : Maxim P W -> Prop)
    (in_need promises_falsely gets_loan believed : P -> W -> Prop)
    (trust_collapses : forall w, (forall p, in_need p w -> promises_falsely p w) ->
      forall p, in_need p w -> Not (believed p w))
    (loan_needs_belief : forall p w, gets_loan p w -> believed p w) :
    prohibited (LyingPromise in_need promises_falsely gets_loan) := by
  first | assumption | trivial | grind | solve_by_elim [lying_promise_prohibited] | (apply lying_promise_prohibited <;> assumption)

-- CONTROL A0036.2 lying_promise_prohibited: drop premise "trust_collapses" (lying_promise_needs_trust_collapse is a model)
theorem lying_promise_control_trust {P W : Type} (prohibited : Maxim P W -> Prop)
    (in_need promises_falsely gets_loan believed : P -> W -> Prop)
    (ful : FUL prohibited)
    (loan_needs_belief : forall p w, gets_loan p w -> believed p w) :
    prohibited (LyingPromise in_need promises_falsely gets_loan) := by
  first | assumption | trivial | grind | solve_by_elim [lying_promise_prohibited] | (apply lying_promise_prohibited <;> assumption)

-- CONTROL A0036.3 lying_promise_prohibited: drop premise "loan_needs_belief" (lying_promise_needs_loan_needs_belief is a model)
theorem lying_promise_control_belief {P W : Type} (prohibited : Maxim P W -> Prop)
    (in_need promises_falsely gets_loan believed : P -> W -> Prop)
    (ful : FUL prohibited)
    (trust_collapses : forall w, (forall p, in_need p w -> promises_falsely p w) ->
      forall p, in_need p w -> Not (believed p w)) :
    prohibited (LyingPromise in_need promises_falsely gets_loan) := by
  first | assumption | trivial | grind | solve_by_elim [lying_promise_prohibited] | (apply lying_promise_prohibited <;> assumption)

end Classics.Kant
