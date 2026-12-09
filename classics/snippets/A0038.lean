/-
  A0038 (was K11) - the maxim-description problem: the same act under two descriptions
  Verdict: CONSISTENT, shown by a model: the same act falls under a broad and a narrow description; the broad maxim is self-defeating, the narrow one is not

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Kant.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0038.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

/-! ### A0038 - The maxim-description problem

  The verdict of K9's test depends on how the maxim is described. Singh (Sec. 4.1, note 3,
  the "tailoring objection", citing Kitcher 2003 and Wood 1999): "When my name is John Doe,
  I will lie to get some easy money" passes the test. Model below: two agents, `true` the
  agent called John Doe, `false` anyone else; a world says which agents make false promises;
  everyone is in need. -/

/-- In world w, agent p makes a false promise. -/
def jdPromisesFalsely (p : Bool) (w : Bool -> Bool) : Prop := w p = true

/-- Promises are believed, and the loan obtained, unless false promising is general (both
    agents promise falsely): one liar does not destroy trust. -/
def jdBelieved (_ : Bool) (w : Bool -> Bool) : Prop := Not (w true = true /\ w false = true)

/-- The broad description: "when in need, make a false promise to get the loan" (A0036). -/
def broadMaxim : Maxim Bool (Bool -> Bool) :=
  LyingPromise (fun _ _ => True) jdPromisesFalsely jdBelieved

/-- The narrow description: "when in need AND my name is John Doe, make a false promise to get
    the loan". -/
def narrowMaxim : Maxim Bool (Bool -> Bool) :=
  LyingPromise (fun p _ => p = true) jdPromisesFalsely jdBelieved

/-- The actual world: John Doe promises falsely, nobody else does. -/
def jdActual : Bool -> Bool := fun p => p

/-- A0038 (model) Same act, two verdicts. In the model, `ful` holds (`prohibited` =
    "self-defeating") and both premises of A0036 hold for the broad maxim; John Doe's false
    promise in the actual world falls under BOTH descriptions; the broad maxim is
    self-defeating (prohibited by `lying_promise_prohibited`), the narrow one is not (in the
    world where it is universal, only John Doe lies and his promise is believed). Our verdict
    agrees with Singh's note 3 (the tailored maxim passes). The model shows that logic alone
    does not fix the description; a criterion of the morally relevant description is a
    further premise, not part of the formula. -/
theorem maxim_description_changes_verdict :
    FUL (fun (m : Maxim Bool (Bool -> Bool)) => SelfDefeating m) /\
    (forall w, (forall p, broadMaxim.circ p w -> jdPromisesFalsely p w) ->
      forall p, broadMaxim.circ p w -> Not (jdBelieved p w)) /\
    (broadMaxim.circ true jdActual /\ broadMaxim.act true jdActual /\
      narrowMaxim.circ true jdActual /\ narrowMaxim.act true jdActual) /\
    SelfDefeating broadMaxim /\ Not (SelfDefeating narrowMaxim) := by
  have hb : forall w, (forall p, broadMaxim.circ p w -> jdPromisesFalsely p w) ->
      forall p, broadMaxim.circ p w -> Not (jdBelieved p w) :=
    fun w hu _ _ hbel => hbel (And.intro (hu true trivial) (hu false trivial))
  refine And.intro (fun _ h => h) (And.intro hb (And.intro ?same (And.intro hb ?narrow)))
  case same => exact And.intro trivial (And.intro rfl (And.intro rfl rfl))
  case narrow =>
    intro h
    apply h jdActual (fun p hp => hp) true rfl
    intro hboth
    exact Bool.noConfusion hboth.2

end Classics.Kant

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Kant.maxim_description_changes_verdict
