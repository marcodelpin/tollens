/-
  Classic arguments - Kant, Groundwork of the Metaphysics of Morals (1785): the Formula of
  Universal Law and the lying promise; Constant's objection (1797) and Kant's reply; the
  maxim-description problem.

  A0036 is CALIBRATION in part: the lying-promise maxim has been shown prohibited by machine
  (L. Singh, "Automated Kantian Ethics: A Faithful Implementation", arXiv:2207.10152, 2022,
  Isabelle/HOL, dyadic deontic logic, practical contradiction reading). A0037 and A0038 compare
  with Singh's treatment of the same cases. The formalization here is independent: core
  Lean, first-order over agents and worlds, no deontic logic; "prohibited" is a primitive
  and the Formula of Universal Law is a premise about it, as in Singh, where it is an axiom.

  Sources (checked 2026-12-07):
  - I. Kant, Grundlegung zur Metaphysik der Sitten (1785), AA 4:421-423 (Formula of Universal
    Law, the four examples, the lying promise at 4:422), 4:424 (contradiction in conception
    and contradiction in the will), 4:429 (Formula of Humanity). English, T. K. Abbott,
    Project Gutenberg eBook 5682, https://www.gutenberg.org/ebooks/5682
  - I. Kant, "Ueber ein vermeintes Recht aus Menschenliebe zu luegen" (1797), AA 8:423-430,
    quoting B. Constant, "Des reactions politiques" (1797); text at
    https://korpora.org/kant/aa08/425.html (8:425-427)
  - L. Singh, arXiv:2207.10152 (v1, 20 July 2022), Sec. 4.1-4.2,
    https://arxiv.org/abs/2207.10152
  - F. Lindner and M. M. Bentzen, "A Formalization of Kant's Second Formulation of the
    Categorical Imperative", arXiv:1801.03160 (2018), https://arxiv.org/abs/1801.03160
  - R. Johnson and A. Cureton, "Kant's Moral Philosophy", Stanford Encyclopedia of
    Philosophy, Sec. 5, https://plato.stanford.edu/entries/kant-moral/

  Main declarations: A0036 lying_promise_prohibited (VALID), lying_promise_needs_ful,
  lying_promise_needs_trust_collapse, lying_promise_needs_loan_needs_belief (countermodels),
  ful_model_lying_vs_honest (model: premises consistent, the test separates the lying from
  the honest promise); A0037 murderer_case_inconsistent (INCONSISTENT), kant_1797_model,
  constant_model, kant_uncertainty_model (CONSISTENT, one premise dropped each);
  A0038 maxim_description_changes_verdict (model).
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

/-! ### A0037 - Constant's objection: the murderer at the door

  Constant (1797, quoted by Kant, AA 8:425): taken unconditionally, the duty to tell the
  truth would make society impossible; a German philosopher holds that lying to a murderer
  who asks whether our friend has taken refuge in our house would be a crime. The case:
  the answer cannot be avoided (Kant restricts the question to statements "one cannot
  avoid", 8:426); `Answer` is the type of possible answers, `is_lie a` "answer a is a lie",
  `safe a` "after answer a the friend is safe". -/

/-- A0037 (INCONSISTENT) Three claims about the chosen answer `a` cannot hold together:
    "never lie" (perfect duty: `a` is not a lie), "protect the innocent" (after `a` the
    friend is safe), and the case premise "the truth betrays" (any answer that is not a lie
    leaves the friend unsafe). Each premise is decisive: dropping any one leaves a CONSISTENT
    set (the three models below). Neutral: the verdict names the trade-off, not a winner. -/
theorem murderer_case_inconsistent {Answer : Type} (is_lie safe : Answer -> Prop)
    (truth_betrays : forall a, Not (is_lie a) -> Not (safe a))
    (a : Answer) (never_lie : Not (is_lie a)) (protect : safe a) : False :=
  truth_betrays a never_lie protect

/-- Kant's reply (1797) KEEPS "never lie": truthfulness in unavoidable statements is "a formal
    duty of man to everyone, however great the disadvantage to him or to another" (8:426).
    Model (CONSISTENT): two answers, `true` the lie, `false` the truth; only the lie saves
    the friend; the truthful answer is chosen. "Never lie" and "the truth betrays" hold;
    "protect" does not: it is the premise this reply gives up as a duty that could override
    truthfulness. -/
theorem kant_1797_model :
    (forall a : Bool, Not (a = true) -> Not ((fun (b : Bool) => b = true) a)) /\
    Not (false = true) /\ Not ((fun (b : Bool) => b = true) false) :=
  And.intro (fun _ h => h) (And.intro Bool.noConfusion Bool.noConfusion)

/-- Constant DROPS "never lie" as unconditional: "to tell the truth is a duty, but only
    towards one who has a right to the truth", and no one has a right to a truth that harms
    others (8:425). Model (CONSISTENT): the lie is chosen; the restricted duty holds because
    the murderer has no right to the truth (`has_right` false); "protect" and "the truth
    betrays" hold; "never lie", unrestricted, fails. Singh (Sec. 4.2, Fig. 3), following
    Korsgaard, also derives "lying to the murderer is permissible", by another route: under
    the Formula of Universal Law with the maxim described as lying to a liar. -/
theorem constant_model :
    (forall a : Bool, Not (a = true) -> Not ((fun (b : Bool) => b = true) a)) /\
    (False -> Not (true = true)) /\ (fun (b : Bool) => b = true) true /\ true = true :=
  And.intro (fun _ h => h) (And.intro (fun h => False.elim h) (And.intro rfl rfl))

/-- Kant's second line (8:427): the case premise itself is uncertain; the friend may have gone
    out unnoticed, and a lie may send the murderer to meet him. Model (CONSISTENT): the truth
    is told and the friend is safe; "never lie" and "protect" hold; "the truth betrays"
    fails. This questions the case, not a duty. -/
theorem kant_uncertainty_model :
    Not (false = true) /\ (fun (_ : Bool) => True) false /\
    Not (forall a : Bool, Not (a = true) -> Not ((fun (_ : Bool) => True) a)) := by
  refine And.intro Bool.noConfusion (And.intro trivial ?_)
  intro h
  exact h false Bool.noConfusion trivial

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
