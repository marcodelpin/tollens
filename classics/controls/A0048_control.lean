/-
  NEGATIVE CONTROL for A0048 (was K21) - Paley as an inference to the best explanation; Darwin's natural selection as a rival

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the valid forms with their decisive premise removed, and the positive form of the inference with Darwin's candidate on the list (paley_ibe_darwin_countermodel is a countermodel), same generic proof.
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

/-! ### A0048 - Paley as an inference to the best explanation

  SEP, Teleological Arguments, Sec. 2.3, Schema 3: adaptation in nature; "the Design Hypothesis
  would adequately explain them"; it "is the best available overall explanation of them";
  therefore (probably) design. `E`: candidate explanations of adaptation. `Explains e`: e
  adequately explains it. `Better e f`: e explains it better than f. `Accept e`: e is to be
  accepted. The rule of inference (`ibe_rule`) is a premise, never built in. -/

/-- The two candidates of the countermodel: design, and Darwin's natural selection. -/
inductive Expl where
  | design
  | selection

/-- Acceptance in the countermodel: what the inference rule licenses and nothing else (an
    explanation is accepted when it explains and beats every other candidate that explains). -/
def ibeAccept (Explains : Expl -> Prop) (Better : Expl -> Expl -> Prop) (e : Expl) : Prop :=
  Explains e /\ forall f, Not (f = e) -> Explains f -> Better e f

/-- A0048 (VALID) Premises: `ibe_rule` (an explanation that explains, and explains better than
    every other candidate that explains, is to be accepted); `design_explains` (design
    explains adaptation: Paley, ch. 1, "the subserviency and adaptation of the means to the
    end"); `design_beats_all` (design explains better than every other candidate: Paley, ch. 1,
    V, "a principle of order" and VII, "the laws of metallic nature" explain nothing). Conclusion:
    design is to be accepted. -/
theorem paley_ibe_valid {E : Type} (Explains Accept : E -> Prop) (Better : E -> E -> Prop)
    (design : E)
    (ibe_rule : forall e, Explains e -> (forall f, Not (f = e) -> Explains f -> Better e f) ->
      Accept e)
    (design_explains : Explains design)
    (design_beats_all : forall f, Not (f = design) -> Explains f -> Better design f) :
    Accept design :=
  ibe_rule design design_explains design_beats_all

/-- A0048, Darwin as a candidate (INVALID without `design_beats_all`) Two candidates, design and
    natural selection ("this preservation of favourable variations and the rejection of
    injurious variations, I call Natural Selection", Origin, ch. 4); both explain adaptation and
    neither explains it better (selection explains it at least as well). The inference rule
    holds, "design explains" holds, "selection explains" holds, "design is not better than
    selection" holds; design is not accepted. -/
theorem paley_ibe_darwin_countermodel :
    (forall e, (fun _ : Expl => True) e ->
      (forall f, Not (f = e) -> (fun _ : Expl => True) f -> (fun _ _ : Expl => False) e f) ->
      ibeAccept (fun _ => True) (fun _ _ => False) e) /\
    (fun _ : Expl => True) Expl.design /\
    (fun _ : Expl => True) Expl.selection /\
    Not ((fun _ _ : Expl => False) Expl.design Expl.selection) /\
    Not (ibeAccept (fun _ => True) (fun _ _ => False) Expl.design) := by
  refine And.intro (fun _ h1 h2 => And.intro h1 h2) ?_
  refine And.intro trivial (And.intro trivial (And.intro (fun h => h) ?_))
  intro h
  exact h.2 Expl.selection (fun e => Expl.noConfusion e) trivial

/-- A0048, the rule read as "only if" (VALID) Premises: `ibe_only` (an accepted explanation
    explains better than every other candidate that explains); `distinct` (selection is a
    different candidate); `selection_explains` (selection explains adaptation: Origin, ch. 6,
    the eye "could have been formed by natural selection", if numerous gradations each useful
    exist); `selection_as_good` (design does not explain it better than selection). Conclusion:
    design is not accepted by this rule. The design hypothesis is undercut, not refuted (SEP,
    Sec. 3): nothing here says that nature has no designer. -/
theorem darwin_undercuts_ibe {E : Type} (Explains Accept : E -> Prop) (Better : E -> E -> Prop)
    (design selection : E)
    (ibe_only : forall e, Accept e -> forall f, Not (f = e) -> Explains f -> Better e f)
    (distinct : Not (selection = design))
    (selection_explains : Explains selection)
    (selection_as_good : Not (Better design selection)) :
    Not (Accept design) :=
  fun h => selection_as_good (ibe_only design h selection distinct selection_explains)

/-- A0048, model (CONSISTENT) With design as the only candidate on the list (before 1859, if
    Hume's alternatives are set aside), design explains and beats every other candidate
    vacuously. -/
theorem paley_ibe_premises_consistent :
    (fun _ : Unit => True) () /\
    (forall f : Unit, Not (f = ()) -> True -> False) := by
  refine And.intro trivial ?_
  intro f h _
  cases f
  exact h rfl

theorem paley_ibe_valid_twin {E : Type} (Explains Accept : E -> Prop) (Better : E -> E -> Prop)
    (design : E)
    (ibe_rule : forall e, Explains e -> (forall f, Not (f = e) -> Explains f -> Better e f) ->
      Accept e)
    (design_explains : Explains design)
    (design_beats_all : forall f, Not (f = design) -> Explains f -> Better design f) :
    Accept design := by
  first | assumption | trivial | grind | solve_by_elim [paley_ibe_valid] | (apply paley_ibe_valid <;> assumption)

theorem darwin_undercuts_ibe_twin {E : Type} (Explains Accept : E -> Prop) (Better : E -> E -> Prop)
    (design selection : E)
    (ibe_only : forall e, Accept e -> forall f, Not (f = e) -> Explains f -> Better e f)
    (distinct : Not (selection = design))
    (selection_explains : Explains selection)
    (selection_as_good : Not (Better design selection)) :
    Not (Accept design) := by
  first | assumption | trivial | grind | solve_by_elim [darwin_undercuts_ibe] | (apply darwin_undercuts_ibe <;> assumption)

-- CONTROL A0048.1 paley_ibe_valid: drop premise "design_beats_all" (paley_ibe_darwin_countermodel is a countermodel)
theorem paley_control_beats_all {E : Type} (Explains Accept : E -> Prop) (Better : E -> E -> Prop)
    (design : E)
    (ibe_rule : forall e, Explains e -> (forall f, Not (f = e) -> Explains f -> Better e f) ->
      Accept e)
    (design_explains : Explains design) :
    Accept design := by
  first | assumption | trivial | grind | solve_by_elim [paley_ibe_valid] | (apply paley_ibe_valid <;> assumption)

-- CONTROL A0048.2 the positive form with Darwin's candidate: the rule, design explains, selection explains as well, so design is accepted (paley_ibe_darwin_countermodel is a countermodel)
theorem paley_control_darwin {E : Type} (Explains Accept : E -> Prop) (Better : E -> E -> Prop)
    (design selection : E)
    (ibe_rule : forall e, Explains e -> (forall f, Not (f = e) -> Explains f -> Better e f) ->
      Accept e)
    (design_explains : Explains design)
    (distinct : Not (selection = design))
    (selection_explains : Explains selection)
    (selection_as_good : Not (Better design selection)) :
    Accept design := by
  first | assumption | trivial | grind | solve_by_elim [paley_ibe_valid] | (apply paley_ibe_valid <;> assumption)

-- CONTROL A0048.3 darwin_undercuts_ibe: drop premise "selection_as_good" (paley_ibe_premises_consistent: with design better, it is accepted)
theorem darwin_control_as_good {E : Type} (Explains Accept : E -> Prop) (Better : E -> E -> Prop)
    (design selection : E)
    (ibe_only : forall e, Accept e -> forall f, Not (f = e) -> Explains f -> Better e f)
    (distinct : Not (selection = design))
    (selection_explains : Explains selection) :
    Not (Accept design) := by
  first | assumption | trivial | grind | solve_by_elim [darwin_undercuts_ibe] | (apply darwin_undercuts_ibe <;> assumption)

end Classics.Paley
