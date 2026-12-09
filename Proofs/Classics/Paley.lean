import Proofs.Core.Regress

/-
  Classic arguments - the design argument: Paley's watch (Natural Theology, 1802, ch. 1-3),
  read as a deduction and as an inference to the best explanation, with Darwin's natural
  selection (On the Origin of Species, 1859, ch. 4 and 6) as a rival explanation of
  adaptation, and Hume's objections (Dialogues concerning Natural Religion, 1779, Parts II-VIII).

  Our verdicts:
  - A0047 Paley as a deduction: VALID. "Whatever shows adaptation of parts to an end has a
    designer" (`design_principle`) and "nature shows it" (`nature_adapted`) give "nature has a
    designer" (`paley_deductive_valid`). The universal premise is the contested one, and it is
    decisive: the watch alone does not carry the conclusion to nature, a countermodel where the
    watch is designed and the adapted eye is not (`paley_needs_design_principle`);
    `nature_adapted` is decisive too (`paley_needs_nature_adapted`).
  - A0048 Paley as an inference to the best explanation: VALID with the premise that design
    explains adaptation better than every other candidate (`paley_ibe_valid`). With Darwin's
    natural selection as a candidate that explains adaptation at least as well, INVALID: a
    countermodel in which the inference rule, "design explains" and "selection explains" hold
    and design is not accepted (`paley_ibe_darwin_countermodel`); in the "only if" reading of the
    rule, such a rival blocks the acceptance of design (`darwin_undercuts_ibe`, VALID). Before a
    rival is on the list the premises have a model (`paley_ibe_premises_consistent`).
  - A0049 Hume: the same premises are CONSISTENT with many designers (`hume_many_designers`,
    Part V: "why may not several deities combine") and with an imperfect designer
    (`hume_imperfect_designer`, Part V: "the first rude essay of some infant deity"): uniqueness
    and perfection need premises the argument does not contain. If the designer's mind itself
    shows adaptation (Part V, "a mind like the human"), the universal premise of A0047 gives the
    designer a designer: with "no infinite regress" the premises are INCONSISTENT
    (`hume_designer_regress_inconsistent`, Part IV), without it an infinite chain of designers is
    a model (`hume_designer_regress_model`). The world as an animal or a vegetable (Parts VI-VII)
    is reported on the page, as an earlier rival candidate in the sense of A0048.

  Sources (checked 2026-12-07):
  - W. Paley, Natural Theology (1802), ch. 1 "State of the argument", ch. 2 "State of the
    argument continued", ch. 3 "Application of the argument", ch. 23. Internet Archive,
    https://archive.org/details/naturaltheologyo1802pale
  - D. Hume, Dialogues concerning Natural Religion (1779), Parts II, IV, V, VI, VII, VIII. Project
    Gutenberg eBook 4583, https://www.gutenberg.org/ebooks/4583
  - C. Darwin, On the Origin of Species (1859, first edition), ch. 4 "Natural selection" and
    ch. 6 "Difficulties on theory". Project Gutenberg eBook 1228,
    https://www.gutenberg.org/ebooks/1228
  - D. Ratzsch and J. Koperski, "Teleological Arguments for God's Existence", Stanford
    Encyclopedia of Philosophy, Sec. 2.1 (Schema 1, Humean objections), 2.2 (Schema 2, Paley),
    2.3 (Schema 3, inference to the best explanation), 3 (alternative explanation),
    https://plato.stanford.edu/entries/teleological-arguments/

  Main declarations: A0047 paley_deductive_valid (VALID), paley_needs_design_principle,
  paley_needs_nature_adapted (countermodels); A0048 paley_ibe_valid (VALID),
  paley_ibe_darwin_countermodel (countermodel), darwin_undercuts_ibe (VALID),
  paley_ibe_premises_consistent (model); A0049 hume_many_designers, hume_imperfect_designer
  (models), hume_designer_regress_inconsistent (INCONSISTENT), hume_designer_regress_model
  (model).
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

/-! ### A0049 - Hume: many designers, an imperfect designer, a designer of the designer

  Philo, Part V: "what shadow of an argument ... can you produce, from your hypothesis, to prove
  the unity of the Deity? A great number of men join in building a house or ship ... why may
  not several deities combine in contriving and framing a world?"; "This world ... was only the
  first rude essay of some infant deity, who afterwards abandoned it, ashamed of his lame
  performance"; "you have no reason, on your theory, for ascribing perfection to the Deity".
  `Designs a x`: agent a designed x; "x has a designer" is `exists a, Designs a x`. -/

/-- Designers in the first model: two agents, each a designer of nature. -/
def twoDesign : Bool -> Unit -> Prop := fun _ _ => True

/-- A0049, many designers (CONSISTENT) Nature (`()`) is adapted, the universal premise of A0047
    holds (every adapted thing has a designer), and nature has two distinct designers: the
    premises do not give a unique designer. -/
theorem hume_many_designers :
    (forall x : Unit, (fun _ : Unit => True) x -> exists a : Bool, twoDesign a x) /\
    (fun _ : Unit => True) () /\
    (exists a b : Bool, Not (a = b) /\ twoDesign a () /\ twoDesign b ()) /\
    Not (forall a b : Bool, twoDesign a () -> twoDesign b () -> a = b) := by
  refine And.intro (fun _ _ => Exists.intro true trivial) (And.intro trivial ?_)
  refine And.intro ?_ ?_
  . exact Exists.intro true (Exists.intro false
      (And.intro (fun h => Bool.noConfusion h) (And.intro trivial trivial)))
  . intro h
    exact Bool.noConfusion (h true false trivial trivial)

/-- Perfection in the second model: no agent is perfect. -/
def nonePerfect : Unit -> Prop := fun _ => False

/-- A0049, an imperfect designer (CONSISTENT) One designer, who designs nature and is not
    perfect. The universal premise of A0047 holds, nature is adapted, every designer of nature is
    imperfect: the premises do not give a perfect designer. Paley agrees that imperfection does
    not bear on design (ch. 1, II: "It is not necessary that a machine be perfect, in order to
    shew with what design it was made"); by the same token design does not bear on perfection. -/
theorem hume_imperfect_designer :
    (forall x : Unit, (fun _ : Unit => True) x -> exists a : Unit, (fun _ _ : Unit => True) a x) /\
    (fun _ : Unit => True) () /\
    (forall a : Unit, (fun _ _ : Unit => True) a () -> Not (nonePerfect a)) /\
    Not (exists a : Unit, (fun _ _ : Unit => True) a () /\ nonePerfect a) := by
  refine And.intro (fun _ _ => Exists.intro () trivial) (And.intro trivial ?_)
  refine And.intro (fun _ _ h => h) ?_
  intro h
  cases h with
  | intro _ ha => exact ha.2

/-- A0049, a designer of the designer (INCONSISTENT) Philo, Part IV: "a mental world, or universe
    of ideas, requires a cause as much, as does a material world"; Part V: the cause is "a mind
    like the human" ("the liker the better"). Premises: `design_principle` (A0047, with designers
    named); `nature_adapted`; `mind_adapted` (every designer shows adaptation of parts to an end,
    as a mind like the human does); `no_regress` (no infinite regress of designers, stated as
    well-foundedness, as in Proofs/Core/Regress.lean). Together they imply False: the first
    designer would need a designer. The defender must restrict the universal premise or deny
    that the designer's mind is adapted in the same sense. -/
theorem hume_designer_regress_inconsistent {U : Type} (Adapted : U -> Prop)
    (Designs : U -> U -> Prop) (nature : U)
    (design_principle : forall x, Adapted x -> exists a, Designs a x)
    (nature_adapted : Adapted nature)
    (mind_adapted : forall a x, Designs a x -> Adapted a)
    (no_regress : WellFounded Designs) : False := by
  cases design_principle nature nature_adapted with
  | intro a ha =>
    cases Core.Regress.wf_min no_regress (fun y => exists x, Designs y x)
        (Exists.intro a (Exists.intro nature ha)) with
    | intro m hm =>
      cases hm.1 with
      | intro x hx =>
        cases design_principle m (mind_adapted m x hx) with
        | intro b hb => exact hm.2 b hb (Exists.intro m hb)

/-- A0049, an infinite chain of designers (CONSISTENT) Philo, Part IV: "this ideal world must rest
    upon some other; and so on, without end". Things are the natural numbers, n + 1 designs n,
    everything is adapted: the universal premise, `nature_adapted` (nature = 0) and
    `mind_adapted` hold, and "no infinite regress" fails (`succ_chain_not_wf`, Core). -/
theorem hume_designer_regress_model :
    (forall x : Nat, (fun _ : Nat => True) x -> exists a : Nat, a = x + 1) /\
    (fun _ : Nat => True) 0 /\
    (forall a x : Nat, a = x + 1 -> (fun _ : Nat => True) a) /\
    Not (WellFounded (fun (y x : Nat) => y = x + 1)) :=
  And.intro (fun x _ => Exists.intro (x + 1) rfl)
    (And.intro trivial (And.intro (fun _ _ _ => trivial) Core.Regress.succ_chain_not_wf))

end Classics.Paley
