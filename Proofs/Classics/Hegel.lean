import Proofs.Classics.Kant
import Proofs.Core.Verdicts
import Proofs.Core.Paraconsistent

/-
  Classic arguments - Hegel: the "empty formalism" objection to Kant's moral law
  (Philosophy of Right, par. 135, remark) and contradiction (Science of Logic, Doctrine of
  Essence, Remark 3 on contradiction), read with Priest's paraconsistent logic LP.

  INTERPRETIVE CAVEAT. Most of Hegel is not written as premise-conclusion arguments. Only two
  claims are formalized here, each in the shape that the secondary literature itself gives
  it, and that choice is an interpretation: other readings exist and are named below.
  - A0057 follows Freyenhagen (2011), who distils the remark to par. 135 into three claims (no
    immanent doctrine of duties; no criterion for testing duties; false positives: immoral
    maxims can pass the universalization test). Only the third and its repair are
    formalized, on the encoding of A0036 (practical contradiction). Kantian replies (the reply that
    the agent who uses an institution already accepts it; the logical and practical
    contradiction readings, Freyenhagen's note 26) are reported, not refuted.
  - A0058 follows Priest's dialetheic reading of Hegel (Priest 1989, reported in SEP "Hegel's
    Dialectics", Sec. 4). Many interpreters deny that Hegel's contradictions are
    contradictions in the logical sense (Wandschneider 2010, Inoue 2014, Duesing 2010,
    reported in the same section); d'Agostini 2021 reads Hegel as accepting some true
    conjunctions of contradictories without either conjunct being true (SEP "Dialetheism",
    Sec. 2.1). A0058 shows only what the two logics allow; it does not decide which reading of
    Hegel is right.

  No machine-checked formalization of the empty formalism objection or of Hegel on
  contradiction was found (searches in classics/README.md). K31's LP countermodel to explosion is the
  one published in SEP "Paraconsistent Logic", Sec. 3.6 (assign b to p and f to q): Lean
  reproduces it. A0057 is new formal work.

  Sources (checked 2026-12-07):
  - G. W. F. Hegel, Grundlinien der Philosophie des Rechts (1820), par. 135 and remark; tr.
    S. W. Dyde, Hegel's Philosophy of Right (London 1896), pp. 128-129, Internet Archive,
    https://archive.org/details/cu31924014578979 ("The rule that there should be no private
    property contains of itself no contradiction ... Only if it is really fixed and assumed
    that private property and human life should exist and be respected, is it a contradiction
    to commit theft or murder")
  - F. Freyenhagen, "Empty, Useless, and Dangerous? Recent Kantian Replies to the Empty
    Formalism Objection", Bulletin of the Hegel Society of Great Britain 63 (2011) 163-186 (Hegel Bulletin 32),
    https://doi.org/10.1017/S0263523200000215 (Sec. I, the three claims; Sec. II, the deposit
    example and the Kantian reply)
  - G. W. F. Hegel, Wissenschaft der Logik, Book II, ch. 2, C, Anmerkung 3, Project Gutenberg
    eBook 6729, https://www.gutenberg.org/ebooks/6729 ("Alle Dinge sind an sich selbst
    widersprechend"; motion "der daseyende Widerspruch selbst")
  - J. E. Maybee, "Hegel's Dialectics", Stanford Encyclopedia of Philosophy, Sec. 4,
    https://plato.stanford.edu/entries/hegel-dialectics/ (Popper's objection from explosion;
    Priest 1989 "Dialectic and dialetheic", Science and Society 53, 388-415,
    https://doi.org/10.1177/003682378905300401, not read directly)
  - G. Priest and F. Berto, "Dialetheism", Stanford Encyclopedia of Philosophy, Sec. 2.1,
    https://plato.stanford.edu/entries/dialetheism/
  - G. Priest, K. Tanaka and Z. Weber, "Paraconsistent Logic", Stanford Encyclopedia of
    Philosophy, Sec. 3.6, https://plato.stanford.edu/entries/logic-paraconsistent/ (LP, Priest
    1979, https://doi.org/10.1007/BF00258428)

  Main declarations: A0057 no_property_passes (CONSISTENT), theft_passes_test (CONSISTENT, the
  false positive), theft_prohibited_with_property (VALID with the content premises),
  theft_description_changes_verdict (model, link with A0038); A0058 explosion_classical (VALID),
  bivalent_no_contradiction, lp_contradiction_without_explosion (CONSISTENT model),
  lp_contradiction_designated, lp_explodes_without_gluts (VALID).
-/

namespace Classics.Hegel

open Classics.Kant (Maxim Universal SelfDefeating FUL LyingPromise lying_promise_prohibited)
open Core.Paraconsistent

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

/-! ### A0058 - Contradiction: explosion in classical logic, none in LP

  Hegel: "Alle Dinge sind an sich selbst widersprechend"; motion is "der daseyende
  Widerspruch selbst". Popper's objection (as reported by the SEP): a true contradiction
  entails every claim, so a theory that admits one rules out nothing. Priest's reply: that
  inference presupposes that nothing is both true and false. LP below: three values, `t`
  (true only), `b` (both true and false), `f` (false only); `t` and `b` are designated (the
  values valid inferences preserve); negation swaps `t` and `f` and fixes `b`. The semantics is
  in Proofs/Core/Paraconsistent.lean (shared with A0081-A0082). -/

/-- A0058 (VALID) Explosion in classical logic (Lean's own): from p and not p, any q. It is
    `inconsistent_entails` of Proofs/Core/Verdicts.lean. -/
theorem explosion_classical (p q : Prop) (hp : p) (hnp : Not p) : q :=
  Core.Verdicts.inconsistent_entails (claims := p /\ Not p) (fun h => h.2 h.1) q (And.intro hp hnp)

/-- In two-valued semantics no sentence and its negation are both true. -/
theorem bivalent_no_contradiction (v : Bool) : Not (v = true /\ (!v) = true) := by
  cases v with
  | false => intro h; exact Bool.noConfusion h.1
  | true => intro h; exact Bool.noConfusion h.2

/-- A0058 (CONSISTENT, the LP countermodel to explosion) Valuation p := b, q := f: p and not p are
    both designated, q is not. A contradiction holds without everything holding. This is the
    countermodel published in SEP "Paraconsistent Logic" (Sec. 3.6): "we assign b to p and f
    to q". -/
theorem lp_contradiction_without_explosion :
    LP.designated LP.b /\ LP.designated (LP.neg LP.b) /\ Not (LP.designated LP.f) :=
  And.intro trivial (And.intro trivial (fun h => h))

/-- A0058 The conjunction "p and not p" itself is designated when p is b. -/
theorem lp_contradiction_designated : LP.designated (LP.conj LP.b (LP.neg LP.b)) :=
  trivial

/-- A0058 (VALID with the premise "no gluts") If p takes only the classical values t or f, then
    p and not p are never both designated: explosion holds vacuously. The premise `no_glut`
    is decisive (`lp_contradiction_without_explosion` drops it): this is Priest's point that
    Popper's argument presupposes the law of non-contradiction. -/
theorem lp_explodes_without_gluts (p : LP) (q : Prop) (no_glut : Not (p = LP.b))
    (hp : LP.designated p) (hnp : LP.designated (LP.neg p)) : q := by
  cases p with
  | t => exact False.elim hnp
  | b => exact False.elim (no_glut rfl)
  | f => exact False.elim hp

end Classics.Hegel
