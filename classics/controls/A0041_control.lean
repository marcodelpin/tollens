/-
  NEGATIVE CONTROL for A0041 (was K14) - Spinoza, Ethics I: P7, P11 (God necessarily exists), P14 (God the only substance)

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): spinoza_p7 without "psr", spinoza_p11 without "god_conceivable", spinoza_p14 without "has_attribute", "by_attributes" or "whole_essence"; each has a countermodel in the file (whole_essence: in A0042), same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Modal

/-- A modal proposition: true or false at each possible world. -/
abbrev MProp (W : Type) := W -> Prop

/-- Validity: true at every world. -/
def Valid {W : Type} (p : MProp W) : Prop := forall w, p w

end Core.Modal

namespace Classics.Spinoza

open Core.Modal (MProp Valid)

/-! ### A0041 - Ethics I, P5, P7, P11, P14

  `T`: things that can be conceived (as in A0039, the domain does not say "exists"). `W`: ways
  the world could be conceived (possible worlds). `A`: attributes. `Ex x w`: x exists in w.
  `Substance x`, `HasAttr x a` ("the intellect perceives a as constituting the essence of
  x", Def. 4), `Conc x y` ("x is conceived through y"), `Produces y x` ("y is a cause of x"). -/

/-- Def. 1, "that of which the essence involves existence, or that of which the nature is only
    conceivable as existent", read as: exists in every world (validity of Core/Modal). A premise
    sits in this reading: the step from "its nature is only conceivable as existent" to "it
    exists", in every world and so in the actual one. Lean does not prove it. -/
def EssenceInvolvesExistence {T W : Type} (Ex : T -> W -> Prop) (x : T) : Prop := Valid (Ex x)

/-- Def. 6, God: "a substance consisting in infinite attributes"; "infinite" read as "every
    attribute", as in the proof of P14 ("of whom no attribute ... can be denied"). -/
def God {T A : Type} (Substance : T -> Prop) (HasAttr : T -> A -> Prop) (x : T) : Prop :=
  Substance x /\ forall a, HasAttr x a

/-- P5 (VALID) "There cannot exist in the universe two or more substances having the same
    nature or attribute." Premises: `by_attributes` (Spinoza's step from P4 and P1: with the
    modes set aside, two substances can only be told apart by their attributes, so substances
    with the same attributes are one) and `whole_essence` (two substances sharing one attribute
    share all of them: an attribute expresses the whole essence; Leibniz: "unless by attribute
    he means what contains the whole nature"). Neither is stated by Spinoza. -/
theorem spinoza_p5 {T A : Type} (Substance : T -> Prop) (HasAttr : T -> A -> Prop)
    (by_attributes : forall x y, Substance x -> Substance y ->
      (forall a, HasAttr x a <-> HasAttr y a) -> x = y)
    (whole_essence : forall x y a b, Substance x -> Substance y ->
      HasAttr x a -> HasAttr y a -> HasAttr x b -> HasAttr y b) :
    forall x y a, Substance x -> Substance y -> HasAttr x a -> HasAttr y a -> x = y := by
  intro x y a hx hy hxa hya
  exact by_attributes x y hx hy (fun b => Iff.intro
    (fun hxb => whole_essence x y a b hx hy hxa hya hxb)
    (fun hyb => whole_essence y x a b hy hx hya hxa hyb))

/-- P6, corollary (VALID) "a substance cannot be produced by anything external to itself", in
    Spinoza's own short form: an effect is conceived through its cause (`a4`, Ax. 4) and a
    substance is conceived through nothing but itself (`d3`, Def. 3). -/
theorem spinoza_p6_corollary {T : Type} (Substance : T -> Prop) (Conc Produces : T -> T -> Prop)
    (d3 : forall x y, Substance x -> Conc x y -> y = x)
    (a4 : forall x y, Produces y x -> Conc x y) :
    forall x y, Substance x -> Produces y x -> y = x :=
  fun x y hx hp => d3 x y hx (a4 x y hp)

/-- P7 (VALID) "Existence belongs to the nature of substances." Spinoza: substance cannot be
    produced by anything external (P6 corollary), "it must, therefore, be its own cause". The
    "therefore" needs `psr`: every thing has a cause (itself or another). It is not among the
    axioms; Spinoza states it later (1P8 second note, item 3; P11 second proof). `d1`: what is
    its own cause has an essence that involves existence (Def. 1). -/
theorem spinoza_p7 {T W : Type} (Substance : T -> Prop) (Conc Produces : T -> T -> Prop)
    (Ex : T -> W -> Prop)
    (d3 : forall x y, Substance x -> Conc x y -> y = x)
    (a4 : forall x y, Produces y x -> Conc x y)
    (psr : forall x, exists y, Produces y x)
    (d1 : forall x, Produces x x -> EssenceInvolvesExistence Ex x) :
    forall x, Substance x -> EssenceInvolvesExistence Ex x := by
  intro x hx
  cases psr x with
  | intro y hy =>
    have hyx : y = x := spinoza_p6_corollary Substance Conc Produces d3 a4 x y hx hy
    rw [hyx] at hy
    exact d1 x hy

/-- Ax. 7 "If a thing can be conceived as non-existing, its essence does not involve
    existence" is not an independent premise in this encoding: it follows from the reading of
    Def. 1 (`EssenceInvolvesExistence` = exists in every world). -/
theorem axiom7_follows {T W : Type} (Ex : T -> W -> Prop) :
    forall x, (exists w, Not (Ex x w)) -> Not (EssenceInvolvesExistence Ex x) := by
  intro x h hall
  cases h with
  | intro w hw => exact hw (hall w)

/-- P11, first proof (VALID) "God ... necessarily exists". Spinoza: "conceive, if possible,
    that God does not exist: then his essence does not involve existence [Ax. 7]. But this
    (Prop. vii.) is absurd." Premises: those of P7, Ax. 7 as Spinoza cites it (`a7`), and
    `god_conceivable`, which the proof needs and the text does not state: among the things that
    can be conceived there is a God (Def. 6 is satisfied). Lean reports `a7` unused: the
    conclusion comes from P7, Ax. 7 adds nothing here (`axiom7_follows`). -/
theorem spinoza_p11 {T W A : Type} (Substance : T -> Prop) (HasAttr : T -> A -> Prop)
    (Conc Produces : T -> T -> Prop) (Ex : T -> W -> Prop)
    (d3 : forall x y, Substance x -> Conc x y -> y = x)
    (a4 : forall x y, Produces y x -> Conc x y)
    (psr : forall x, exists y, Produces y x)
    (d1 : forall x, Produces x x -> EssenceInvolvesExistence Ex x)
    (a7 : forall x, (exists w, Not (Ex x w)) -> Not (EssenceInvolvesExistence Ex x))
    (god_conceivable : exists g, God Substance HasAttr g) (actual : W) :
    exists g, God Substance HasAttr g /\ EssenceInvolvesExistence Ex g /\ Ex g actual := by
  cases god_conceivable with
  | intro g hg =>
    have hne : EssenceInvolvesExistence Ex g :=
      spinoza_p7 Substance Conc Produces Ex d3 a4 psr d1 g hg.1
    exact Exists.intro g (And.intro hg (And.intro hne (hne actual)))

/-- P14 (VALID) "Besides God no substance can be granted or conceived." Spinoza: God has every
    attribute (Def. 6) and exists (P11); "if any substance besides God were granted, it would
    have to be explained by some attribute of God", and two substances would share an
    attribute, against P5. Premises: those of P5 (`by_attributes`, `whole_essence`),
    `has_attribute` (every substance has at least one attribute: not stated, needed for "it
    would have to be explained by some attribute") and `god_conceivable`. P7 and the necessity
    of God's existence are not used: only that there is a God. -/
theorem spinoza_p14 {T A : Type} (Substance : T -> Prop) (HasAttr : T -> A -> Prop)
    (by_attributes : forall x y, Substance x -> Substance y ->
      (forall a, HasAttr x a <-> HasAttr y a) -> x = y)
    (whole_essence : forall x y a b, Substance x -> Substance y ->
      HasAttr x a -> HasAttr y a -> HasAttr x b -> HasAttr y b)
    (has_attribute : forall x, Substance x -> exists a, HasAttr x a)
    (god_conceivable : exists g, God Substance HasAttr g) :
    exists g, God Substance HasAttr g /\ forall x, Substance x -> x = g := by
  cases god_conceivable with
  | intro g hg =>
    refine Exists.intro g (And.intro hg ?_)
    intro x hx
    cases has_attribute x hx with
    | intro a ha =>
      exact spinoza_p5 Substance HasAttr by_attributes whole_essence x g a hx hg.1 ha (hg.2 a)

/-- `psr` is decisive for P7. Model: one thing, a substance conceived only through itself,
    caused by nothing, existing in world `true` only (two worlds). Def. 3, Ax. 4 and Def. 1
    hold; the substance's essence does not involve existence. -/
theorem p7_needs_psr :
    (forall x y : Unit, (fun _ => True) x -> (fun a b => a = b) x y -> y = x) /\
    (forall x y : Unit, (fun _ _ => False) y x -> (fun a b => a = b) x y) /\
    (forall x : Unit, (fun _ _ => False) x x ->
      EssenceInvolvesExistence (fun (_ : Unit) (w : Bool) => w = true) x) /\
    Not (EssenceInvolvesExistence (fun (_ : Unit) (w : Bool) => w = true) ()) := by
  refine And.intro (fun x y _ h => h.symm) (And.intro (fun _ _ h => False.elim h)
    (And.intro (fun _ h => False.elim h) ?_))
  intro h
  exact Bool.noConfusion (h false)

/-- `god_conceivable` is decisive for P11. Model: one thing, a substance that causes itself
    and exists in every world, with attribute `true` but not `false`: P7's premises hold, and
    nothing has every attribute, so there is no God. -/
theorem p11_needs_god_conceivable :
    (forall x y : Unit, (fun _ => True) x -> (fun a b => a = b) x y -> y = x) /\
    (forall x y : Unit, (fun a b => a = b) y x -> (fun a b => a = b) x y) /\
    (forall x : Unit, exists y : Unit, (fun a b => a = b) y x) /\
    (forall x : Unit, (fun a b => a = b) x x ->
      EssenceInvolvesExistence (fun (_ : Unit) (_ : Unit) => True) x) /\
    Not (exists g : Unit, God (fun _ => True) (fun (_ : Unit) (a : Bool) => a = true) g) := by
  refine And.intro (fun x y _ h => h.symm) (And.intro (fun _ _ h => h.symm)
    (And.intro (fun x => Exists.intro x rfl) (And.intro (fun _ _ _ => trivial) ?_)))
  intro h
  cases h with
  | intro g hg => exact Bool.noConfusion (hg.2 false)

/-- `has_attribute` is decisive for P14. Model: two substances (`true`, `false`), one
    attribute; `true` has it (and is God), `false` has none. Substances with the same
    attributes are one, sharing an attribute is sharing all, there is a God; yet `false` is a
    second substance. -/
theorem p14_needs_has_attribute :
    (forall x y : Bool, (fun _ => True) x -> (fun _ => True) y ->
      (forall a : Unit, (fun (x : Bool) (_ : Unit) => x = true) x a <->
        (fun (x : Bool) (_ : Unit) => x = true) y a) -> x = y) /\
    (forall (x y : Bool) (a b : Unit), (fun _ => True) x -> (fun _ => True) y ->
      (fun (x : Bool) (_ : Unit) => x = true) x a -> (fun (x : Bool) (_ : Unit) => x = true) y a ->
      (fun (x : Bool) (_ : Unit) => x = true) x b -> (fun (x : Bool) (_ : Unit) => x = true) y b) /\
    (exists g : Bool, God (fun _ => True) (fun (x : Bool) (_ : Unit) => x = true) g) /\
    Not (exists g : Bool, God (fun _ => True) (fun (x : Bool) (_ : Unit) => x = true) g /\
      forall x : Bool, (fun _ => True) x -> x = g) := by
  refine And.intro ?_ (And.intro (fun _ _ _ _ _ _ _ hy _ => hy)
    (And.intro (Exists.intro true (And.intro trivial (fun _ => rfl))) ?_))
  . intro x y _ _ h
    cases x with
    | true => exact ((h ()).mp rfl).symm
    | false =>
      cases y with
      | false => rfl
      | true => exact (h ()).mpr rfl
  . intro h
    cases h with
    | intro g hg =>
      have h1 : true = g := hg.2 true trivial
      have h2 : false = g := hg.2 false trivial
      exact Bool.noConfusion (h1.trans h2.symm)

/-- `by_attributes` is decisive for P14. Model: two substances, both with the one attribute
    (both are God). Sharing an attribute is sharing all, every substance has an attribute,
    there is a God; the two are not one. -/
theorem p14_needs_by_attributes :
    (forall (x y : Bool) (a b : Unit), (fun _ => True) x -> (fun _ => True) y ->
      (fun (_ : Bool) (_ : Unit) => True) x a -> (fun (_ : Bool) (_ : Unit) => True) y a ->
      (fun (_ : Bool) (_ : Unit) => True) x b -> (fun (_ : Bool) (_ : Unit) => True) y b) /\
    (forall x : Bool, (fun _ => True) x -> exists a : Unit, (fun (_ : Bool) (_ : Unit) => True) x a) /\
    (exists g : Bool, God (fun _ => True) (fun (_ : Bool) (_ : Unit) => True) g) /\
    Not (exists g : Bool, God (fun _ => True) (fun (_ : Bool) (_ : Unit) => True) g /\
      forall x : Bool, (fun _ => True) x -> x = g) := by
  refine And.intro (fun _ _ _ _ _ _ _ _ _ => trivial)
    (And.intro (fun _ _ => Exists.intro () trivial)
    (And.intro (Exists.intro true (And.intro trivial (fun _ => trivial))) ?_))
  intro h
  cases h with
  | intro g hg =>
    have h1 : true = g := hg.2 true trivial
    have h2 : false = g := hg.2 false trivial
    exact Bool.noConfusion (h1.trans h2.symm)

/-- K14's premises are CONSISTENT: one thing, a substance with every attribute (God), conceived
    through itself, its own cause, existing in every world. -/
theorem spinoza_premises_consistent :
    (forall x y : Unit, (fun _ => True) x -> (fun a b => a = b) x y -> y = x) /\
    (forall x y : Unit, (fun a b => a = b) y x -> (fun a b => a = b) x y) /\
    (forall x : Unit, exists y : Unit, (fun a b => a = b) y x) /\
    (forall x : Unit, (fun a b => a = b) x x ->
      EssenceInvolvesExistence (fun (_ : Unit) (_ : Unit) => True) x) /\
    (forall x y : Unit, (fun _ => True) x -> (fun _ => True) y ->
      (forall a : Unit, (fun (_ : Unit) (_ : Unit) => True) x a <->
        (fun (_ : Unit) (_ : Unit) => True) y a) -> x = y) /\
    (forall x : Unit, (fun _ => True) x -> exists a : Unit, (fun (_ : Unit) (_ : Unit) => True) x a) /\
    (exists g : Unit, God (fun _ => True) (fun (_ : Unit) (_ : Unit) => True) g) := by
  refine And.intro (fun x y _ h => h.symm) (And.intro (fun _ _ h => h.symm)
    (And.intro (fun x => Exists.intro x rfl) (And.intro (fun _ _ _ => trivial)
    (And.intro (fun _ _ _ _ _ => rfl) (And.intro (fun _ _ => Exists.intro () trivial)
    (Exists.intro () (And.intro trivial (fun _ => trivial))))))))

theorem spinoza_p7_twin {T W : Type} (Substance : T -> Prop) (Conc Produces : T -> T -> Prop)
    (Ex : T -> W -> Prop)
    (d3 : forall x y, Substance x -> Conc x y -> y = x)
    (a4 : forall x y, Produces y x -> Conc x y)
    (psr : forall x, exists y, Produces y x)
    (d1 : forall x, Produces x x -> EssenceInvolvesExistence Ex x) :
    forall x, Substance x -> EssenceInvolvesExistence Ex x := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p7] | (apply spinoza_p7 <;> assumption)

theorem spinoza_p11_twin {T W A : Type} (Substance : T -> Prop) (HasAttr : T -> A -> Prop)
    (Conc Produces : T -> T -> Prop) (Ex : T -> W -> Prop)
    (d3 : forall x y, Substance x -> Conc x y -> y = x)
    (a4 : forall x y, Produces y x -> Conc x y)
    (psr : forall x, exists y, Produces y x)
    (d1 : forall x, Produces x x -> EssenceInvolvesExistence Ex x)
    (a7 : forall x, (exists w, Not (Ex x w)) -> Not (EssenceInvolvesExistence Ex x))
    (god_conceivable : exists g, God Substance HasAttr g) (actual : W) :
    exists g, God Substance HasAttr g /\ EssenceInvolvesExistence Ex g /\ Ex g actual := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p11] | (apply spinoza_p11 <;> assumption)

theorem spinoza_p14_twin {T A : Type} (Substance : T -> Prop) (HasAttr : T -> A -> Prop)
    (by_attributes : forall x y, Substance x -> Substance y ->
      (forall a, HasAttr x a <-> HasAttr y a) -> x = y)
    (whole_essence : forall x y a b, Substance x -> Substance y ->
      HasAttr x a -> HasAttr y a -> HasAttr x b -> HasAttr y b)
    (has_attribute : forall x, Substance x -> exists a, HasAttr x a)
    (god_conceivable : exists g, God Substance HasAttr g) :
    exists g, God Substance HasAttr g /\ forall x, Substance x -> x = g := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p14] | (apply spinoza_p14 <;> assumption)

theorem spinoza_p5_twin {T A : Type} (Substance : T -> Prop) (HasAttr : T -> A -> Prop)
    (by_attributes : forall x y, Substance x -> Substance y ->
      (forall a, HasAttr x a <-> HasAttr y a) -> x = y)
    (whole_essence : forall x y a b, Substance x -> Substance y ->
      HasAttr x a -> HasAttr y a -> HasAttr x b -> HasAttr y b) :
    forall x y a, Substance x -> Substance y -> HasAttr x a -> HasAttr y a -> x = y := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p5] | (apply spinoza_p5 <;> assumption)

-- CONTROL A0041.1 spinoza_p7: drop premise "psr" (p7_needs_psr is a countermodel)
theorem p7_control_psr {T W : Type} (Substance : T -> Prop) (Conc Produces : T -> T -> Prop)
    (Ex : T -> W -> Prop)
    (d3 : forall x y, Substance x -> Conc x y -> y = x)
    (a4 : forall x y, Produces y x -> Conc x y)
    (d1 : forall x, Produces x x -> EssenceInvolvesExistence Ex x) :
    forall x, Substance x -> EssenceInvolvesExistence Ex x := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p7] | (apply spinoza_p7 <;> assumption)

-- CONTROL A0041.2 spinoza_p11: drop premise "god_conceivable" (p11_needs_god_conceivable is a countermodel)
theorem p11_control_god_conceivable {T W A : Type} (Substance : T -> Prop) (HasAttr : T -> A -> Prop)
    (Conc Produces : T -> T -> Prop) (Ex : T -> W -> Prop)
    (d3 : forall x y, Substance x -> Conc x y -> y = x)
    (a4 : forall x y, Produces y x -> Conc x y)
    (psr : forall x, exists y, Produces y x)
    (d1 : forall x, Produces x x -> EssenceInvolvesExistence Ex x)
    (a7 : forall x, (exists w, Not (Ex x w)) -> Not (EssenceInvolvesExistence Ex x))
     (actual : W) :
    exists g, God Substance HasAttr g /\ EssenceInvolvesExistence Ex g /\ Ex g actual := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p11] | (apply spinoza_p11 <;> assumption)

-- CONTROL A0041.3 spinoza_p14: drop premise "has_attribute" (p14_needs_has_attribute is a countermodel)
theorem p14_control_has_attribute {T A : Type} (Substance : T -> Prop) (HasAttr : T -> A -> Prop)
    (by_attributes : forall x y, Substance x -> Substance y ->
      (forall a, HasAttr x a <-> HasAttr y a) -> x = y)
    (whole_essence : forall x y a b, Substance x -> Substance y ->
      HasAttr x a -> HasAttr y a -> HasAttr x b -> HasAttr y b)
    (god_conceivable : exists g, God Substance HasAttr g) :
    exists g, God Substance HasAttr g /\ forall x, Substance x -> x = g := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p14] | (apply spinoza_p14 <;> assumption)

-- CONTROL A0041.4 spinoza_p14: drop premise "by_attributes" (p14_needs_by_attributes is a countermodel)
theorem p14_control_by_attributes {T A : Type} (Substance : T -> Prop) (HasAttr : T -> A -> Prop)
    (whole_essence : forall x y a b, Substance x -> Substance y ->
      HasAttr x a -> HasAttr y a -> HasAttr x b -> HasAttr y b)
    (has_attribute : forall x, Substance x -> exists a, HasAttr x a)
    (god_conceivable : exists g, God Substance HasAttr g) :
    exists g, God Substance HasAttr g /\ forall x, Substance x -> x = g := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p14] | (apply spinoza_p14 <;> assumption)

-- CONTROL A0041.5 spinoza_p14: drop premise "whole_essence" (leibniz_p14_fails, A0042, is a countermodel)
theorem p14_control_whole_essence {T A : Type} (Substance : T -> Prop) (HasAttr : T -> A -> Prop)
    (by_attributes : forall x y, Substance x -> Substance y ->
      (forall a, HasAttr x a <-> HasAttr y a) -> x = y)
    (has_attribute : forall x, Substance x -> exists a, HasAttr x a)
    (god_conceivable : exists g, God Substance HasAttr g) :
    exists g, God Substance HasAttr g /\ forall x, Substance x -> x = g := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p14] | (apply spinoza_p14 <;> assumption)

end Classics.Spinoza
