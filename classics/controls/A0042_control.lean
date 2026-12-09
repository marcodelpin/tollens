/-
  NEGATIVE CONTROL for A0042 (was K15) - Leibniz's objection to Ethics I P5: two substances sharing one attribute

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the model with an added premise it violates (P5; "whole_essence"; P14 in the variant with a God), same generic proof.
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

/-! ### A0042 - Leibniz's objection to P5

  Leibniz, on P5: "two substances can be distinguished by their attributes and still have
  some attribute in common, provided they also have some of their own"; his example: the
  attributes of one are c, d, of the other d, e. The model below is that example, with
  `true` the first substance and `false` the second. -/

/-- The three attributes of Leibniz's example. -/
inductive LAttr where
  | c
  | d
  | e

/-- Leibniz's example: substance `true` has c and d, substance `false` has d and e. -/
def leibnizHas : Bool -> LAttr -> Prop
  | true, LAttr.c => True
  | true, LAttr.d => True
  | false, LAttr.d => True
  | false, LAttr.e => True
  | _, _ => False

/-- A0042 (CONSISTENT) Leibniz's model: both things are substances, each has an attribute,
    substances with the same attributes are one (so the two are told apart by their attributes,
    as Spinoza's proof of P5 requires), and they share the attribute d: P5 fails. -/
theorem leibniz_model :
    (forall x y : Bool, (fun _ => True) x -> (fun _ => True) y ->
      (forall a, leibnizHas x a <-> leibnizHas y a) -> x = y) /\
    (forall x : Bool, (fun _ => True) x -> exists a, leibnizHas x a) /\
    Not (forall (x y : Bool) (a : LAttr), (fun _ => True) x -> (fun _ => True) y ->
      leibnizHas x a -> leibnizHas y a -> x = y) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro x y _ _ h
    cases x with
    | true =>
      cases y with
      | true => rfl
      | false => exact False.elim ((h LAttr.c).mp trivial)
    | false =>
      cases y with
      | false => rfl
      | true => exact False.elim ((h LAttr.e).mp trivial)
  . intro x _
    cases x with
    | true => exact Exists.intro LAttr.c trivial
    | false => exact Exists.intro LAttr.d trivial
  . intro h
    exact Bool.noConfusion (h true false LAttr.d trivial trivial trivial trivial)

/-- The attributes of the P14 variant: God (`true`) has c, d and e, the other substance
    (`false`) only d. -/
def leibnizGodHas : Bool -> LAttr -> Prop
  | true, _ => True
  | false, LAttr.d => True
  | false, _ => False

/-- A0042 (CONSISTENT) The same objection against P14: a God with every attribute and a second
    substance with the attribute d only. They are told apart by their attributes, every
    substance has an attribute, there is a God; yet God is not the only substance. -/
theorem leibniz_p14_fails :
    (forall x y : Bool, (fun _ => True) x -> (fun _ => True) y ->
      (forall a, leibnizGodHas x a <-> leibnizGodHas y a) -> x = y) /\
    (forall x : Bool, (fun _ => True) x -> exists a, leibnizGodHas x a) /\
    (exists g : Bool, God (fun _ => True) leibnizGodHas g) /\
    Not (exists g : Bool, God (fun _ => True) leibnizGodHas g /\
      forall x : Bool, (fun _ => True) x -> x = g) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro x y _ _ h
    cases x with
    | true =>
      cases y with
      | true => rfl
      | false => exact False.elim ((h LAttr.c).mp trivial)
    | false =>
      cases y with
      | false => rfl
      | true => exact False.elim ((h LAttr.c).mpr trivial)
  . intro x _
    exact Exists.intro LAttr.d (by cases x <;> exact trivial)
  . exact Exists.intro true (And.intro trivial (fun _ => trivial))
  . intro h
    cases h with
    | intro g hg =>
      have h1 : true = g := hg.2 true trivial
      have h2 : false = g := hg.2 false trivial
      exact Bool.noConfusion (h1.trans h2.symm)

/-- The premise that blocks Leibniz's model is `whole_essence` ("each attribute expresses the
    whole essence"): in the model, the two substances share d, and `whole_essence` would give
    the second substance the attribute c, which it lacks. -/
theorem whole_essence_blocks_leibniz :
    Not (forall (x y : Bool) (a b : LAttr), (fun _ => True) x -> (fun _ => True) y ->
      leibnizHas x a -> leibnizHas y a -> leibnizHas x b -> leibnizHas y b) :=
  fun h => h true false LAttr.d LAttr.c trivial trivial trivial trivial trivial

theorem leibniz_p5_with_whole_essence_twin (by_attributes : forall x y : Bool, (fun _ => True) x -> (fun _ => True) y ->
      (forall a, leibnizHas x a <-> leibnizHas y a) -> x = y)
    (whole_essence : (forall (x y : Bool) (a b : LAttr), (fun _ => True) x -> (fun _ => True) y ->
      leibnizHas x a -> leibnizHas y a -> leibnizHas x b -> leibnizHas y b)) :
    (forall (x y : Bool) (a : LAttr), (fun _ => True) x -> (fun _ => True) y ->
      leibnizHas x a -> leibnizHas y a -> x = y) := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p5] | (apply spinoza_p5 <;> assumption)

theorem leibniz_p14_with_whole_essence_twin (by_attributes : forall x y : Bool, (fun _ => True) x -> (fun _ => True) y ->
      (forall a, leibnizGodHas x a <-> leibnizGodHas y a) -> x = y)
    (whole_essence : (forall (x y : Bool) (a b : LAttr), (fun _ => True) x -> (fun _ => True) y ->
      leibnizGodHas x a -> leibnizGodHas y a -> leibnizGodHas x b -> leibnizGodHas y b))
    (has_attribute : forall x : Bool, (fun _ => True) x -> exists a, leibnizGodHas x a)
    (god_conceivable : exists g : Bool, God (fun _ => True) leibnizGodHas g) :
    (exists g : Bool, God (fun _ => True) leibnizGodHas g /\
      forall x : Bool, (fun _ => True) x -> x = g) := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p14] | (apply spinoza_p14 <;> assumption)

-- CONTROL A0042.1 the model with P5 added (leibniz_model: the two substances share d)
theorem leibniz_control_p5 :
    (forall (x y : Bool) (a : LAttr), (fun _ => True) x -> (fun _ => True) y ->
      leibnizHas x a -> leibnizHas y a -> x = y) := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p5] | (apply spinoza_p5 <;> assumption)

-- CONTROL A0042.2 the model with "whole_essence" added (whole_essence_blocks_leibniz: the second substance lacks c)
theorem leibniz_control_whole_essence :
    (forall (x y : Bool) (a b : LAttr), (fun _ => True) x -> (fun _ => True) y ->
      leibnizHas x a -> leibnizHas y a -> leibnizHas x b -> leibnizHas y b) := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p5] | (apply spinoza_p5 <;> assumption)

-- CONTROL A0042.3 the P14 variant with P14 added (leibniz_p14_fails: God is not the only substance)
theorem leibniz_control_p14 :
    (exists g : Bool, God (fun _ => True) leibnizGodHas g /\
      forall x : Bool, (fun _ => True) x -> x = g) := by
  first | assumption | trivial | grind | solve_by_elim [spinoza_p14] | (apply spinoza_p14 <;> assumption)

end Classics.Spinoza
