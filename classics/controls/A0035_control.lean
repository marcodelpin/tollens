/-
  NEGATIVE CONTROL for A0035 (was K8) - Hume, Dialogues concerning Natural Religion, Part IX: infinite succession, the whole and its parts, the material universe

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): for each model an added premise the model violates (the regress premise for (a), the general composition law for (b), "the necessary being is not material" for (c)), same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Regress

/-- A well-founded relation has a minimal element in every non-empty collection. -/
theorem wf_min {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) (S : A -> Prop)
    (h : exists a, S a) : exists m, S m /\ forall y, R y m -> Not (S y) := by
  apply Classical.byContradiction
  intro hno
  have none : forall x, Not (S x) := fun x =>
    WellFounded.induction (C := fun x => Not (S x)) wf x
      (fun z ih hz => hno (Exists.intro z (And.intro hz (fun y hy hSy => ih y hy hSy))))
  cases h with
  | intro a ha => exact none a ha

/-- A well-founded relation is irreflexive: nothing precedes itself. -/
theorem wf_irrefl {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) :
    forall x, Not (R x x) := fun x =>
  WellFounded.induction (C := fun x => Not (R x x)) wf x (fun z ih hz => ih z hz hz)

end Core.Regress

namespace Core.Modal

/-- A modal proposition: true or false at each possible world. -/
abbrev MProp (W : Type) := W -> Prop

/-- Validity: true at every world. -/
def Valid {W : Type} (p : MProp W) : Prop := forall w, p w

end Core.Modal

namespace Classics.Aquinas

open Core.Modal (MProp Valid)

/-! ### A lemma on well-founded relations

  "No infinite regress" is stated as WELL-FOUNDEDNESS of the relation "y moves x" (or "y
  causes the necessity of x"): every non-empty collection has a member with no predecessor
  in the collection. Lean's `WellFounded` is a premise of each theorem, never built in.
  The two lemmas are proved once in Proofs/Core/Regress.lean and keep their names here. -/

/-- A well-founded relation has a minimal element in every non-empty collection. -/
theorem wf_min {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) (S : A -> Prop)
    (h : exists a, S a) : exists m, S m /\ forall y, R y m -> Not (S y) :=
  Core.Regress.wf_min wf S h

/-! ### A0033 - Prima via (the argument from motion) -/

/-- x is moved: something moves x. `moves y x` reads "y puts x in motion". -/
def Moved {T : Type} (moves : T -> T -> Prop) (x : T) : Prop := exists y, moves y x

/-- A first mover: it moves something and is put in motion by no other ("primum movens, quod
    a nullo movetur"). -/
def FirstMover {T : Type} (moves : T -> T -> Prop) (m : T) : Prop :=
  (exists x, moves m x) /\ Not (Moved moves m)

/-- A0033 (VALID) Prima via. From "no infinite regress of movers" (well-foundedness of "moves")
    and "something is moved" (certum est ... aliqua moveri), a first mover exists: a mover
    put in motion by no other. Text: ST I q.2 a.3 co. Our verdict, new formal work (no
    published machine-checked version found). Proof: among the things that move something,
    take a minimal one for "moves"; whatever moved it would itself be a mover, hence it has
    no mover. The premise "moved by another" is NOT needed once the regress premise is
    well-foundedness: it follows from it (`prima_via_by_another_follows`). In Aquinas it is
    what generates the series; in this reading the regress premise carries the weight. -/
theorem prima_via_valid {T : Type} (moves : T -> T -> Prop)
    (no_regress : WellFounded moves) (something_moved : exists x, Moved moves x) :
    exists m, FirstMover moves m := by
  cases something_moved with
  | intro a ha =>
    cases ha with
    | intro b hb =>
      cases wf_min no_regress (fun y => exists x, moves y x) (Exists.intro b (Exists.intro a hb)) with
      | intro m hm =>
        refine Exists.intro m (And.intro hm.1 ?_)
        intro hmoved
        cases hmoved with
        | intro y hy => exact hm.2 y hy (Exists.intro m hy)

/-- Contingent: at some time x does not exist. -/
def Contingent {D T : Type} (Ex : D -> T -> Prop) (x : D) : Prop := exists t, Not (Ex x t)

/-- Necessary: x exists at every time (validity of Proofs/Core/Modal.lean, with times as the
    points). -/
def Necessary {D T : Type} (Ex : D -> T -> Prop) (x : D) : Prop := Valid (Ex x)

/-! ### A0035 - Hume, Dialogues concerning Natural Religion, Part IX

  Cleanthes answers Demea's "a priori" argument (a Clarke-style argument, not Aquinas by
  name; the mapping to A0033 and A0034 below is ours). Each item is a model or a countermodel. -/

/-- A0035 (a) (CONSISTENT) "In tracing an eternal succession of objects, it seems absurd to
    inquire for a general cause": an infinite chain in which every member has a cause other
    than itself is consistent. Model: the natural numbers, the cause of n is n + 1; every
    member is caused, by another, and no member is uncaused. Targets the regress premise:
    `no_regress` of A0033 (`prima_via_valid`) and of the second half of A0034 (`tertia_via_valid`);
    the model violates it, and with it the argument has no first member
    (`prima_via_needs_no_regress`). Logic does not decide between the regress premise and
    this model: rejecting the model is a premise, not a theorem. -/
theorem hume_infinite_chain_consistent :
    (forall x : Nat, exists y, y = x + 1 /\ Not (y = x)) /\
    Not (exists m : Nat, Not (exists y, y = m + 1)) /\
    Not (WellFounded (fun (y x : Nat) => y = x + 1)) := by
  refine And.intro ?ev (And.intro ?nf ?nw)
  case ev => intro x; exact Exists.intro (x + 1) (And.intro rfl (by omega))
  case nf =>
    intro h
    cases h with
    | intro m hm => exact hm (Exists.intro (m + 1) rfl)
  case nw =>
    intro wf
    cases prima_via_valid (fun (y x : Nat) => y = x + 1) wf (Exists.intro 0 (Exists.intro 1 rfl)) with
    | intro m hm => exact hm.2 (Exists.intro (m + 1) rfl)

/-- A0035 (b) (INVALID) "Did I show you the particular causes of each individual in a
    collection of twenty particles of matter, I should think it very unreasonable, should you
    afterwards ask me, what was the cause of the whole twenty": from "every part has a cause"
    it does not follow that "the whole has a cause" (fallacy of composition). Countermodel:
    individuals `some n` (the parts, an infinite chain, the cause of part n is part n + 1)
    and `none` (the whole); every part has a cause, the whole has none. Targets the support
    Demea gives for the regress premise ("the whole eternal chain ... requires a cause"); it
    does not touch the VALIDITY of A0033 or A0034, which take the regress premise as given. The
    reply of Rowe 1975 (SEP Sec. 5.3: the Hume-Edwards principle) disputes that explaining
    the parts explains the whole: a dispute about a premise, not about this inference. -/
theorem hume_composition_invalid :
    (forall n : Nat, exists y, (fun (y x : Option Nat) => exists k, x = some k /\ y = some (k + 1)) y (some n)) /\
    Not (exists y, (fun (y x : Option Nat) => exists k, x = some k /\ y = some (k + 1)) y none) := by
  refine And.intro ?parts ?whole
  case parts => intro n; exact Exists.intro (some (n + 1)) (Exists.intro n (And.intro rfl rfl))
  case whole =>
    intro h
    cases h with
    | intro y hy =>
      cases hy with
      | intro k hk => exact Option.some_ne_none k hk.1.symm

/-- A0035 (c) (CONSISTENT) "Why may not the material universe be the necessarily existent
    Being?" A model of EVERY premise of `tertia_via_valid` in which the only necessary thing
    (hence the only one necessary of itself) is `true`, read as the material world (the other thing, `false`,
    a part of it that begins at time 0). The premises do not decide whether that being is
    material: with `Material` true of it, or false of it, both readings satisfy them (the
    premises do not mention `Material`). Targets the last step of A0033 and A0034, "and this
    everyone understands to be God": identifying the conclusion's being with God needs a
    further premise (for instance "a necessary being is not material"), which this model
    violates if `Material` is true of the world. -/
theorem hume_material_world_consistent :
    (forall a b c : Int, a < b -> b < c -> a < c) /\
    (forall a b : Int, exists c, c < a /\ c < b) /\
    (exists l : List Bool, forall x, List.Mem x l) /\
    (forall x : Bool, Contingent (fun (x : Bool) (t : Int) => x = true \/ 0 <= t) x ->
      exists b : Int, forall t, t < b -> Not (x = true \/ 0 <= t)) /\
    (forall t s : Int, t < s -> (forall x : Bool, Not (x = true \/ 0 <= t)) ->
      forall x : Bool, Not (x = true \/ 0 <= s)) /\
    (exists x : Bool, x = true \/ (0 : Int) <= 0) /\
    (forall y x : Bool, (fun (_ _ : Bool) => False) y x -> Necessary (fun (x : Bool) (t : Int) => x = true \/ 0 <= t) y) /\
    WellFounded (fun (_ _ : Bool) => False) /\
    (forall g : Bool, Necessary (fun (x : Bool) (t : Int) => x = true \/ 0 <= t) g -> g = true) /\
    (fun (_ : Bool) => True) true := by
  refine And.intro ?tr (And.intro ?cp (And.intro ?fm (And.intro ?bg (And.intro ?nn
    (And.intro ?sn (And.intro ?cn (And.intro ?wf (And.intro ?un trivial))))))))
  case tr => intro a b c h1 h2; omega
  case cp => intro a b; exact Exists.intro (min a b - 1) (by omega)
  case fm =>
    refine Exists.intro [true, false] (fun x => ?_)
    cases x
    case true => exact List.Mem.head _
    case false => exact List.Mem.tail _ (List.Mem.head _)
  case bg =>
    intro x hx
    cases x
    case true =>
      cases hx with
      | intro t ht => exact False.elim (ht (Or.inl rfl))
    case false =>
      refine Exists.intro 0 (fun t ht h => ?_)
      cases h with
      | inl e => exact Bool.noConfusion e
      | inr h => omega
  case nn => intro t _ _ h x _; exact h true (Or.inl rfl)
  case sn => exact Exists.intro true (Or.inl rfl)
  case cn => intro _ _ h; exact False.elim h
  case wf => exact WellFounded.intro (fun a => Acc.intro a (fun _ h => False.elim h))
  case un =>
    intro g hg
    cases g
    case true => rfl
    case false =>
      cases hg (-1) with
      | inl e => exact Bool.noConfusion e
      | inr h => exact absurd h (by decide)

theorem hume_infinite_chain_consistent_twin :
    (forall x : Nat, exists y, y = x + 1 /\ Not (y = x)) /\
    Not (exists m : Nat, Not (exists y, y = m + 1)) /\
    Not (WellFounded (fun (y x : Nat) => y = x + 1)) := by
  first | assumption | trivial | grind | solve_by_elim [hume_infinite_chain_consistent] | (apply hume_infinite_chain_consistent <;> assumption)

theorem hume_composition_invalid_twin :
    (forall n : Nat, exists y, (fun (y x : Option Nat) => exists k, x = some k /\ y = some (k + 1)) y (some n)) /\
    Not (exists y, (fun (y x : Option Nat) => exists k, x = some k /\ y = some (k + 1)) y none) := by
  first | assumption | trivial | grind | solve_by_elim [hume_composition_invalid] | (apply hume_composition_invalid <;> assumption)

theorem hume_material_world_consistent_twin :
    (forall a b c : Int, a < b -> b < c -> a < c) /\
    (forall a b : Int, exists c, c < a /\ c < b) /\
    (exists l : List Bool, forall x, List.Mem x l) /\
    (forall x : Bool, Contingent (fun (x : Bool) (t : Int) => x = true \/ 0 <= t) x ->
      exists b : Int, forall t, t < b -> Not (x = true \/ 0 <= t)) /\
    (forall t s : Int, t < s -> (forall x : Bool, Not (x = true \/ 0 <= t)) ->
      forall x : Bool, Not (x = true \/ 0 <= s)) /\
    (exists x : Bool, x = true \/ (0 : Int) <= 0) /\
    (forall y x : Bool, (fun (_ _ : Bool) => False) y x -> Necessary (fun (x : Bool) (t : Int) => x = true \/ 0 <= t) y) /\
    WellFounded (fun (_ _ : Bool) => False) /\
    (forall g : Bool, Necessary (fun (x : Bool) (t : Int) => x = true \/ 0 <= t) g -> g = true) /\
    (fun (_ : Bool) => True) true := by
  first | assumption | trivial | grind | solve_by_elim [hume_material_world_consistent] | (apply hume_material_world_consistent <;> assumption)

-- CONTROL A0035.1 (a) the infinite chain with the regress premise added: "y causes x iff y = x + 1" well-founded (hume_infinite_chain_consistent shows it is not)
theorem hume_chain_control : WellFounded (fun (y x : Nat) => y = x + 1) := by
  first | assumption | trivial | grind | solve_by_elim [hume_infinite_chain_consistent] | (apply hume_infinite_chain_consistent <;> assumption)

-- CONTROL A0035.2 (b) the composition law: if every part has a cause, the whole has a cause (hume_composition_invalid is a countermodel)
theorem hume_composition_control {A : Type} (causes : A -> A -> Prop) (part : A -> Prop) (whole : A)
    (every_part_caused : forall x, part x -> exists y, causes y x) :
    exists y, causes y whole := by
  first | assumption | trivial | grind | solve_by_elim [hume_composition_invalid] | (apply hume_composition_invalid <;> assumption)

-- CONTROL A0035.3 (c) the model with "the necessary being is not material" added (hume_material_world_consistent: it is material there)
theorem hume_material_control : Not ((fun (_ : Bool) => True) true) := by
  first | assumption | trivial | grind | solve_by_elim [hume_material_world_consistent] | (apply hume_material_world_consistent <;> assumption)

end Classics.Aquinas
