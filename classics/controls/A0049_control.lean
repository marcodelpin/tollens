/-
  NEGATIVE CONTROL for A0049 (was K22) - Hume, Dialogues Parts IV-V: many designers, an imperfect designer, a designer of the designer

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): uniqueness and perfection of the designer asked of the design premises (hume_many_designers and hume_imperfect_designer are models), and the inconsistency with each of its two decisive premises removed (hume_designer_regress_model is a model without "no_regress"), same generic proof.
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

/-- A well-founded relation has no infinite descending chain f 0, f 1, f 2, ... in which
    each member is preceded by the next one. -/
theorem wf_no_descending_chain {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) :
    Not (exists f : Nat -> A, forall n, R (f (n + 1)) (f n)) := by
  intro h
  cases h with
  | intro f hf =>
    cases wf_min wf (fun a => exists n, f n = a) (Exists.intro (f 0) (Exists.intro 0 rfl)) with
    | intro m hm =>
      cases hm.1 with
      | intro n hn =>
        have hR : R (f (n + 1)) m := by rw [<- hn]; exact hf n
        exact hm.2 (f (n + 1)) hR (Exists.intro (n + 1) rfl)

/-- The infinite regress of the natural numbers, "n + 1 precedes n", is not well-founded. -/
theorem succ_chain_not_wf : Not (WellFounded (fun (y x : Nat) => y = x + 1)) :=
  fun wf => wf_no_descending_chain wf (Exists.intro (fun n => n) (fun _ => rfl))

end Core.Regress

namespace Classics.Paley

/-! ### Vocabulary shared by A0047-A0049

  `U`: things (artifacts, organs, animals, the world). `Adapted x`: x shows "adaptation of the
  means to the end" (Paley, ch. 1, VIII): its parts are "framed and put together for a
  purpose". `HasDesigner x`: x had "an artificer or artificers, who formed it for the purpose
  which we find it actually to answer" (ch. 1). `nature`: a work of nature (the eye, an animal,
  the world). In A0049 `Designs a x` (agent a designed x) replaces `HasDesigner`, so that designers
  can be counted. No property of adaptation, design or designers is built in: each comes from a
  named premise. -/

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

theorem hume_designer_regress_inconsistent_twin {U : Type} (Adapted : U -> Prop)
    (Designs : U -> U -> Prop) (nature : U)
    (design_principle : forall x, Adapted x -> exists a, Designs a x)
    (nature_adapted : Adapted nature)
    (mind_adapted : forall a x, Designs a x -> Adapted a)
    (no_regress : WellFounded Designs) : False := by
  first | assumption | trivial | grind | solve_by_elim [hume_designer_regress_inconsistent] | (apply hume_designer_regress_inconsistent <;> assumption)

-- CONTROL A0049.1 a unique designer asked of the design premises (hume_many_designers is a model)
theorem hume_control_unique {U A : Type} (Adapted : U -> Prop) (Designs : A -> U -> Prop)
    (nature : U)
    (design_principle : forall x, Adapted x -> exists a, Designs a x)
    (nature_adapted : Adapted nature) :
    forall a b, Designs a nature -> Designs b nature -> a = b := by
  first | assumption | trivial | grind | solve_by_elim [hume_designer_regress_inconsistent] | (apply hume_designer_regress_inconsistent <;> assumption)

-- CONTROL A0049.2 a perfect designer asked of the design premises (hume_imperfect_designer is a model)
theorem hume_control_perfect {U A : Type} (Adapted : U -> Prop) (Designs : A -> U -> Prop)
    (Perfect : A -> Prop) (nature : U)
    (design_principle : forall x, Adapted x -> exists a, Designs a x)
    (nature_adapted : Adapted nature) :
    exists a, Designs a nature /\ Perfect a := by
  first | assumption | trivial | grind | solve_by_elim [hume_designer_regress_inconsistent] | (apply hume_designer_regress_inconsistent <;> assumption)

-- CONTROL A0049.3 hume_designer_regress_inconsistent: drop premise "no_regress" (hume_designer_regress_model is a model)
theorem hume_control_no_regress {U : Type} (Adapted : U -> Prop)
    (Designs : U -> U -> Prop) (nature : U)
    (design_principle : forall x, Adapted x -> exists a, Designs a x)
    (nature_adapted : Adapted nature)
    (mind_adapted : forall a x, Designs a x -> Adapted a) : False := by
  first | assumption | trivial | grind | solve_by_elim [hume_designer_regress_inconsistent] | (apply hume_designer_regress_inconsistent <;> assumption)

-- CONTROL A0049.4 hume_designer_regress_inconsistent: drop premise "mind_adapted"
theorem hume_control_mind_adapted {U : Type} (Adapted : U -> Prop)
    (Designs : U -> U -> Prop) (nature : U)
    (design_principle : forall x, Adapted x -> exists a, Designs a x)
    (nature_adapted : Adapted nature)
    (no_regress : WellFounded Designs) : False := by
  first | assumption | trivial | grind | solve_by_elim [hume_designer_regress_inconsistent] | (apply hume_designer_regress_inconsistent <;> assumption)

end Classics.Paley
