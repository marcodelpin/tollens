/-
  NEGATIVE CONTROL for A0044 (was K17) - Mackie, Evil and Omnipotence (1955): the logical problem of evil

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): mackie_inconsistent without "no_limits", "eliminates" or "evil_free_possible"; each has a model in the file, same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Classics.Evil

/-! ### Vocabulary shared by A0043-A0046

  `W`: possible worlds. A world is "the whole succession and the whole agglomeration of all
  existent things" (Theodicy 8), so one world is actual. `better v w`: v is better than w.
  `actual`: the actual world. `Creates w`: God creates (actualizes) w. `CanCreate w`: it is
  within God's power to create w. `Evil w`: w contains evil. The divine attributes are
  propositions (`Omnipotent`, `Omniscient`, `WhollyGood`) whose content is given only by the
  premises that mention them: nothing about power, knowledge or goodness is built in. -/

/-! ### A0044 - Mackie: the logical problem of evil

  "God is omnipotent; God is wholly good; and yet evil exists ... the contradiction does not
  arise immediately; to show it we need some additional premises ... that good is opposed to
  evil, in such a way that a good thing always eliminates evil as far as it can, and that
  there are no limits to what an omnipotent thing can do" (Mackie 1955, pp. 200-201). Read on
  worlds: God made the actual world, which contains evil; "eliminates evil as far as it can" =
  if God can create a world without evil, the world God creates has none; "no limits" = God can
  create every possible world. -/

/-- A0044 (INCONSISTENT) Premises: `omnipotent`, `wholly_good` (the attributes); `evil_exists`
    (the actual world contains evil); `creates_actual` (God made the actual world: "a good
    omnipotent thing exists"); `eliminates` (Mackie's first additional premise); `no_limits`
    (Mackie's second); `evil_free_possible` (some possible world contains no evil: Mackie, p.
    209, "there was open to him the obviously better possibility of making beings who would act
    freely but always go right"). Together they imply False. -/
theorem mackie_inconsistent {W : Type} (CanCreate Creates Evil : W -> Prop) (actual : W)
    (Omnipotent WhollyGood : Prop)
    (omnipotent : Omnipotent) (wholly_good : WhollyGood)
    (evil_exists : Evil actual)
    (creates_actual : Creates actual)
    (eliminates : WhollyGood -> forall w v, Creates w -> CanCreate v -> Not (Evil v) -> Not (Evil w))
    (no_limits : Omnipotent -> forall v, CanCreate v)
    (evil_free_possible : exists v, Not (Evil v)) : False := by
  cases evil_free_possible with
  | intro v hv =>
    exact eliminates wholly_good actual v creates_actual (no_limits omnipotent v) hv evil_exists

/-- A0044, `no_limits` decisive (model) Two worlds: the actual one (`true`) with evil, created by
    God; one without evil (`false`) that God cannot create. Every other premise of
    `mackie_inconsistent` holds; "no limits" fails. -/
theorem mackie_needs_no_limits :
    True /\ True /\ (fun w : Bool => w = true) true /\ (fun w : Bool => w = true) true /\
    (True -> forall w v : Bool, w = true -> v = true -> Not (v = true) -> Not (w = true)) /\
    (exists v : Bool, Not (v = true)) /\
    Not (True -> forall v : Bool, v = true) := by
  refine And.intro trivial (And.intro trivial (And.intro rfl (And.intro rfl ?_)))
  refine And.intro ?_ (And.intro (Exists.intro false Bool.noConfusion) ?_)
  . intro _ _ _ _ hv hnv
    exact False.elim (hnv hv)
  . intro h
    exact Bool.noConfusion (h trivial false)

/-- A0044, `eliminates` decisive (model) The same two worlds, God can create both and creates the
    one with evil. Every other premise holds; "a good thing eliminates evil as far as it can"
    fails. -/
theorem mackie_needs_eliminates :
    True /\ True /\ (fun w : Bool => w = true) true /\ (fun w : Bool => w = true) true /\
    (True -> forall _v : Bool, True) /\
    (exists v : Bool, Not (v = true)) /\
    Not (True -> forall w v : Bool, w = true -> True -> Not (v = true) -> Not (w = true)) := by
  refine And.intro trivial (And.intro trivial (And.intro rfl (And.intro rfl ?_)))
  refine And.intro (fun _ _ => trivial) (And.intro (Exists.intro false Bool.noConfusion) ?_)
  intro h
  exact h trivial true false rfl trivial Bool.noConfusion rfl

/-- A0044, `evil_free_possible` decisive (model) One world, with evil, created by God, who can
    create every world and eliminates evil as far as He can (there is no world without evil to
    create). Every other premise holds; no world without evil exists. -/
theorem mackie_needs_evil_free_possible :
    True /\ True /\ (fun _ : Unit => True) () /\ (fun _ : Unit => True) () /\
    (True -> forall _w _v : Unit, True -> True -> Not True -> Not True) /\
    (True -> forall _v : Unit, True) /\
    Not (exists _v : Unit, Not True) := by
  refine And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial ?_)))
  refine And.intro (fun _ _ _ _ _ h => False.elim (h trivial)) (And.intro (fun _ _ => trivial) ?_)
  intro h
  cases h with
  | intro _ hv => exact hv trivial

theorem mackie_inconsistent_twin {W : Type} (CanCreate Creates Evil : W -> Prop) (actual : W)
    (Omnipotent WhollyGood : Prop)
    (omnipotent : Omnipotent) (wholly_good : WhollyGood)
    (evil_exists : Evil actual)
    (creates_actual : Creates actual)
    (eliminates : WhollyGood -> forall w v, Creates w -> CanCreate v -> Not (Evil v) -> Not (Evil w))
    (no_limits : Omnipotent -> forall v, CanCreate v)
    (evil_free_possible : exists v, Not (Evil v)) : False := by
  first | assumption | trivial | grind | solve_by_elim [mackie_inconsistent] | (apply mackie_inconsistent <;> assumption)

-- CONTROL A0044.1 mackie_inconsistent: drop premise "no_limits" (mackie_needs_no_limits is a model)
theorem mackie_control_no_limits {W : Type} (CanCreate Creates Evil : W -> Prop) (actual : W)
    (Omnipotent WhollyGood : Prop)
    (omnipotent : Omnipotent) (wholly_good : WhollyGood)
    (evil_exists : Evil actual)
    (creates_actual : Creates actual)
    (eliminates : WhollyGood -> forall w v, Creates w -> CanCreate v -> Not (Evil v) -> Not (Evil w))
    (evil_free_possible : exists v, Not (Evil v)) : False := by
  first | assumption | trivial | grind | solve_by_elim [mackie_inconsistent] | (apply mackie_inconsistent <;> assumption)

-- CONTROL A0044.2 mackie_inconsistent: drop premise "eliminates" (mackie_needs_eliminates is a model)
theorem mackie_control_eliminates {W : Type} (CanCreate Creates Evil : W -> Prop) (actual : W)
    (Omnipotent WhollyGood : Prop)
    (omnipotent : Omnipotent) (wholly_good : WhollyGood)
    (evil_exists : Evil actual)
    (creates_actual : Creates actual)
    (no_limits : Omnipotent -> forall v, CanCreate v)
    (evil_free_possible : exists v, Not (Evil v)) : False := by
  first | assumption | trivial | grind | solve_by_elim [mackie_inconsistent] | (apply mackie_inconsistent <;> assumption)

-- CONTROL A0044.3 mackie_inconsistent: drop premise "evil_free_possible" (mackie_needs_evil_free_possible is a model)
theorem mackie_control_evil_free_possible {W : Type} (CanCreate Creates Evil : W -> Prop) (actual : W)
    (Omnipotent WhollyGood : Prop)
    (omnipotent : Omnipotent) (wholly_good : WhollyGood)
    (evil_exists : Evil actual)
    (creates_actual : Creates actual)
    (eliminates : WhollyGood -> forall w v, Creates w -> CanCreate v -> Not (Evil v) -> Not (Evil w))
    (no_limits : Omnipotent -> forall v, CanCreate v)
     : False := by
  first | assumption | trivial | grind | solve_by_elim [mackie_inconsistent] | (apply mackie_inconsistent <;> assumption)

end Classics.Evil
