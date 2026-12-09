/-
  NEGATIVE CONTROL for A0045 (was K18) - Plantinga, God, Freedom, and Evil (1974): the free will defense

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the model with an added Mackie premise it violates ("no limits"; elimination as stated), and restricted_omnipotence_not_enough without "can_create_evil_free", same generic proof.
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

/-! ### A0045 - Plantinga: the free will defense

  Plantinga's method: two propositions are consistent if there is a possible state of affairs
  in which both are true (God, Freedom, and Evil, pp. 24-26: "giving a model"). His scenario:
  "(35) It was not within God's power to create a world containing moral good but no moral
  evil" and "(36) God created a world containing moral good", consistent with "(1) God is
  omnipotent, omniscient, and wholly good"; together they entail "(3) There is evil" (p. 54).
  The reason God cannot create the world with moral good and no moral evil: "He can't cause or
  determine them to do only what is right. For if He does so, then they aren't significantly
  free after all" (p. 30); every free creature God could create would go wrong at least once
  (transworld depravity, pp. 48-53). -/

/-- The three worlds of the model: no creatures (`empty`); free creatures who sometimes go
    wrong (`mixed`); free creatures who always go right (`saintly`, logically possible, as
    Mackie and Plantinga agree). -/
inductive PW where
  | empty
  | mixed
  | saintly

/-- Moral good: the worlds with free creatures who do right. -/
def pMoralGood : PW -> Prop
  | PW.empty => False
  | _ => True

/-- Evil: only the world where free creatures go wrong. -/
def pEvil : PW -> Prop
  | PW.mixed => True
  | _ => False

/-- The worlds whose actualization would require God to cause the free choices of creatures:
    given the creatures' counterfactuals of freedom (transworld depravity), only the saintly
    world. -/
def pNeedsCausingChoices : PW -> Prop
  | PW.saintly => True
  | _ => False

/-- God's power in the model: every world that does not require causing a free choice. -/
def pCanCreate : PW -> Prop
  | PW.saintly => False
  | _ => True

/-- Value in the model: a world with free creatures who do more good than evil is better than
    a world with no free creatures (God, Freedom, and Evil, p. 30: "more valuable, all else
    being equal"); the saintly world is better than both. -/
def pBetter : PW -> PW -> Prop
  | PW.mixed, PW.empty => True
  | PW.saintly, PW.empty => True
  | PW.saintly, PW.mixed => True
  | _, _ => False

/-- The world God creates in the model, which is the actual world. -/
def pCreates : PW -> Prop
  | PW.mixed => True
  | _ => False

/-- A0045 (CONSISTENT) A model of Plantinga's scenario. In it: God is omnipotent in the restricted
    sense (`restricted_omnipotence`: He can create every world that does not require causing a
    free choice); He cannot cause free choices (`free_will`); every world He can create that has
    moral good has evil (`depravity`, Plantinga's (35)); He creates a world with moral good
    (Plantinga's (36)); He is wholly good in the sense of creating a best world among those He
    can create (`wholly_good`); evil exists in the world He creates. -/
theorem plantinga_model :
    (forall w, Not (pNeedsCausingChoices w) -> pCanCreate w) /\
    (forall w, pNeedsCausingChoices w -> Not (pCanCreate w)) /\
    (forall w, pCanCreate w -> pMoralGood w -> pEvil w) /\
    pCreates PW.mixed /\ pMoralGood PW.mixed /\
    (forall w, pCreates w -> forall v, pCanCreate v -> Not (pBetter v w)) /\
    pEvil PW.mixed := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro trivial (And.intro trivial
    (And.intro ?_ trivial)))))
  . intro w h
    cases w with
    | empty => exact trivial
    | mixed => exact trivial
    | saintly => exact False.elim (h trivial)
  . intro w h hc
    cases w with
    | empty => exact h
    | mixed => exact h
    | saintly => exact hc
  . intro w hc hm
    cases w with
    | empty => exact hm
    | mixed => exact trivial
    | saintly => exact hc
  . intro w hw v hv hb
    cases w with
    | empty => exact hw
    | saintly => exact hw
    | mixed =>
      cases v with
      | empty => exact hb
      | mixed => exact hb
      | saintly => exact hv

/-- A0045, the Mackie premise the model falsifies (1): "no limits", read as "God can create every
    possible world". The saintly world is possible and God cannot create it. -/
theorem plantinga_falsifies_no_limits : Not (forall v, pCanCreate v) :=
  fun h => h PW.saintly

/-- A0045, the Mackie premise the model falsifies (2): "a good thing always eliminates evil as far
    as it can", as literally stated. God can create the world without creatures, which has no
    evil, and creates the mixed world. Plantinga rejects this premise as stated (pp. 18-22: a
    good being may permit an evil to obtain a good that outweighs it, or to prevent a worse
    one). -/
theorem plantinga_falsifies_eliminates :
    Not (forall w v, pCreates w -> pCanCreate v -> Not (pEvil v) -> Not (pEvil w)) :=
  fun h => h PW.mixed PW.empty trivial trivial (fun e => e) trivial

/-- A0045, what the model keeps: the elimination premise restricted to worlds with moral good. No
    world God can create has moral good and no evil, so the premise holds vacuously. -/
theorem plantinga_keeps_eliminates_with_moral_good :
    forall w v, pCreates w -> pCanCreate v -> pMoralGood v -> Not (pEvil v) -> Not (pEvil w) := by
  intro w v _ hc hm hne
  cases v with
  | empty => exact False.elim hm
  | mixed => exact False.elim (hne trivial)
  | saintly => exact False.elim hc

/-- A0045, restricting "no limits" is not enough (INCONSISTENT) Replace Mackie's "no limits" by
    the much weaker `can_create_evil_free` (God can create at least one world without evil, for
    example one without creatures). With Mackie's elimination premise as stated, the triad is
    still inconsistent. So the free will defense must also qualify the elimination premise,
    which Plantinga does (pp. 18-22). -/
theorem restricted_omnipotence_not_enough {W : Type} (CanCreate Creates Evil : W -> Prop)
    (actual : W) (WhollyGood : Prop)
    (wholly_good : WhollyGood)
    (evil_exists : Evil actual)
    (creates_actual : Creates actual)
    (eliminates : WhollyGood -> forall w v, Creates w -> CanCreate v -> Not (Evil v) -> Not (Evil w))
    (can_create_evil_free : exists v, CanCreate v /\ Not (Evil v)) : False := by
  cases can_create_evil_free with
  | intro v hv => exact eliminates wholly_good actual v creates_actual hv.1 hv.2 evil_exists

theorem restricted_omnipotence_not_enough_twin {W : Type} (CanCreate Creates Evil : W -> Prop)
    (actual : W) (WhollyGood : Prop)
    (wholly_good : WhollyGood)
    (evil_exists : Evil actual)
    (creates_actual : Creates actual)
    (eliminates : WhollyGood -> forall w v, Creates w -> CanCreate v -> Not (Evil v) -> Not (Evil w))
    (can_create_evil_free : exists v, CanCreate v /\ Not (Evil v)) : False := by
  first | assumption | trivial | grind | solve_by_elim [restricted_omnipotence_not_enough] | (apply restricted_omnipotence_not_enough <;> assumption)

-- CONTROL A0045.1 the model with Mackie's "no limits" added (plantinga_falsifies_no_limits: the saintly world)
theorem plantinga_control_no_limits : forall v, pCanCreate v := by
  first | assumption | trivial | grind | solve_by_elim [mackie_inconsistent] | (apply mackie_inconsistent <;> assumption)

-- CONTROL A0045.2 the model with Mackie's elimination premise as stated added (plantinga_falsifies_eliminates: the empty world)
theorem plantinga_control_eliminates :
    forall w v, pCreates w -> pCanCreate v -> Not (pEvil v) -> Not (pEvil w) := by
  first | assumption | trivial | grind | solve_by_elim [mackie_inconsistent] | (apply mackie_inconsistent <;> assumption)

-- CONTROL A0045.3 restricted_omnipotence_not_enough: drop premise "can_create_evil_free" (mackie_needs_no_limits, A0044, is a model)
theorem restricted_control_can_create_evil_free {W : Type} (CanCreate Creates Evil : W -> Prop)
    (actual : W) (WhollyGood : Prop)
    (wholly_good : WhollyGood)
    (evil_exists : Evil actual)
    (creates_actual : Creates actual)
    (eliminates : WhollyGood -> forall w v, Creates w -> CanCreate v -> Not (Evil v) -> Not (Evil w))
     : False := by
  first | assumption | trivial | grind | solve_by_elim [restricted_omnipotence_not_enough] | (apply restricted_omnipotence_not_enough <;> assumption)

end Classics.Evil
