import Proofs.Core.Greater

/-
  Classic arguments - Leibniz and the problem of evil: the best of all possible worlds
  (Theodicy, 1710; Monadology, par. 53-55), Mackie's logical problem of evil ("Evil and
  Omnipotence", 1955), Plantinga's free will defense (God, Freedom, and Evil, 1974), and the
  satirical objection of Voltaire (Poem on the Lisbon Disaster, 1756; Candide, 1759) with
  Hume's Philo (Dialogues concerning Natural Religion, Parts X-XI).

  Our verdicts:
  - A0043 Leibniz: VALID. From "God is omnipotent, omniscient and wholly good", "such a being
    creates a best world" and "only one world is actual, the one God creates", the premise "a
    best world exists" gives "the actual world is a best possible world", evils included
    (`leibniz_actual_is_best`, `leibniz_evils_in_best`). "A best world exists" is decisive: a
    countermodel with no maximum, every world has a better one, as with Gaunilo's island in A0032
    (`leibniz_needs_best_exists`). Uniqueness of the best is not a further premise: the other
    premises already exclude two distinct best worlds (`leibniz_best_unique`). Leibniz's own
    stronger reading, "God does not create a world when a better one is possible" (Theodicy 8),
    makes the existence of a best follow from the existence of this world
    (`leibniz_world_proves_best`) and makes "no best world" INCONSISTENT with God having
    created anything (`leibniz_no_best_inconsistent`: "God would not have produced any").
  - A0044 Mackie: INCONSISTENT. God omnipotent, God wholly good, evil exists in the world God
    made, with Mackie's two additional premises, "a good thing always eliminates evil as far
    as it can" and "there are no limits to what an omnipotent thing can do", imply False
    (`mackie_inconsistent`); the derivation also needs "a world without evil is possible"
    (`evil_free_possible`), which Mackie asserts (p. 209). Each of the three is decisive:
    one model per premise (`mackie_needs_no_limits`, `mackie_needs_eliminates`,
    `mackie_needs_evil_free_possible`).
  - A0045 Plantinga: CONSISTENT. An explicit model (`plantinga_model`): three possible worlds,
    one without creatures, one with free creatures who sometimes go wrong, one with free
    creatures who always go right; God can create any world that does not require causing a
    free choice, and the third does (transworld depravity); God creates the second. God is
    omnipotent in this restricted sense and wholly good (He creates a best world among those
    He can create) and evil exists. The model falsifies Mackie's "no limits" in the reading
    "God can create every possible world" (`plantinga_falsifies_no_limits`) and Mackie's
    elimination premise as literally stated, since the world without creatures has no evil
    (`plantinga_falsifies_eliminates`); it keeps the elimination premise restricted to worlds
    with moral good (`plantinga_keeps_eliminates_with_moral_good`). Restricting "no limits"
    alone does not restore consistency: Mackie's other premises with any creatable world
    without evil still imply False (`restricted_omnipotence_not_enough`).
  - A0046 Voltaire and Hume: the step "this world contains much evil, so it is not the best
    possible world" is INVALID (`voltaire_step_invalid`: a world with evil, better than the
    only world without it, as Leibniz claims in Theodicy 10). It is VALID with a comparison
    premise, "there is a possible world with less evil and the other goods equal, and such a
    world is better" (`voltaire_valid_with_comparison`); both parts are decisive
    (`voltaire_needs_comparison`, `voltaire_needs_less_evil_better`). The comparison premise
    together with Leibniz's premises of A0043 is INCONSISTENT (`leibniz_voltaire_inconsistent`):
    each side rejects one premise of the other. The evidential (probabilistic) problem of evil
    (Rowe 1979) is outside the verdict vocabulary of this repository and is not formalized.

  Sources (checked 2026-12-07):
  - G. W. Leibniz, Theodicy, tr. E. M. Huggard, Essays, Part I, par. 7-10. Project Gutenberg
    eBook 17147, https://www.gutenberg.org/ebooks/17147
  - G. W. Leibniz, The Monadology, tr. R. Latta (1898), par. 53-55, pp. 247-248.
    https://archive.org/details/monadologyotherp00gott
  - J. L. Mackie, "Evil and Omnipotence", Mind 64 (1955) 200-212, pp. 200-201 (the triad and
    the two additional premises), 209-210 (free will, the paradox of omnipotence).
    https://doi.org/10.1093/mind/LXIV.254.200
  - A. Plantinga, God, Freedom, and Evil (1974; Eerdmans 1977), pp. 16-22 (Mackie's premises
    (19), (20)), 24-26 (consistency by a possible state of affairs), 29-30 (the free will
    defense), 48-55 (transworld depravity, (35), (36)). https://archive.org/details/godfreedomevil0000unse
  - D. Hume, Dialogues concerning Natural Religion, Parts X-XI. Project Gutenberg eBook 4583,
    https://www.gutenberg.org/ebooks/4583
  - Voltaire, "Poem on the Lisbon Disaster", in Toleration and Other Essays, tr. J. McCabe
    (1912), pp. 255-263, https://archive.org/details/tolerationothere00volt ; Candide, ch. 1
    and 6, Project Gutenberg eBook 19942, https://www.gutenberg.org/ebooks/19942
  - M. Tooley, "The Problem of Evil", Stanford Encyclopedia of Philosophy,
    https://plato.stanford.edu/entries/evil/ ; J. R. Beebe, "Logical Problem of Evil",
    Internet Encyclopedia of Philosophy, https://iep.utm.edu/evil-log/ ; "Leibniz on the
    Problem of Evil", SEP, Sec. 3.1, https://plato.stanford.edu/entries/leibniz-evil/

  Main declarations: A0043 leibniz_actual_is_best, leibniz_evils_in_best, leibniz_best_unique,
  leibniz_world_proves_best, leibniz_no_best_inconsistent (VALID / INCONSISTENT),
  leibniz_needs_best_exists (countermodel), leibniz_premises_consistent (model); A0044
  mackie_inconsistent, mackie_needs_no_limits, mackie_needs_eliminates,
  mackie_needs_evil_free_possible; A0045 plantinga_model, plantinga_falsifies_no_limits,
  plantinga_falsifies_eliminates, plantinga_keeps_eliminates_with_moral_good,
  restricted_omnipotence_not_enough; A0046 voltaire_step_invalid,
  voltaire_valid_with_comparison, voltaire_needs_comparison, voltaire_needs_less_evil_better,
  leibniz_voltaire_inconsistent.
-/

namespace Classics.Evil

/-! ### Vocabulary shared by A0043-A0046

  `W`: possible worlds. A world is "the whole succession and the whole agglomeration of all
  existent things" (Theodicy 8), so one world is actual. `better v w`: v is better than w.
  `actual`: the actual world. `Creates w`: God creates (actualizes) w. `CanCreate w`: it is
  within God's power to create w. `Evil w`: w contains evil. The divine attributes are
  propositions (`Omnipotent`, `Omniscient`, `WhollyGood`) whose content is given only by the
  premises that mention them: nothing about power, knowledge or goodness is built in. -/

/-- A best world: no possible world is better ("the best (optimum) among all possible worlds",
    Theodicy 8). Several worlds may be best in this sense; uniqueness is a separate matter.
    A maximal element in the classical form of Proofs/Core/Greater.lean (`Maximal`). -/
def Best {W : Type} (better : W -> W -> Prop) (w : W) : Prop := Core.Greater.Maximal better w

/-- No maximum: every world has a better one ("an infinite series of ever better worlds",
    SEP, Leibniz on the Problem of Evil, Sec. 3.1, after Adams 1972). The same shape as the
    reply to Gaunilo's island (A0032): one more palm tree. The classical form of Proofs/Core/
    Greater.lean (`Unbounded`). -/
def NoBest {W : Type} (better : W -> W -> Prop) : Prop := Core.Greater.Unbounded better

/-! ### A0043 - Leibniz: the actual world is the best of all possible worlds -/

/-- A0043 (VALID) "This supreme wisdom, united to a goodness that is no less infinite, cannot but
    have chosen the best" (Theodicy 8); "the actual existence of the best that wisdom makes
    known to God is due to this, that His goodness makes Him choose it, and His power makes Him
    produce it" (Monadology 55). Premises: `god` (God is omnipotent, omniscient and wholly
    good); `creates_best` (such a being creates every best world: power to produce it, wisdom to
    know it, goodness to choose it); `one_actual` ("only one of them can be actual",
    Monadology 53: whatever God creates is the actual world); `best_exists` (there is a best
    possible world). Conclusion: the actual world is a best possible world. -/
theorem leibniz_actual_is_best {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual)
    (best_exists : exists b, Best better b) :
    Best better actual := by
  cases best_exists with
  | intro b hb =>
    have h : b = actual := one_actual b (creates_best god b hb)
    rw [h] at hb
    exact hb

/-- A0043, the evils (VALID) "If the smallest evil that comes to pass in the world were missing
    in it, it would no longer be this world; which, with nothing omitted and all allowance
    made, was found the best by the Creator who chose it" (Theodicy 9). Same premises as
    `leibniz_actual_is_best`, plus `evil_actual` (the actual world contains evil): a best world
    contains that evil. -/
theorem leibniz_evils_in_best {W : Type} (better : W -> W -> Prop) (Creates Evil : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual)
    (best_exists : exists b, Best better b)
    (evil_actual : Evil actual) :
    exists b, Best better b /\ Evil b :=
  Exists.intro actual (And.intro
    (leibniz_actual_is_best better Creates actual Omnipotent Omniscient WhollyGood god
      creates_best one_actual best_exists)
    evil_actual)

/-- A0043, uniqueness (VALID) The premises `creates_best` and `one_actual` already exclude two
    distinct best worlds: both would be created, and only one world is actual. So "a UNIQUE
    best world exists" adds nothing to "a best world exists" here; with two distinct best
    worlds the premises are inconsistent (Theodicy 8: "when there is ... nothing
    distinguished, ... nothing at all is done"). -/
theorem leibniz_best_unique {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual) :
    forall b c, Best better b -> Best better c -> b = c := by
  intro b c hb hc
  exact (one_actual b (creates_best god b hb)).trans (one_actual c (creates_best god c hc)).symm

/-- A0043, countermodel (INVALID without `best_exists`) Worlds are the natural numbers and n+1 is
    better than n: there is no maximum (`NoBest`). God has the three attributes, creates every
    best world (vacuously: there is none), and creates world 0, the actual one. Every premise
    of `leibniz_actual_is_best` except `best_exists` holds, and the actual world is not a best
    world. -/
theorem leibniz_needs_best_exists :
    (True /\ True /\ True) /\
    (True /\ True /\ True -> forall b : Nat, Best (fun v w : Nat => w < v) b -> b = 0) /\
    (forall w : Nat, w = 0 -> w = 0) /\
    NoBest (fun v w : Nat => w < v) /\
    Not (Best (fun v w : Nat => w < v) 0) := by
  refine And.intro (And.intro trivial (And.intro trivial trivial)) ?_
  refine And.intro ?_ (And.intro (fun _ h => h) (And.intro ?_ ?_))
  . intro _ b hb
    exact False.elim (hb (b + 1) (Nat.lt_succ_self b))
  . intro w
    exact Exists.intro (w + 1) (Nat.lt_succ_self w)
  . intro h
    exact h 1 (Nat.lt_succ_self 0)

/-- A0043, model (CONSISTENT) The premises of `leibniz_actual_is_best` hold together: one world,
    best, created and actual, with evil in it. -/
theorem leibniz_premises_consistent :
    (True /\ True /\ True) /\
    (True /\ True /\ True -> forall b : Unit, Best (fun _ _ : Unit => False) b -> b = ()) /\
    (forall w : Unit, w = () -> w = ()) /\
    (exists b : Unit, Best (fun _ _ : Unit => False) b) /\
    (fun _ : Unit => True) () := by
  refine And.intro (And.intro trivial (And.intro trivial trivial)) ?_
  refine And.intro (fun _ b _ => rfl) (And.intro (fun _ h => h) (And.intro ?_ trivial))
  exact Exists.intro () (fun _ h => h)

/-- A0043, Leibniz's stronger premise (VALID) "There would be something to correct in the actions
    of God if it were possible to do better" (Theodicy 8): `not_worse`, a being with the three
    attributes does not create a world when a better one is possible. With it, the existence of
    this world (`creates_actual`) is enough: the actual world is a best world, so a best world
    exists. SEP (Leibniz on the Problem of Evil, Sec. 3.1): "The existence of this world proves
    there is a best world". -/
theorem leibniz_world_proves_best {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (not_worse : Omnipotent /\ Omniscient /\ WhollyGood -> forall w, Creates w -> Best better w)
    (creates_actual : Creates actual) :
    Best better actual :=
  not_worse god actual creates_actual

/-- A0043, no best world (INCONSISTENT) "If there were not the best (optimum) among all possible
    worlds, God would not have produced any" (Theodicy 8). With the stronger premise
    `not_worse`, "no maximum" (`no_best`) and "God created this world" cannot all hold: the
    objection from an infinite series of ever better worlds (Adams 1972, as reported by SEP)
    must reject `not_worse` or the creation premise. -/
theorem leibniz_no_best_inconsistent {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (not_worse : Omnipotent /\ Omniscient /\ WhollyGood -> forall w, Creates w -> Best better w)
    (creates_actual : Creates actual)
    (no_best : NoBest better) : False :=
  Core.Greater.not_maximal_of_unbounded better no_best actual (not_worse god actual creates_actual)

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

/-! ### A0046 - Voltaire and Hume: "so much evil, so not the best"

  Voltaire, Poem on the Lisbon Disaster: "Think ye this universe had been the worse / Without
  this hellish gulf in Portugal?"; Candide, ch. 6: "If this is the best of possible worlds,
  what then are the others?". Hume, Dialogues X: "Epicurus's old questions are yet unanswered.
  Is he willing to prevent evil, but not able? then is he impotent. Is he able, but not
  willing? then is he malevolent. Is he both able and willing? whence then is evil?".
  `LessEvil v w`: v contains less evil than w; `SameGoods v w`: v and w are equal in the other
  goods. -/

/-- A0046 (INVALID) "The actual world contains (much) evil" does not give "a better world is
    possible". Countermodel, Leibniz's reply (Theodicy 9-10): two worlds, the actual one
    (`true`) with evil, and one without evil (`false`) that is worse, because "these same worlds
    again would be very inferior to ours in goodness". The premise holds and the conclusion
    fails. -/
theorem voltaire_step_invalid :
    (fun w : Bool => w = true) true /\
    Not (exists v : Bool, (fun v w : Bool => v = true /\ w = false) v true) := by
  refine And.intro rfl ?_
  intro h
  cases h with
  | intro v hv => exact Bool.noConfusion hv.2

/-- A0046 (VALID) The step holds with a comparison premise: `comparison` (some possible world has
    less evil than the actual one and the same other goods) and `less_evil_better` (a world
    with less evil and the same other goods is better). The premise "much evil" itself carries
    no weight: only the comparison does. -/
theorem voltaire_valid_with_comparison {W : Type} (better LessEvil SameGoods : W -> W -> Prop)
    (actual : W)
    (comparison : exists v, LessEvil v actual /\ SameGoods v actual)
    (less_evil_better : forall v w, LessEvil v w -> SameGoods v w -> better v w) :
    exists v, better v actual := by
  cases comparison with
  | intro v hv => exact Exists.intro v (less_evil_better v actual hv.1 hv.2)

/-- A0046, `comparison` decisive (countermodel) Leibniz's world: the alternative (`false`) has less
    evil but fewer goods (Theodicy 10), so no world has less evil and the same goods;
    `less_evil_better` holds, and no world is better than the actual one. -/
theorem voltaire_needs_comparison :
    (forall v w : Bool, (v = false /\ w = true) -> v = w ->
      (fun v w : Bool => v = true /\ w = false) v w) /\
    Not (exists v : Bool, (fun v w : Bool => v = true /\ w = false) v true) := by
  refine And.intro ?_ ?_
  . intro v w h e
    rw [h.1, h.2] at e
    exact Bool.noConfusion e
  . intro h
    cases h with
    | intro v hv => exact Bool.noConfusion hv.2

/-- A0046, `less_evil_better` decisive (countermodel) A world with less evil and the same other
    goods exists, but in this ordering nothing is better than anything (evil does not count in
    the comparison). `comparison` holds; no world is better than the actual one. -/
theorem voltaire_needs_less_evil_better :
    (exists v : Bool, (v = false /\ true = true) /\ True) /\
    Not (exists v : Bool, (fun _ _ : Bool => False) v true) := by
  refine And.intro (Exists.intro false (And.intro (And.intro rfl rfl) trivial)) ?_
  intro h
  cases h with
  | intro _ hv => exact hv

/-- A0046 vs A0043 (INCONSISTENT) Leibniz's premises of A0043 and Voltaire's comparison premises
    cannot all hold: A0043 makes the actual world a best world, the comparison gives a better
    one. Logic does not say which premise to give up: Leibniz denies `comparison` (Theodicy 9:
    "I deny that then it would have been better"), the critic denies a premise of A0043. -/
theorem leibniz_voltaire_inconsistent {W : Type} (better LessEvil SameGoods : W -> W -> Prop)
    (Creates : W -> Prop) (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual)
    (best_exists : exists b, Best better b)
    (comparison : exists v, LessEvil v actual /\ SameGoods v actual)
    (less_evil_better : forall v w, LessEvil v w -> SameGoods v w -> better v w) : False := by
  have hbest : Best better actual :=
    leibniz_actual_is_best better Creates actual Omnipotent Omniscient WhollyGood god
      creates_best one_actual best_exists
  cases voltaire_valid_with_comparison better LessEvil SameGoods actual comparison
      less_evil_better with
  | intro v hv => exact hbest v hv

end Classics.Evil
