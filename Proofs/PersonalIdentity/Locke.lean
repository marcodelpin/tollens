/-
  Personal identity: Locke, Essay II.xxvii (F0184), Reid's brave officer (F0185), and the amendment by
  overlapping memories (Grice 1941, F0188). One block per row (A0153-A0155) of personal-identity/README.md.
  "Same x y" is read "x, a later stage, is the same person as the earlier stage y"; "Conscious x y" is read
  "x is, or can become, conscious of the actions of y" (Essay II.xxvii.17: "CAN join itself").

  Lean checks what follows from which premises; it does not say which premises are true.
-/

namespace PersonalIdentity.Locke

/-! ## A0153 - Reid's brave officer against Locke's criterion of personal identity -/

/-- Three stages of one life: the boy flogged at school, the officer who takes the standard, the general. -/
inductive Stage where
  | boy
  | officer
  | general

/-- Who is, or can become, conscious of whose actions in Reid's story: each stage of its own, the officer
    of the boy's, the general of the officer's; the general cannot become conscious of the boy's. -/
inductive Recalls : Stage -> Stage -> Prop where
  | own (x : Stage) : Recalls x x
  | school : Recalls Stage.officer Stage.boy
  | campaign : Recalls Stage.general Stage.officer

-- SP1_general_is_boy (VALID). One line per hypothesis, what it means:
--   reaches [Locke's premise]: whoever is, or can become, conscious of an action of y is the same person as y (Essay II.xxvii.17, F0184: "That with which the consciousness of this present thinking thing CAN join itself, makes the same person"; II.xxvii.16: "whatever has the consciousness of present and past actions, is the same person to whom they both belong")
--   reidStep [Reid's premise]: if the general is the same person as the officer and the officer as the boy, the general is the same person as the boy (Reid 1785, F0185: "Whence it follows, if there be any truth in logic, that the general is the same person with him who was flogged at school")
--   officerRecalls [fact, stipulated]: the officer is conscious of the boy's flogging (Reid 1785, F0185)
--   generalRecalls [fact, stipulated]: the general is conscious of the officer's taking the standard (Reid 1785, F0185)
/-- A0153 (VALID) First half of Reid's objection: the general is the same person as the boy. -/
theorem SP1_general_is_boy {S : Type} (Conscious Same : S -> S -> Prop) (boy officer general : S)
    (reaches : forall x y, Conscious x y -> Same x y)
    (reidStep : Same general officer -> Same officer boy -> Same general boy)
    (officerRecalls : Conscious officer boy)
    (generalRecalls : Conscious general officer) :
    Same general boy := by
  have reidStep : Same general officer -> Same officer boy -> Same general boy := by assumption
  exact reidStep (reaches general officer generalRecalls) (reaches officer boy officerRecalls)

-- SP1_general_is_not_boy (VALID). One line per hypothesis, what it means:
--   noFurther [Locke's premise]: x is the same person as y only if x is, or can become, conscious of y's actions (Essay II.xxvii.21, F0184: personal identity cannot "reach any further than that does"; II.xxvii.17: "as far as that consciousness reaches, and no further")
--   forgotten [fact, stipulated]: the general "had absolutely lost the consciousness" of the boy's flogging (Reid 1785, F0185), read here as: he is not, and cannot become, conscious of it
/-- A0153 (VALID) Second half of Reid's objection: the general is not the same person as the boy. -/
theorem SP1_general_is_not_boy {S : Type} (Conscious Same : S -> S -> Prop) (boy general : S)
    (noFurther : forall x y, Same x y -> Conscious x y)
    (forgotten : Not (Conscious general boy)) :
    Not (Same general boy) := by
  have forgotten : Not (Conscious general boy) := by assumption
  exact fun same => forgotten (noFurther general boy same)

-- SP1_brave_officer (INCONSISTENT). One line per hypothesis, what it means:
--   reaches [Locke's premise]: as in SP1_general_is_boy (Essay II.xxvii.16 and 17, F0184)
--   noFurther [Locke's premise]: as in SP1_general_is_not_boy (Essay II.xxvii.17 and 21, F0184)
--   reidStep [Reid's premise]: as in SP1_general_is_boy (Reid 1785, F0185)
--   officerRecalls [fact, stipulated]: as in SP1_general_is_boy (Reid 1785, F0185)
--   generalRecalls [fact, stipulated]: as in SP1_general_is_boy (Reid 1785, F0185)
--   forgotten [fact, stipulated]: as in SP1_general_is_not_boy (Reid 1785, F0185)
/-- A0153 (INCONSISTENT) Reid's objection: Locke's criterion in both directions, Reid's step and the
    three facts of the story cannot all hold. -/
theorem SP1_brave_officer {S : Type} (Conscious Same : S -> S -> Prop) (boy officer general : S)
    (reaches : forall x y, Conscious x y -> Same x y)
    (noFurther : forall x y, Same x y -> Conscious x y)
    (reidStep : Same general officer -> Same officer boy -> Same general boy)
    (officerRecalls : Conscious officer boy)
    (generalRecalls : Conscious general officer)
    (forgotten : Not (Conscious general boy)) :
    False := by
  have reidStep : Same general officer -> Same officer boy -> Same general boy := by assumption
  exact forgotten (noFurther general boy (reidStep (reaches general officer generalRecalls)
    (reaches officer boy officerRecalls)))

/-- A0153 (CONSISTENT) The three facts, with `reaches` and transitivity for all stages, of which Reid's step
    is one case: every stage is the same person. Without `noFurther` nothing goes wrong. -/
theorem SP1_facts_model :
    exists (Conscious Same : Stage -> Stage -> Prop),
      (Conscious Stage.officer Stage.boy /\ Conscious Stage.general Stage.officer /\
        Not (Conscious Stage.general Stage.boy)) /\
      (forall x y, Conscious x y -> Same x y) /\
      (forall x y z, Same x y -> Same y z -> Same x z) :=
  Exists.intro Recalls (Exists.intro (fun _ _ => True)
    (And.intro (And.intro Recalls.school (And.intro Recalls.campaign (fun h => nomatch h)))
      (And.intro (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial))))

/-- A0153 (CONSISTENT) The three facts with Locke's criterion in both directions, without
    Reid's step, which fails here: "same person" is then exactly "is conscious of the actions of". -/
theorem SP1_no_transitivity_model :
    exists (Conscious Same : Stage -> Stage -> Prop),
      (Conscious Stage.officer Stage.boy /\ Conscious Stage.general Stage.officer /\
        Not (Conscious Stage.general Stage.boy)) /\
      (forall x y, Conscious x y -> Same x y) /\
      (forall x y, Same x y -> Conscious x y) :=
  Exists.intro Recalls (Exists.intro Recalls
    (And.intro (And.intro Recalls.school (And.intro Recalls.campaign (fun h => nomatch h)))
      (And.intro (fun _ _ h => h) (fun _ _ h => h))))

/-- A0153 (CONSISTENT) The three facts with `noFurther` and transitivity for all stages, of which Reid's
    step is one case, without `reaches`: each stage is the same person as itself only. -/
theorem SP1_no_reaches_model :
    exists (Conscious Same : Stage -> Stage -> Prop),
      (Conscious Stage.officer Stage.boy /\ Conscious Stage.general Stage.officer /\
        Not (Conscious Stage.general Stage.boy)) /\
      (forall x y, Same x y -> Conscious x y) /\
      (forall x y z, Same x y -> Same y z -> Same x z) :=
  Exists.intro Recalls (Exists.intro (fun x y => x = y)
    (And.intro (And.intro Recalls.school (And.intro Recalls.campaign (fun h => nomatch h)))
      (And.intro (fun x _ h => h.subst (motive := fun z => Recalls x z) (Recalls.own x))
        (fun _ _ _ h k => h.trans k))))

/-- A0153 (CONSISTENT) Locke's criterion in both directions and transitivity for all stages, of which
    Reid's step is one case, with two of the three facts, whichever fact is left out: nothing forgotten;
    no memory of the school; no memory of the campaign. -/
theorem SP1_two_facts_models :
    (exists (Conscious Same : Stage -> Stage -> Prop),
      (forall x y, Conscious x y -> Same x y) /\ (forall x y, Same x y -> Conscious x y) /\
      (forall x y z, Same x y -> Same y z -> Same x z) /\
      Conscious Stage.officer Stage.boy /\ Conscious Stage.general Stage.officer) /\
    (exists (Conscious Same : Stage -> Stage -> Prop),
      (forall x y, Conscious x y -> Same x y) /\ (forall x y, Same x y -> Conscious x y) /\
      (forall x y z, Same x y -> Same y z -> Same x z) /\
      Conscious Stage.general Stage.officer /\ Not (Conscious Stage.general Stage.boy)) /\
    (exists (Conscious Same : Stage -> Stage -> Prop),
      (forall x y, Conscious x y -> Same x y) /\ (forall x y, Same x y -> Conscious x y) /\
      (forall x y z, Same x y -> Same y z -> Same x z) /\
      Conscious Stage.officer Stage.boy /\ Not (Conscious Stage.general Stage.boy)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . exact Exists.intro (fun _ _ => True) (Exists.intro (fun _ _ => True)
      (And.intro (fun _ _ h => h) (And.intro (fun _ _ h => h)
        (And.intro (fun _ _ _ _ h => h) (And.intro trivial trivial)))))
  . refine Exists.intro (fun x y => x = Stage.boy <-> y = Stage.boy)
      (Exists.intro (fun x y => x = Stage.boy <-> y = Stage.boy)
        (And.intro (fun _ _ h => h) (And.intro (fun _ _ h => h)
          (And.intro (fun _ _ _ h k => h.trans k) (And.intro ?_ ?_)))))
    . exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
    . exact fun h => nomatch h.mpr rfl
  . refine Exists.intro (fun x y => x = Stage.general <-> y = Stage.general)
      (Exists.intro (fun x y => x = Stage.general <-> y = Stage.general)
        (And.intro (fun _ _ h => h) (And.intro (fun _ _ h => h)
          (And.intro (fun _ _ _ h k => h.trans k) (And.intro ?_ ?_)))))
    . exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
    . exact fun h => nomatch h.mp rfl

/-! ## A0154 - the amendment by overlapping chains of memory -/

/-- A chain of memories from x back to y: x is, or can become, conscious of y's actions, or of the
    actions of some stage from which a chain leads back to y. Any finite number of links. -/
inductive Chain {S : Type} (Conscious : S -> S -> Prop) : S -> S -> Prop where
  | link {x y : S} : Conscious x y -> Chain Conscious x y
  | step {x y z : S} : Conscious x y -> Chain Conscious y z -> Chain Conscious x z

/-- Two chains, one ending where the other starts, make one chain. -/
theorem SP2_chain_join {S : Type} {Conscious : S -> S -> Prop} {x y z : S}
    (first : Chain Conscious x y) (second : Chain Conscious y z) : Chain Conscious x z := by
  induction first with
  | link h => exact Chain.step h second
  | step h _ ih => exact Chain.step h (ih second)

-- SP2_general_is_boy_by_chain (VALID). One line per hypothesis, what it means:
--   chainReaches [Grice's premise]: whoever is linked to y by a chain of memories is the same person as y (Grice 1941, F0188, his "preliminary shot", later amended: in a series of states not belonging to one person "this will not be the case"; also reported in SEP 2023, F0187)
--   officerRecalls [fact, stipulated]: the officer is conscious of the boy's flogging (Reid 1785, F0185)
--   generalRecalls [fact, stipulated]: the general is conscious of the officer's taking the standard (Reid 1785, F0185)
/-- A0154 (VALID) The reply to Reid's objection by overlapping memories: the general is the same person as
    the boy, whether or not he remembers the flogging. -/
theorem SP2_general_is_boy_by_chain {S : Type} (Conscious Same : S -> S -> Prop)
    (boy officer general : S)
    (chainReaches : forall x y, Chain Conscious x y -> Same x y)
    (officerRecalls : Conscious officer boy)
    (generalRecalls : Conscious general officer) :
    Same general boy := by
  have chainReaches : forall x y, Chain Conscious x y -> Same x y := by assumption
  exact chainReaches general boy (Chain.step generalRecalls (Chain.link officerRecalls))

-- SP2_transitivity_follows (VALID). One line per hypothesis, what it means:
--   chainReaches [Grice's premise]: as in SP2_general_is_boy_by_chain (Grice 1941, F0188)
--   chainNoFurther [Grice's premise]: x is the same person as y only if x is y itself or a chain of memories leads from x back to y (Grice 1941, F0188, his "preliminary shot", later amended: "in a series of total temporary states belonging to one person, every t.t.s. [...] will contain as an element a memory of some experience which is an element in the temporally preceding member of the series")
/-- A0154 (VALID) With the chain criterion in both directions transitivity is a consequence and needs
    no premise of its own. -/
theorem SP2_transitivity_follows {S : Type} (Conscious Same : S -> S -> Prop)
    (chainReaches : forall x y, Chain Conscious x y -> Same x y)
    (chainNoFurther : forall x y, Same x y -> x = y \/ Chain Conscious x y) :
    forall x y z, Same x y -> Same y z -> Same x z := by
  have chainNoFurther : forall x y, Same x y -> x = y \/ Chain Conscious x y := by assumption
  intro x y z h k
  cases chainNoFurther x y h with
  | inl e => subst e; exact k
  | inr c =>
    cases chainNoFurther y z k with
    | inl e => subst e; exact h
    | inr d => exact chainReaches x z (SP2_chain_join c d)

-- SP2_direct_limit_fails (VALID). One line per hypothesis, what it means:
--   chainReaches [Grice's premise]: as in SP2_general_is_boy_by_chain (Grice 1941, F0188)
--   officerRecalls [fact, stipulated]: the officer is conscious of the boy's flogging (Reid 1785, F0185)
--   generalRecalls [fact, stipulated]: the general is conscious of the officer's taking the standard (Reid 1785, F0185)
--   forgotten [fact, stipulated]: the general had lost the consciousness of the boy's flogging (Reid 1785, F0185), read here as: he is not, and cannot become, conscious of it
/-- A0154 (VALID) What the chain criterion no longer says: on the chain criterion and the facts of the
    story, Locke's limit, "as far as that consciousness reaches, and no further", is false when read of
    direct consciousness. -/
theorem SP2_direct_limit_fails {S : Type} (Conscious Same : S -> S -> Prop)
    (boy officer general : S)
    (chainReaches : forall x y, Chain Conscious x y -> Same x y)
    (officerRecalls : Conscious officer boy)
    (generalRecalls : Conscious general officer)
    (forgotten : Not (Conscious general boy)) :
    Not (forall x y, Same x y -> Conscious x y) := by
  have forgotten : Not (Conscious general boy) := by assumption
  exact fun noFurther => forgotten (noFurther general boy
    (chainReaches general boy (Chain.step generalRecalls (Chain.link officerRecalls))))

-- SP2_unrecalled_stage (VALID). One line per hypothesis, what it means:
--   chainNoFurther [Grice's premise]: as in SP2_transitivity_follows (Grice 1941, F0188)
--   unrecalled [fact, stipulated]: no stage, the sleeper included, is or can become conscious of anything the sleeper does or feels (dreamless sleep, SEP "Personal Identity" 2023, F0187)
/-- A0154 (VALID) An objection the chain does not answer: nobody else, at any time, is the same person
    as a dreamless sleeper whom no stage recalls. -/
theorem SP2_unrecalled_stage {S : Type} (Conscious Same : S -> S -> Prop) (asleep : S)
    (chainNoFurther : forall x y, Same x y -> x = y \/ Chain Conscious x y)
    (unrecalled : forall x, Not (Conscious x asleep)) :
    forall x, Same x asleep -> x = asleep := by
  have chainNoFurther : forall x y, Same x y -> x = y \/ Chain Conscious x y := by assumption
  have noChain : forall x y, Chain Conscious x y -> y = asleep -> False := by
    intro x y chain
    induction chain with
    | link h => intro e; subst e; exact unrecalled _ h
    | step _ _ ih => exact ih
  exact fun x same => (chainNoFurther x asleep same).elim (fun e => e)
    (fun chain => (noChain x asleep chain rfl).elim)

/-- A0154 (CONSISTENT) Witness: the chain criterion in both directions with the three facts of Reid's
    story. -/
theorem SP2_chain_model :
    exists (Conscious Same : Stage -> Stage -> Prop),
      (forall x y, Chain Conscious x y -> Same x y) /\
      (forall x y, Same x y -> x = y \/ Chain Conscious x y) /\
      Conscious Stage.officer Stage.boy /\ Conscious Stage.general Stage.officer /\
      Not (Conscious Stage.general Stage.boy) :=
  Exists.intro Recalls (Exists.intro (Chain Recalls)
    (And.intro (fun _ _ h => h) (And.intro (fun _ _ h => Or.inr h)
      (And.intro Recalls.school (And.intro Recalls.campaign (fun h => nomatch h))))))

/-- One night: the evening before, the dreamless sleep, the morning after. -/
inductive Night where
  | evening
  | asleep
  | morning

/-- In the morning the evening is remembered and the sleep is not. -/
inductive NightRecalls : Night -> Night -> Prop where
  | evening : NightRecalls Night.evening Night.evening
  | morning : NightRecalls Night.morning Night.morning
  | dayBefore : NightRecalls Night.morning Night.evening

/-- A0154 (CONSISTENT) Witness: the chain criterion in both directions with an unrecalled sleep, where
    the one who wakes is the same person as the one of the evening before, and the sleeper as himself. -/
theorem SP2_night_model :
    exists (Conscious Same : Night -> Night -> Prop),
      (forall x y, Chain Conscious x y -> Same x y) /\
      (forall x y, Same x y -> x = y \/ Chain Conscious x y) /\
      (forall x, Not (Conscious x Night.asleep)) /\
      Same Night.morning Night.evening /\ Same Night.asleep Night.asleep :=
  Exists.intro NightRecalls (Exists.intro (fun x y => x = y \/ Chain NightRecalls x y)
    (And.intro (fun _ _ h => Or.inr h) (And.intro (fun _ _ h => h)
      (And.intro (fun _ h => nomatch h)
        (And.intro (Or.inr (Chain.link NightRecalls.dayBefore)) (Or.inl rfl))))))

/-! ## A0155 - same person and same man in Locke -/

/-- Locke's case: the prince, the cobbler, and the one who has the cobbler's body and the prince's soul. -/
inductive Being where
  | prince
  | cobbler
  | after

/-- Each is, or can become, conscious of its own actions; the one after the exchange also of the prince's. -/
inductive Carries : Being -> Being -> Prop where
  | own (x : Being) : Carries x x
  | soul : Carries Being.after Being.prince

/-- Each shares its own life; the one after the exchange also the life of the cobbler's body. -/
inductive Lives : Being -> Being -> Prop where
  | own (x : Being) : Lives x x
  | body : Lives Being.after Being.cobbler

-- SP3_prince_in_cobbler (VALID). One line per hypothesis, what it means:
--   reaches [Locke's premise]: whoever is, or can become, conscious of an action of y is the same person as y (Essay II.xxvii.16 and 17, F0184)
--   manNoFurther [Locke's premise]: x is the same man as y only if x shares the same continued life of the same organized body (Essay II.xxvii.6, F0184: "in nothing but a participation of the same continued life")
--   carries [fact, stipulated]: the one after the exchange has "the consciousness of the prince's past life" (Essay II.xxvii.15, F0184)
--   otherLife [fact, stipulated]: the one after the exchange does not share the continued life of the prince's body (Essay II.xxvii.15, F0184, speaks of the body only; the clause on the life is RECONSTRUCTED)
/-- A0155 (VALID) Locke's prince: the same person as the prince and not the same man. -/
theorem SP3_prince_in_cobbler {S : Type} (Conscious SameLife SamePerson SameMan : S -> S -> Prop)
    (prince after : S)
    (reaches : forall x y, Conscious x y -> SamePerson x y)
    (manNoFurther : forall x y, SameMan x y -> SameLife x y)
    (carries : Conscious after prince)
    (otherLife : Not (SameLife after prince)) :
    SamePerson after prince /\ Not (SameMan after prince) := by
  have otherLife : Not (SameLife after prince) := by assumption
  exact And.intro (reaches after prince carries)
    (fun same => otherLife (manNoFurther after prince same))

-- SP3_same_man_other_person (VALID). One line per hypothesis, what it means:
--   manReaches [Locke's premise]: whoever shares the same continued life of the same organized body is the same man (Essay II.xxvii.6, F0184)
--   noFurther [Locke's premise]: x is the same person as y only if x is, or can become, conscious of y's actions (Essay II.xxvii.17 and 21, F0184)
--   sameLife [fact, stipulated]: the one who has forgotten shares the continued life of the one who acted (Essay II.xxvii.20, F0184, says only that "I" is applied to "the MAN only"; the clause on the life is RECONSTRUCTED from II.xxvii.6)
--   forgotten [fact, stipulated]: the memory is lost "beyond a possibility of retrieving" (Essay II.xxvii.20, F0184)
/-- A0155 (VALID) Locke's answer to the objection from lost memory: the same man, not the same person. -/
theorem SP3_same_man_other_person {S : Type}
    (Conscious SameLife SamePerson SameMan : S -> S -> Prop) (past now : S)
    (manReaches : forall x y, SameLife x y -> SameMan x y)
    (noFurther : forall x y, SamePerson x y -> Conscious x y)
    (sameLife : SameLife now past)
    (forgotten : Not (Conscious now past)) :
    SameMan now past /\ Not (SamePerson now past) := by
  have forgotten : Not (Conscious now past) := by assumption
  exact And.intro (manReaches now past sameLife)
    (fun same => forgotten (noFurther now past same))

-- SP3_presumption (INCONSISTENT). One line per hypothesis, what it means:
--   presumption [definition]: whoever is the same man is the same person (the presumption Locke reports, "the same man being presumed to be the same person", Essay II.xxvii.20, F0184)
--   manReaches [Locke's premise]: as in SP3_same_man_other_person (Essay II.xxvii.6, F0184)
--   noFurther [Locke's premise]: as in SP3_same_man_other_person (Essay II.xxvii.17 and 21, F0184)
--   sameLife [fact, stipulated]: as in SP3_same_man_other_person (Essay II.xxvii.20, F0184); the clause on the life is RECONSTRUCTED
--   forgotten [fact, stipulated]: as in SP3_same_man_other_person (Essay II.xxvii.20, F0184)
/-- A0155 (INCONSISTENT) The presumption behind the objection, that the same man is the same person,
    with Locke's two accounts and one lost memory. -/
theorem SP3_presumption {S : Type}
    (Conscious SameLife SamePerson SameMan : S -> S -> Prop) (past now : S)
    (presumption : forall x y, SameMan x y -> SamePerson x y)
    (manReaches : forall x y, SameLife x y -> SameMan x y)
    (noFurther : forall x y, SamePerson x y -> Conscious x y)
    (sameLife : SameLife now past)
    (forgotten : Not (Conscious now past)) :
    False := by
  have presumption : forall x y, SameMan x y -> SamePerson x y := by assumption
  exact forgotten (noFurther now past (presumption now past (manReaches now past sameLife)))

/-- A0155 (CONSISTENT) Witness: both of Locke's accounts, in both directions, with the exchange. The one
    after it is the same person as the prince and not the same man; and the same man as the
    cobbler, of whose actions he is not conscious, and not the same person. -/
theorem SP3_exchange_model :
    exists (Conscious SameLife SamePerson SameMan : Being -> Being -> Prop),
      (forall x y, Conscious x y -> SamePerson x y) /\
      (forall x y, SamePerson x y -> Conscious x y) /\
      (forall x y, SameLife x y -> SameMan x y) /\
      (forall x y, SameMan x y -> SameLife x y) /\
      (Conscious Being.after Being.prince /\ Not (SameLife Being.after Being.prince)) /\
      (SameLife Being.after Being.cobbler /\ Not (Conscious Being.after Being.cobbler)) :=
  Exists.intro Carries (Exists.intro Lives (Exists.intro Carries (Exists.intro Lives
    (And.intro (fun _ _ h => h) (And.intro (fun _ _ h => h) (And.intro (fun _ _ h => h)
      (And.intro (fun _ _ h => h) (And.intro
        (And.intro Carries.soul (fun h => nomatch h))
        (And.intro Lives.body (fun h => nomatch h))))))))))

end PersonalIdentity.Locke
