/-
  NEGATIVE CONTROL for A0153 - Reid's brave officer against Locke's criterion of personal identity

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with a premise removed or replaced.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace PersonalIdentity.Locke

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

theorem SP1_general_is_boy_twin {S : Type} (Conscious Same : S -> S -> Prop) (boy officer general : S)
    (reaches : forall x y, Conscious x y -> Same x y)
    (reidStep : Same general officer -> Same officer boy -> Same general boy)
    (officerRecalls : Conscious officer boy)
    (generalRecalls : Conscious general officer) :
    Same general boy := by
  have reidStep : Same general officer -> Same officer boy -> Same general boy := by assumption
  exact reidStep (reaches general officer generalRecalls) (reaches officer boy officerRecalls)

theorem SP1_general_is_not_boy_twin {S : Type} (Conscious Same : S -> S -> Prop) (boy general : S)
    (noFurther : forall x y, Same x y -> Conscious x y)
    (forgotten : Not (Conscious general boy)) :
    Not (Same general boy) := by
  have forgotten : Not (Conscious general boy) := by assumption
  exact fun same => forgotten (noFurther general boy same)

theorem SP1_brave_officer_twin {S : Type} (Conscious Same : S -> S -> Prop) (boy officer general : S)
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

-- CONTROL A0153.1 SP1_general_is_boy: Reid's step removed; SP1_no_transitivity_model satisfies every other premise and falsifies the conclusion
theorem SP1_general_is_boy_control {S : Type} (Conscious Same : S -> S -> Prop) (boy officer general : S)
    (reaches : forall x y, Conscious x y -> Same x y)
    (officerRecalls : Conscious officer boy)
    (generalRecalls : Conscious general officer) :
    Same general boy := by
  have reidStep : Same general officer -> Same officer boy -> Same general boy := by assumption
  exact reidStep (reaches general officer generalRecalls) (reaches officer boy officerRecalls)

-- CONTROL A0153.2 SP1_general_is_not_boy: the lost memory removed; SP1_two_facts_models, first part, satisfies the other premise and falsifies the conclusion
theorem SP1_general_is_not_boy_control {S : Type} (Conscious Same : S -> S -> Prop) (boy general : S)
    (noFurther : forall x y, Same x y -> Conscious x y) :
    Not (Same general boy) := by
  have forgotten : Not (Conscious general boy) := by assumption
  exact fun same => forgotten (noFurther general boy same)

-- CONTROL A0153.3 SP1_brave_officer: Reid's step removed; SP1_no_transitivity_model satisfies every other premise
theorem SP1_brave_officer_control {S : Type} (Conscious Same : S -> S -> Prop) (boy officer general : S)
    (reaches : forall x y, Conscious x y -> Same x y)
    (noFurther : forall x y, Same x y -> Conscious x y)
    (officerRecalls : Conscious officer boy)
    (generalRecalls : Conscious general officer)
    (forgotten : Not (Conscious general boy)) :
    False := by
  have reidStep : Same general officer -> Same officer boy -> Same general boy := by assumption
  exact forgotten (noFurther general boy (reidStep (reaches general officer generalRecalls)
    (reaches officer boy officerRecalls)))

end PersonalIdentity.Locke
