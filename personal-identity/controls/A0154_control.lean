/-
  NEGATIVE CONTROL for A0154 - the amendment by overlapping chains of memory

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

theorem SP2_general_is_boy_by_chain_twin {S : Type} (Conscious Same : S -> S -> Prop)
    (boy officer general : S)
    (chainReaches : forall x y, Chain Conscious x y -> Same x y)
    (officerRecalls : Conscious officer boy)
    (generalRecalls : Conscious general officer) :
    Same general boy := by
  have chainReaches : forall x y, Chain Conscious x y -> Same x y := by assumption
  exact chainReaches general boy (Chain.step generalRecalls (Chain.link officerRecalls))

theorem SP2_transitivity_follows_twin {S : Type} (Conscious Same : S -> S -> Prop)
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

theorem SP2_direct_limit_fails_twin {S : Type} (Conscious Same : S -> S -> Prop)
    (boy officer general : S)
    (chainReaches : forall x y, Chain Conscious x y -> Same x y)
    (officerRecalls : Conscious officer boy)
    (generalRecalls : Conscious general officer)
    (forgotten : Not (Conscious general boy)) :
    Not (forall x y, Same x y -> Conscious x y) := by
  have forgotten : Not (Conscious general boy) := by assumption
  exact fun noFurther => forgotten (noFurther general boy
    (chainReaches general boy (Chain.step generalRecalls (Chain.link officerRecalls))))

theorem SP2_unrecalled_stage_twin {S : Type} (Conscious Same : S -> S -> Prop) (asleep : S)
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

-- CONTROL A0154.1 SP2_general_is_boy_by_chain: the chain criterion removed
theorem SP2_general_is_boy_by_chain_control {S : Type} (Conscious Same : S -> S -> Prop)
    (boy officer general : S)
    (officerRecalls : Conscious officer boy)
    (generalRecalls : Conscious general officer) :
    Same general boy := by
  have chainReaches : forall x y, Chain Conscious x y -> Same x y := by assumption
  exact chainReaches general boy (Chain.step generalRecalls (Chain.link officerRecalls))

-- CONTROL A0154.2 SP2_transitivity_follows: the converse half of the chain criterion removed
theorem SP2_transitivity_follows_control {S : Type} (Conscious Same : S -> S -> Prop)
    (chainReaches : forall x y, Chain Conscious x y -> Same x y) :
    forall x y z, Same x y -> Same y z -> Same x z := by
  have chainNoFurther : forall x y, Same x y -> x = y \/ Chain Conscious x y := by assumption
  intro x y z h k
  cases chainNoFurther x y h with
  | inl e => subst e; exact k
  | inr c =>
    cases chainNoFurther y z k with
    | inl e => subst e; exact h
    | inr d => exact chainReaches x z (SP2_chain_join c d)

-- CONTROL A0154.3 SP2_direct_limit_fails: the lost memory removed
theorem SP2_direct_limit_fails_control {S : Type} (Conscious Same : S -> S -> Prop)
    (boy officer general : S)
    (chainReaches : forall x y, Chain Conscious x y -> Same x y)
    (officerRecalls : Conscious officer boy)
    (generalRecalls : Conscious general officer) :
    Not (forall x y, Same x y -> Conscious x y) := by
  have forgotten : Not (Conscious general boy) := by assumption
  exact fun noFurther => forgotten (noFurther general boy
    (chainReaches general boy (Chain.step generalRecalls (Chain.link officerRecalls))))

-- CONTROL A0154.4 SP2_unrecalled_stage: the converse half of the chain criterion removed
theorem SP2_unrecalled_stage_control {S : Type} (Conscious Same : S -> S -> Prop) (asleep : S)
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

end PersonalIdentity.Locke
