/-
  NEGATIVE CONTROL for A0155 - same person and same man in Locke

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with a premise removed or replaced.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace PersonalIdentity.Locke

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

theorem SP3_prince_in_cobbler_twin {S : Type} (Conscious SameLife SamePerson SameMan : S -> S -> Prop)
    (prince after : S)
    (reaches : forall x y, Conscious x y -> SamePerson x y)
    (manNoFurther : forall x y, SameMan x y -> SameLife x y)
    (carries : Conscious after prince)
    (otherLife : Not (SameLife after prince)) :
    SamePerson after prince /\ Not (SameMan after prince) := by
  have otherLife : Not (SameLife after prince) := by assumption
  exact And.intro (reaches after prince carries)
    (fun same => otherLife (manNoFurther after prince same))

theorem SP3_same_man_other_person_twin {S : Type}
    (Conscious SameLife SamePerson SameMan : S -> S -> Prop) (past now : S)
    (manReaches : forall x y, SameLife x y -> SameMan x y)
    (noFurther : forall x y, SamePerson x y -> Conscious x y)
    (sameLife : SameLife now past)
    (forgotten : Not (Conscious now past)) :
    SameMan now past /\ Not (SamePerson now past) := by
  have forgotten : Not (Conscious now past) := by assumption
  exact And.intro (manReaches now past sameLife)
    (fun same => forgotten (noFurther now past same))

theorem SP3_presumption_twin {S : Type}
    (Conscious SameLife SamePerson SameMan : S -> S -> Prop) (past now : S)
    (presumption : forall x y, SameMan x y -> SamePerson x y)
    (manReaches : forall x y, SameLife x y -> SameMan x y)
    (noFurther : forall x y, SamePerson x y -> Conscious x y)
    (sameLife : SameLife now past)
    (forgotten : Not (Conscious now past)) :
    False := by
  have presumption : forall x y, SameMan x y -> SamePerson x y := by assumption
  exact forgotten (noFurther now past (presumption now past (manReaches now past sameLife)))

-- CONTROL A0155.1 SP3_prince_in_cobbler: the premise that the life is another removed
theorem SP3_prince_in_cobbler_control {S : Type} (Conscious SameLife SamePerson SameMan : S -> S -> Prop)
    (prince after : S)
    (reaches : forall x y, Conscious x y -> SamePerson x y)
    (manNoFurther : forall x y, SameMan x y -> SameLife x y)
    (carries : Conscious after prince) :
    SamePerson after prince /\ Not (SameMan after prince) := by
  have otherLife : Not (SameLife after prince) := by assumption
  exact And.intro (reaches after prince carries)
    (fun same => otherLife (manNoFurther after prince same))

-- CONTROL A0155.2 SP3_same_man_other_person: the lost memory removed
theorem SP3_same_man_other_person_control {S : Type}
    (Conscious SameLife SamePerson SameMan : S -> S -> Prop) (past now : S)
    (manReaches : forall x y, SameLife x y -> SameMan x y)
    (noFurther : forall x y, SamePerson x y -> Conscious x y)
    (sameLife : SameLife now past) :
    SameMan now past /\ Not (SamePerson now past) := by
  have forgotten : Not (Conscious now past) := by assumption
  exact And.intro (manReaches now past sameLife)
    (fun same => forgotten (noFurther now past same))

-- CONTROL A0155.3 SP3_presumption: the presumption removed; SP3_exchange_model satisfies every other premise
theorem SP3_presumption_control {S : Type}
    (Conscious SameLife SamePerson SameMan : S -> S -> Prop) (past now : S)
    (manReaches : forall x y, SameLife x y -> SameMan x y)
    (noFurther : forall x y, SamePerson x y -> Conscious x y)
    (sameLife : SameLife now past)
    (forgotten : Not (Conscious now past)) :
    False := by
  have presumption : forall x y, SameMan x y -> SamePerson x y := by assumption
  exact forgotten (noFurther now past (presumption now past (manReaches now past sameLife)))

end PersonalIdentity.Locke
