/-
  PHASE 2 - arguments found by the systematic search (2026-12-06), not yet covered.
  Lean 4, core only.

  Sources: SEP "Abortion" (plato.stanford.edu/entries/abortion), IEP "Abortion"
  (iep.utm.edu/abortion), and public-debate sources listed in abortion/POSITIONS.md. Arguments
  that are purely FACTUAL and scientifically disputed (fetal pain timing, post-abortion
  harm, Turnaway outcomes, maternal mortality comparisons) are not logic: they are
  listed in abortion/POSITIONS.md as premises with the dispute flagged.
-/

namespace Phase2Additional

variable {Act Being : Type}

/-- IA1 (VALID) Impairment argument (Hendricks 2019): it GRANTS that the fetus is not a
    person. Causing fetal alcohol syndrome is wrong; an act that impairs more is at
    least as wrong; killing impairs more than FAS; so abortion is wrong. Contested
    premise (Raesaenen 2020, Crummett 2021): whether killing "impairs" at all - the FAS
    child lives with the harm, the killed fetus has no life left to be impaired. -/
theorem IA1_impairment_argument
    (Impairment : Act -> Nat) (Wrong : Act -> Prop) (causeFAS abortion : Act)
    (fasIsWrong : Wrong causeFAS)
    (moreImpairmentNoLessWrong : forall a b, Impairment a <= Impairment b -> Wrong a -> Wrong b)
    (killingImpairsMore : Impairment causeFAS <= Impairment abortion) :
    Wrong abortion :=
  moreImpairmentNoLessWrong causeFAS abortion killingImpairsMore fasIsWrong

/-- AF1 (VALID) Actual Future Principle (Harman 1999): an early fetus has moral status
    only if it WILL in fact become a person. An abortion prevents that future, so the
    aborted fetus never had status. Price: the status of the being is fixed by the very
    act being judged. (Laws.CS1 is a different schema: it compares offence
    classifications and has no status predicate.) -/
theorem AF1_actual_future_principle
    (HasStatus WillBecomePerson Aborted : Prop)
    (principle : HasStatus <-> WillBecomePerson)
    (abortionPreventsIt : Aborted -> Not WillBecomePerson)
    (aborted : Aborted) :
    Not HasStatus :=
  fun h => abortionPreventsIt aborted ((principle.mp h))

/-- CT1 (INCONSISTENT) Contractarianism (Gauthier, per IEP): rights exist only for those
    who can be party to an agreement; a fetus cannot. It proves too much: an infant
    cannot be party to an agreement either. -/
theorem CT1_contractarianism_proves_too_much
    (RightToLife CanBePartyToAgreement : Being -> Prop) (infant : Being)
    (rule : forall x, RightToLife x -> CanBePartyToAgreement x)
    (cannot : Not (CanBePartyToAgreement infant))
    (infantHasRight : RightToLife infant) :
    False :=
  cannot (rule infant infantHasRight)

/-- DE1 (INCONSISTENT) Double effect (Catholic tradition, Foot 1967): a death INTENDED
    as a means is never permitted; a death foreseen as a side effect may be. Removing a
    cancerous uterus (the fetus dies as a side effect) passes; a craniotomy to save the
    mother (the death is the means) does not. DR8 alone ("killing an
    innocent only if necessary to save a life") only prohibits; the added life-saving
    permission (`dr8Exception`: necessary to save a life => permissible), which the
    qualified-norm position adopts, PERMITS the craniotomy: the two norms contradict on that case. The qualified-norm position is less strict than double effect. -/
theorem DE1_double_effect_vs_DR8_on_craniotomy
    (IntendedAsMeans NecessaryToSaveALife Permissible : Act -> Prop) (craniotomy : Act)
    (doubleEffect : forall a, IntendedAsMeans a -> Not (Permissible a))
    (dr8Exception : forall a, NecessaryToSaveALife a -> Permissible a)
    (means : IntendedAsMeans craniotomy) (necessary : NecessaryToSaveALife craniotomy) :
    False :=
  doubleEffect craniotomy means (dr8Exception craniotomy necessary)

/-- CQ1 (INVALID) "It is my choice, so it is permissible" read as an inference:
    choosing an act does not make it permissible (countermodel); the question is what
    is chosen. This shows the inference invalid, not that anyone reasoned in a
    circle. -/
theorem CQ1_choice_does_not_make_permissible :
    Not (forall (Act : Type) (Chosen Permissible : Act -> Prop) (a : Act),
      Chosen a -> Permissible a) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial

/-- WP1 (INCONSISTENT) "The fetus as patient": medicine treats a WANTED fetus as a patient
    (fetal surgery) and an unwanted one of the same age as removable. With "whether a
    being is a patient does not depend on whether someone wants it", contradiction:
    same structure as Laws.CS1. -/
theorem WP1_status_depends_on_being_wanted
    (IsPatient : Being -> Prop) (wantedFetus unwantedFetus : Being)
    (sameAgeSameStatus : IsPatient wantedFetus <-> IsPatient unwantedFetus)
    (wanted : IsPatient wantedFetus) (unwanted : Not (IsPatient unwantedFetus)) :
    False :=
  unwanted (sameAgeSameStatus.mp wanted)

/-- SE1 (VALID) Sex-equality argument (Siegel, Ginsburg): a law that burdens only women,
    for a reason NOT grounded in biology, is sex discrimination. -/
theorem SE1_sex_equality_with_its_premise
    (BurdensOnlyWomen GroundedInBiology Discriminatory : Act -> Prop) (ban : Act)
    (rule : forall a, BurdensOnlyWomen a -> Not (GroundedInBiology a) -> Discriminatory a)
    (only : BurdensOnlyWomen ban) (notBiological : Not (GroundedInBiology ban)) :
    Discriminatory ban :=
  rule ban only notBiological

/-- SE2 (INVALID) Without that premise it does not follow: a burden falling only on women
    because only women gestate (biology) is not shown discriminatory by its incidence
    alone (countermodel). Whether the burden is "grounded in biology" is the contested
    premise (critics: Girgis 2022). -/
theorem SE2_incidence_alone_is_not_discrimination :
    Not (forall (Act : Type) (BurdensOnlyWomen Discriminatory : Act -> Prop) (a : Act),
      BurdensOnlyWomen a -> Discriminatory a) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial

/-- CN1 (INCONSISTENT) "What a person's conscience approves is permissible for them"
    (one reading of the conscience argument) proves too much: some consciences approve
    acts everyone holds wrong. The principle alone is satisfiable; the contradiction
    needs the added case of an approved act that is impermissible (`approved`,
    `wrong`). -/
theorem CN1_conscience_principle_proves_too_much
    (ConscienceApproves Permissible : Act -> Prop) (wrongAct : Act)
    (principle : forall a, ConscienceApproves a -> Permissible a)
    (approved : ConscienceApproves wrongAct) (wrong : Not (Permissible wrongAct)) :
    False :=
  wrong (principle wrongAct approved)

/-- CL1 (INVALID) Answer to a tu quoque against pro-life supporters of the death
    penalty: the principle "never kill an INNOCENT" says nothing about executing the
    guilty (countermodel), so holding both is not inconsistent. -/
theorem CL1_innocence_principle_allows_execution :
    Not (forall (Act : Type) (KillsAnInnocent Permissible : Act -> Prop) (execution : Act),
      (forall a, KillsAnInnocent a -> Not (Permissible a)) -> Not (Permissible execution)) := by
  intro h
  exact h Unit (fun _ => False) (fun _ => True) () (fun _ hk => False.elim hk) trivial

/-- CL2 (INCONSISTENT) But with the WIDER principle "never kill a human being" (the
    consistent life ethic), supporting the death penalty contradicts it. Which principle
    a pro-life person holds decides whether the tu quoque lands. -/
theorem CL2_never_kill_a_human_being_vs_death_penalty
    (KillsAHumanBeing Permissible : Act -> Prop) (execution : Act)
    (principle : forall a, KillsAHumanBeing a -> Not (Permissible a))
    (kills : KillsAHumanBeing execution) (supported : Permissible execution) :
    False :=
  principle execution kills supported

end Phase2Additional
