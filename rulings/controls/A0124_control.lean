/-
  NEGATIVE CONTROL for A0124 - the step from law n. 219/2017: a person kept alive by life support and capable of deciding may already take the decision to accept death

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise weakened, or a
  claim that a model declared above refutes. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Rulings.Cappato

/-- A0124 (VALID) The step from law n. 219/2017 that the court takes in 242/2019, par. 2.3: a
    person kept alive by life-sustaining treatment and capable of deciding may already, under the
    law in force, take the decision to accept death, by asking for the interruption of that
    treatment together with deep continuous palliative sedation, to which the person consents.
    The request and the consent are conditions inside that permission (`lawfulDeath`). The
    sedation provision is used with its own condition, the patient's consent; the court's
    reading extends it only to the suffering caused by the lawful refusal of life support
    (`refractory`). Irreversibility of the pathology and the intolerable suffering are not used
    by this step. -/
theorem law219_step {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (CapableToAct RequestsWithdrawal ConsentsSedation : P -> Prop)
    (MayRefuse Refractory MayBeSedated MayChooseDeath : P -> Prop)
    -- refusal [legal premise] law n. 219/2017, art. 1, c. 5 (F0159): every person capable of acting may refuse or interrupt any treatment, also one needed to survive
    (refusal : forall p, CapableToAct p -> MayRefuse p)
    -- sedation [legal premise] law n. 219/2017, art. 2, c. 2 (F0159): in the presence of suffering refractory to treatment the physician may use deep continuous palliative sedation in association with pain therapy, with the patient's consent (MayBeSedated p: that sedation may be given to p)
    (sedation : forall p, Refractory p -> ConsentsSedation p -> MayBeSedated p)
    -- capacity [Court's premise] [interpretive premise] full capacity to decide freely counts as capacity to act under law n. 219/2017 (242/2019, par. 2.3, F0156)
    (capacity : forall p, Capable p -> CapableToAct p)
    -- refractory [Court's premise] [interpretive premise] the court reads art. 2, c. 2 as also covering the suffering caused by the patient's lawful refusal of life support; as formalized: for a person kept alive by it, who may refuse it and asks for its interruption, refractory suffering is taken to be present, and that the interruption causes it is assumed inside the premise: RECONSTRUCTED (242/2019, par. 2.3, quoting 207/2018, F0156)
    (refractory : forall p, Sustained p -> MayRefuse p -> RequestsWithdrawal p -> Refractory p)
    -- lawfulDeath [Court's premise] if a person kept alive by life support may refuse it, and the sedation may be given whenever the person asks for the interruption and consents to the sedation, then the law already allows the person to take the decision to accept death by that request, with binding effect on third parties (MayChooseDeath p) (242/2019, par. 2.3, F0156)
    (lawfulDeath : forall p, Sustained p -> MayRefuse p ->
      (RequestsWithdrawal p -> ConsentsSedation p -> MayBeSedated p) -> MayChooseDeath p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p := by
  intro p _ _ hs hc
  exact lawfulDeath p hs (refusal p (capacity p hc))
    (fun hw hcs => sedation p (refractory p hs (refusal p (capacity p hc)) hw) hcs)

theorem law219_step_twin {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (CapableToAct RequestsWithdrawal ConsentsSedation : P -> Prop)
    (MayRefuse Refractory MayBeSedated MayChooseDeath : P -> Prop)
    -- refusal [legal premise] law n. 219/2017, art. 1, c. 5 (F0159): every person capable of acting may refuse or interrupt any treatment, also one needed to survive
    (refusal : forall p, CapableToAct p -> MayRefuse p)
    -- sedation [legal premise] law n. 219/2017, art. 2, c. 2 (F0159): in the presence of suffering refractory to treatment the physician may use deep continuous palliative sedation in association with pain therapy, with the patient's consent (MayBeSedated p: that sedation may be given to p)
    (sedation : forall p, Refractory p -> ConsentsSedation p -> MayBeSedated p)
    -- capacity [Court's premise] [interpretive premise] full capacity to decide freely counts as capacity to act under law n. 219/2017 (242/2019, par. 2.3, F0156)
    (capacity : forall p, Capable p -> CapableToAct p)
    -- refractory [Court's premise] [interpretive premise] the court reads art. 2, c. 2 as also covering the suffering caused by the patient's lawful refusal of life support; as formalized: for a person kept alive by it, who may refuse it and asks for its interruption, refractory suffering is taken to be present, and that the interruption causes it is assumed inside the premise: RECONSTRUCTED (242/2019, par. 2.3, quoting 207/2018, F0156)
    (refractory : forall p, Sustained p -> MayRefuse p -> RequestsWithdrawal p -> Refractory p)
    -- lawfulDeath [Court's premise] if a person kept alive by life support may refuse it, and the sedation may be given whenever the person asks for the interruption and consents to the sedation, then the law already allows the person to take the decision to accept death by that request, with binding effect on third parties (MayChooseDeath p) (242/2019, par. 2.3, F0156)
    (lawfulDeath : forall p, Sustained p -> MayRefuse p ->
      (RequestsWithdrawal p -> ConsentsSedation p -> MayBeSedated p) -> MayChooseDeath p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p := by
  intro p _ _ hs hc
  exact lawfulDeath p hs (refusal p (capacity p hc))
    (fun hw hcs => sedation p (refractory p hs (refusal p (capacity p hc)) hw) hcs)

-- CONTROL A0124.1 law219_step: "refractory" weakened to a premise that says nothing (True)
theorem law219_step_control {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (CapableToAct RequestsWithdrawal ConsentsSedation : P -> Prop)
    (MayRefuse Refractory MayBeSedated MayChooseDeath : P -> Prop)
    (refusal : forall p, CapableToAct p -> MayRefuse p)
    (sedation : forall p, Refractory p -> ConsentsSedation p -> MayBeSedated p)
    (capacity : forall p, Capable p -> CapableToAct p)
    (refractory : forall p, Sustained p -> MayRefuse p -> RequestsWithdrawal p -> True)
    (lawfulDeath : forall p, Sustained p -> MayRefuse p ->
      (RequestsWithdrawal p -> ConsentsSedation p -> MayBeSedated p) -> MayChooseDeath p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p := by
  intro p _ _ hs hc
  exact lawfulDeath p hs (refusal p (capacity p hc))
    (fun hw hcs => sedation p (refractory p hs (refusal p (capacity p hc)) hw) hcs)


end Rulings.Cappato
