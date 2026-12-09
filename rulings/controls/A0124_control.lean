/-
  NEGATIVE CONTROL for A0124 - the step from law n. 219/2017: in the four conditions the law already allows the decision to accept death

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise weakened, or a
  claim that a model declared above refutes. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Rulings.Cappato

/-- A0124 (VALID) The step from law n. 219/2017 that the court takes in 242/2019, par. 2.3: a
    person in the conditions of the ruling may already, under the law in force, take the decision
    to accept death, by refusing life-sustaining treatment together with deep continuous
    sedation. Irreversibility of the pathology is not used by this step. -/
theorem law219_step {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (CapableToAct MayRefuse Refractory MayBeSedated MayChooseDeath : P -> Prop)
    -- refusal [legal premise] law n. 219/2017, art. 1, c. 5 (F0159): every person capable of acting may refuse or interrupt any treatment, also one needed to survive
    (refusal : forall p, CapableToAct p -> MayRefuse p)
    -- sedation [legal premise] law n. 219/2017, art. 2, c. 2 (F0159): with suffering refractory to treatment, and the patient's consent, deep continuous palliative sedation
    (sedation : forall p, Refractory p -> MayBeSedated p)
    -- capacity [Court's premise] [interpretive premise] full capacity to decide freely counts as capacity to act under law n. 219/2017 (242/2019, par. 2.3, F0156)
    (capacity : forall p, Capable p -> CapableToAct p)
    -- refractory [Court's premise] [interpretive premise] art. 2, c. 2 also covers the suffering caused by a lawful refusal of life support (242/2019, par. 2.3, quoting 207/2018, F0156)
    (refractory : forall p, Sustained p -> Intolerable p -> Refractory p)
    -- lawfulDeath [Court's premise] refusing life support with sedation is a decision to accept death that the law already allows (242/2019, par. 2.3, F0156)
    (lawfulDeath : forall p, Sustained p -> MayRefuse p -> MayBeSedated p -> MayChooseDeath p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p := by
  intro p _ hi hs hc
  exact lawfulDeath p hs (refusal p (capacity p hc)) (sedation p (refractory p hs hi))

theorem law219_step_twin {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (CapableToAct MayRefuse Refractory MayBeSedated MayChooseDeath : P -> Prop)
    -- refusal [legal premise] law n. 219/2017, art. 1, c. 5 (F0159): every person capable of acting may refuse or interrupt any treatment, also one needed to survive
    (refusal : forall p, CapableToAct p -> MayRefuse p)
    -- sedation [legal premise] law n. 219/2017, art. 2, c. 2 (F0159): with suffering refractory to treatment, and the patient's consent, deep continuous palliative sedation
    (sedation : forall p, Refractory p -> MayBeSedated p)
    -- capacity [Court's premise] [interpretive premise] full capacity to decide freely counts as capacity to act under law n. 219/2017 (242/2019, par. 2.3, F0156)
    (capacity : forall p, Capable p -> CapableToAct p)
    -- refractory [Court's premise] [interpretive premise] art. 2, c. 2 also covers the suffering caused by a lawful refusal of life support (242/2019, par. 2.3, quoting 207/2018, F0156)
    (refractory : forall p, Sustained p -> Intolerable p -> Refractory p)
    -- lawfulDeath [Court's premise] refusing life support with sedation is a decision to accept death that the law already allows (242/2019, par. 2.3, F0156)
    (lawfulDeath : forall p, Sustained p -> MayRefuse p -> MayBeSedated p -> MayChooseDeath p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p := by
  intro p _ hi hs hc
  exact lawfulDeath p hs (refusal p (capacity p hc)) (sedation p (refractory p hs hi))

-- CONTROL A0124.1 law219_step: "refractory" weakened to a premise that says nothing (True)
theorem law219_step_control {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (CapableToAct MayRefuse Refractory MayBeSedated MayChooseDeath : P -> Prop)
    (refusal : forall p, CapableToAct p -> MayRefuse p)
    (sedation : forall p, Refractory p -> MayBeSedated p)
    (capacity : forall p, Capable p -> CapableToAct p)
    (refractory : forall p, Sustained p -> Intolerable p -> True)
    (lawfulDeath : forall p, Sustained p -> MayRefuse p -> MayBeSedated p -> MayChooseDeath p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p := by
  intro p _ hi hs hc
  exact lawfulDeath p hs (refusal p (capacity p hc)) (sedation p (refractory p hs hi))

end Rulings.Cappato
