/-
  A0124 - the step from law n. 219/2017: a person kept alive by life support and capable of deciding may already take the decision to accept death
  Verdict: VALID

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Rulings/Cappato.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE, nor that it is a faithful reading of the ruling: every premise is
  declared, its comment says what it means and where it is taken from (F0156 sentenza
  n. 242/2019, F0157 ordinanza n. 207/2018, F0158 art. 580 c.p., F0159 law n. 219/2017).
  Check: `lean rulings/snippets/A0124.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Rulings.Cappato

/-- A0124 (VALID) The step from law n. 219/2017 that the court takes in 242/2019, par. 2.3: a
    person kept alive by life-sustaining treatment and capable of deciding may already, under the
    law in force, take the decision to accept death, by asking for the interruption of that
    treatment together with deep continuous palliative sedation, to which the person consents.
    The request and the consent are conditions inside that permission (`lawfulDeath`). The
    sedation provision is used with its own condition, the patient's consent; the court's
    reading extends it to the suffering caused by the lawful refusal of life support; as
    formalized (`refractory`), the request for the interruption brings refractory suffering
    (reconstruction). Irreversibility of the pathology and the intolerable suffering are not used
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
    -- refractory [Court's premise] [interpretive premise] the court reads art. 2, c. 2 as also covering the suffering caused by the patient's lawful refusal of life support; as formalized: for a person kept alive by it, who may refuse it and asks for its interruption, refractory suffering is taken to be present, and that the interruption causes it is assumed inside the premise (reconstruction) (242/2019, par. 2.3, quoting 207/2018, F0156)
    (refractory : forall p, Sustained p -> MayRefuse p -> RequestsWithdrawal p -> Refractory p)
    -- lawfulDeath [Court's premise] if a person kept alive by life support may refuse it, and the sedation may be given whenever the person asks for the interruption and consents to the sedation, then the law already allows the person to take the decision to accept death by that request, with binding effect on third parties (MayChooseDeath p) (242/2019, par. 2.3, F0156)
    (lawfulDeath : forall p, Sustained p -> MayRefuse p ->
      (RequestsWithdrawal p -> ConsentsSedation p -> MayBeSedated p) -> MayChooseDeath p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p := by
  intro p _ _ hs hc
  exact lawfulDeath p hs (refusal p (capacity p hc))
    (fun hw hcs => sedation p (refractory p hs (refusal p (capacity p hc)) hw) hcs)

end Rulings.Cappato

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Rulings.Cappato.law219_step
