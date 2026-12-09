/-
  NEGATIVE CONTROL for A0124 - the step from law n. 219/2017: a person kept alive by life support and capable of deciding may already take the decision to accept death

  Part 1 (before the first "-- CONTROL A0124.1 law219_step: "refractory" weakened to a premise that says nothing (True)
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
