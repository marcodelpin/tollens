/-
  NEGATIVE CONTROL for A0161 - Hayek: the relevant knowledge cannot be given to one mind

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with a premise removed or replaced.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Calculation.Debate

/-- Three conceivable orders of an economy: private ownership with changing data, common ownership with
    changing data, and common ownership in a static state. -/
inductive Order where
  | exchange
  | commonwealth
  | stationary

/-- Two people of one economy; the second also sits on a central board. -/
inductive Person where
  | shipper
  | planner

/-- Two circumstances that bear on the best use of resources. -/
inductive Circumstance where
  | emptyShip
  | idleMachine

-- KC2_no_single_mind (VALID). One line per hypothesis, what it means:
--   dispersed [Hayek's premise]: for every mind there is a relevant fact that cannot be given to it (Hayek 1945, section I, F0196: the data "are never for the whole society" given "to a single mind which could work out the implications and can never be so given")
--   onlyIfAll [Hayek's premise]: a mind can work the answer out from the facts only if all the relevant facts can be given to it (section VII, F0196: "Only to a mind to which all these facts were simultaneously known would the answer necessarily follow from the facts given to it")
/-- A0161 (VALID) Hayek: no single mind can work out the best use of resources from the facts. No premise
    speaks of ownership or of markets. -/
theorem KC2_no_single_mind {Mind Fact : Type} (Relevant : Fact -> Prop)
    (CanBeGiven : Mind -> Fact -> Prop) (CanWorkOut : Mind -> Prop)
    (dispersed : forall m, exists f, Relevant f /\ Not (CanBeGiven m f))
    (onlyIfAll : forall m, CanWorkOut m -> forall f, Relevant f -> CanBeGiven m f) :
    forall m, Not (CanWorkOut m) := by
  have dispersed : forall m, exists f, Relevant f /\ Not (CanBeGiven m f) := by assumption
  exact fun m w => (dispersed m).elim (fun f h => h.2 (onlyIfAll m w f h.1))

-- KC2_no_board_with_holding (VALID). One line per hypothesis, what it means:
--   dispersed [Hayek's premise]: as in KC2_no_single_mind (Hayek 1945, section I, F0196)
--   settingNeedsAll [definition]: RECONSTRUCTED: whoever can come to fix the prices that balance demand and supply can be given every relevant fact; Hayek 1945 (F0196) does not state it (the central board of his section V is given all the knowledge and issues orders, it does not set prices), and Lange (page 89, F0197) denies that knowledge of the demand and supply functions is needed
/-- A0161 (VALID) From one mind that calculates to a board that fixes prices: with the premise that whoever
    fixes the balancing prices must be able to hold every relevant fact, no board can. -/
theorem KC2_no_board_with_holding {Mind Fact : Type} (Relevant : Fact -> Prop)
    (CanBeGiven : Mind -> Fact -> Prop) (CanFixPrices : Mind -> Prop)
    (dispersed : forall m, exists f, Relevant f /\ Not (CanBeGiven m f))
    (settingNeedsAll : forall m, CanFixPrices m -> forall f, Relevant f -> CanBeGiven m f) :
    forall m, Not (CanFixPrices m) := by
  have settingNeedsAll : forall m, CanFixPrices m -> forall f, Relevant f -> CanBeGiven m f := by assumption
  exact fun m w => (dispersed m).elim (fun f h => h.2 (settingNeedsAll m w f h.1))

/-- A0161 (CONSISTENT) Witness: the premises of KC2_no_single_mind and KC2_no_board_with_holding hold together,
    each of two people knowing one circumstance and not the other. -/
theorem KC2_hayek_model :
    exists (Relevant : Circumstance -> Prop) (CanBeGiven : Person -> Circumstance -> Prop)
      (CanWorkOut CanFixPrices : Person -> Prop),
      (forall m, exists f, Relevant f /\ Not (CanBeGiven m f)) /\
      (forall m, CanWorkOut m -> forall f, Relevant f -> CanBeGiven m f) /\
      (forall m, CanFixPrices m -> forall f, Relevant f -> CanBeGiven m f) /\
      (CanBeGiven Person.shipper Circumstance.emptyShip /\
        CanBeGiven Person.planner Circumstance.idleMachine) := by
  refine Exists.intro (fun _ => True) (Exists.intro (fun m f => (m = Person.shipper /\ f = Circumstance.emptyShip) \/
      (m = Person.planner /\ f = Circumstance.idleMachine))
    (Exists.intro (fun _ => False) (Exists.intro (fun _ => False) ?_)))
  refine And.intro ?_ (And.intro (fun _ h => h.elim) (And.intro (fun _ h => h.elim)
    (And.intro (Or.inl (And.intro rfl rfl)) (Or.inr (And.intro rfl rfl)))))
  intro m
  cases m with
  | shipper => exact Exists.intro Circumstance.idleMachine (And.intro trivial
      (fun h => h.elim (fun a => nomatch a.2) (fun b => nomatch b.1)))
  | planner => exact Exists.intro Circumstance.emptyShip (And.intro trivial
      (fun h => h.elim (fun a => nomatch a.1) (fun b => nomatch b.2)))

/-- A0161 (INVALID) From Hayek's two premises to "no board can come to fix the prices that balance demand and
    supply": the premises hold and the planner can, without being able to hold every relevant fact. -/
theorem KC2_board_countermodel :
    exists (Relevant : Circumstance -> Prop) (CanBeGiven : Person -> Circumstance -> Prop)
      (CanWorkOut CanFixPrices : Person -> Prop),
      (forall m, exists f, Relevant f /\ Not (CanBeGiven m f)) /\
      (forall m, CanWorkOut m -> forall f, Relevant f -> CanBeGiven m f) /\
      CanFixPrices Person.planner :=
  Exists.intro (fun _ => True) (Exists.intro (fun _ _ => False) (Exists.intro (fun _ => False)
    (Exists.intro (fun m => m = Person.planner)
      (And.intro (fun _ => Exists.intro Circumstance.emptyShip (And.intro trivial (fun h => h)))
        (And.intro (fun _ h => h.elim) rfl)))))

/-- A0161 (CONSISTENT) The two arguments do not contain each other. First model: Hayek's premises hold, and a
    socialist order calculates with no pricing mechanism. Second model: the first four premises of
    KC1_no_calculation hold, and one mind can be given every relevant fact and work the answer out. -/
theorem KC2_apart_from_mises_models :
    (exists (Relevant : Circumstance -> Prop) (CanBeGiven : Person -> Circumstance -> Prop)
      (CanWorkOut : Person -> Prop) (Socialist Pricing Calculates : Order -> Prop),
      (forall m, exists f, Relevant f /\ Not (CanBeGiven m f)) /\
      (forall m, CanWorkOut m -> forall f, Relevant f -> CanBeGiven m f) /\
      (Socialist Order.commonwealth /\ Not (Pricing Order.commonwealth) /\ Calculates Order.commonwealth)) /\
    (exists (Relevant : Circumstance -> Prop) (CanBeGiven : Person -> Circumstance -> Prop)
      (CanWorkOut : Person -> Prop) (Socialist Private Market Pricing Calculates : Order -> Prop),
      (forall o, Socialist o -> Not (Private o)) /\
      (forall o, Market o -> Private o) /\
      (forall o, Not (Market o) -> Not (Pricing o)) /\
      (forall o, Not (Pricing o) -> Not (Calculates o)) /\
      (forall m, CanWorkOut m -> forall f, Relevant f -> CanBeGiven m f) /\
      Socialist Order.commonwealth /\
      ((forall f, Relevant f /\ CanBeGiven Person.planner f) /\ CanWorkOut Person.planner)) :=
  And.intro
    (Exists.intro (fun _ => True) (Exists.intro (fun _ _ => False) (Exists.intro (fun _ => False)
      (Exists.intro (fun _ => True) (Exists.intro (fun _ => False) (Exists.intro (fun _ => True)
        (And.intro (fun _ => Exists.intro Circumstance.emptyShip (And.intro trivial (fun h => h)))
          (And.intro (fun _ h => h.elim) (And.intro trivial (And.intro (fun h => h) trivial))))))))))
    (Exists.intro (fun _ => True) (Exists.intro (fun _ _ => True) (Exists.intro (fun _ => True)
      (Exists.intro (fun _ => True) (Exists.intro (fun _ => False) (Exists.intro (fun _ => False)
        (Exists.intro (fun _ => False) (Exists.intro (fun _ => False)
          (And.intro (fun _ _ h => h) (And.intro (fun _ h => h) (And.intro (fun _ h => h)
            (And.intro (fun _ h => h) (And.intro (fun _ _ _ _ => trivial) (And.intro trivial
              (And.intro (fun _ => And.intro trivial trivial) trivial)))))))))))))))

theorem KC2_no_single_mind_twin {Mind Fact : Type} (Relevant : Fact -> Prop)
    (CanBeGiven : Mind -> Fact -> Prop) (CanWorkOut : Mind -> Prop)
    (dispersed : forall m, exists f, Relevant f /\ Not (CanBeGiven m f))
    (onlyIfAll : forall m, CanWorkOut m -> forall f, Relevant f -> CanBeGiven m f) :
    forall m, Not (CanWorkOut m) := by
  have dispersed : forall m, exists f, Relevant f /\ Not (CanBeGiven m f) := by assumption
  exact fun m w => (dispersed m).elim (fun f h => h.2 (onlyIfAll m w f h.1))

theorem KC2_no_board_with_holding_twin {Mind Fact : Type} (Relevant : Fact -> Prop)
    (CanBeGiven : Mind -> Fact -> Prop) (CanFixPrices : Mind -> Prop)
    (dispersed : forall m, exists f, Relevant f /\ Not (CanBeGiven m f))
    (settingNeedsAll : forall m, CanFixPrices m -> forall f, Relevant f -> CanBeGiven m f) :
    forall m, Not (CanFixPrices m) := by
  have settingNeedsAll : forall m, CanFixPrices m -> forall f, Relevant f -> CanBeGiven m f := by assumption
  exact fun m w => (dispersed m).elim (fun f h => h.2 (settingNeedsAll m w f h.1))

-- CONTROL A0161.1 KC2_no_single_mind: the dispersal of knowledge removed; in the second model of KC2_apart_from_mises_models one mind has every relevant fact and works the answer out
theorem KC2_no_single_mind_control {Mind Fact : Type} (Relevant : Fact -> Prop)
    (CanBeGiven : Mind -> Fact -> Prop) (CanWorkOut : Mind -> Prop)
    (onlyIfAll : forall m, CanWorkOut m -> forall f, Relevant f -> CanBeGiven m f) :
    forall m, Not (CanWorkOut m) := by
  have dispersed : forall m, exists f, Relevant f /\ Not (CanBeGiven m f) := by assumption
  exact fun m w => (dispersed m).elim (fun f h => h.2 (onlyIfAll m w f h.1))

-- CONTROL A0161.2 KC2_no_board_with_holding: the premise on what fixing prices takes removed; KC2_board_countermodel satisfies the other premise
theorem KC2_no_board_with_holding_control {Mind Fact : Type} (Relevant : Fact -> Prop)
    (CanBeGiven : Mind -> Fact -> Prop) (CanFixPrices : Mind -> Prop)
    (dispersed : forall m, exists f, Relevant f /\ Not (CanBeGiven m f)) :
    forall m, Not (CanFixPrices m) := by
  have settingNeedsAll : forall m, CanFixPrices m -> forall f, Relevant f -> CanBeGiven m f := by assumption
  exact fun m w => (dispersed m).elim (fun f h => h.2 (settingNeedsAll m w f h.1))

end Calculation.Debate
