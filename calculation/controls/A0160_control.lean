/-
  NEGATIVE CONTROL for A0160 - Mises: no private ownership, no market, no prices, no calculation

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

-- KC1_no_calculation (VALID). One line per hypothesis, what it means; "order" is any conceivable order of an economy, which gives the "can" of the text:
--   socialism [definition]: in a socialist order the means of production are not privately owned (Mises 1920, page 89, F0195: "Under socialism all the means of production are the property of the community")
--   ownership [Mises's premise]: production-goods can be exchanged only where the means of production are privately owned (page 112, F0195)
--   noMarket [Mises's premise]: "Where there is no free market, there is no pricing mechanism" (page 111, F0195); that this market is the exchange of production-goods of the premise before is RECONSTRUCTED
--   noPricing [Mises's premise]: "without a pricing mechanism, there is no economic calculation" (page 111, F0195)
--   noEconomy [Mises's premise]: "Without economic calculation there can be no economy" (page 105, F0195), here only for orders whose data change, since he exempts the static state (page 109)
/-- A0160 (VALID) Mises: in no socialist order can there be economic calculation, nor, where the data
    change, rational economy. -/
theorem KC1_no_calculation {Economy : Type}
    (Socialist Private Market Pricing Calculates Changing Rational : Economy -> Prop)
    (socialism : forall o, Socialist o -> Not (Private o))
    (ownership : forall o, Market o -> Private o)
    (noMarket : forall o, Not (Market o) -> Not (Pricing o))
    (noPricing : forall o, Not (Pricing o) -> Not (Calculates o))
    (noEconomy : forall o, Changing o -> Not (Calculates o) -> Not (Rational o)) :
    forall o, Socialist o -> Not (Calculates o) /\ (Changing o -> Not (Rational o)) := by
  have noPricing : forall o, Not (Pricing o) -> Not (Calculates o) := by assumption
  exact fun o s =>
    have none : Not (Calculates o) := noPricing o (noMarket o (fun m => socialism o s (ownership o m)))
    And.intro none (fun c => noEconomy o c none)

/-- A0160 (CONSISTENT) Witness: the five premises of KC1_no_calculation hold together, with an order of
    private ownership that calculates, a socialist one that does not, and a static socialist one that is
    rational without calculating. -/
theorem KC1_mises_model :
    exists (Socialist Private Market Pricing Calculates Changing Rational : Order -> Prop),
      (forall o, Socialist o -> Not (Private o)) /\
      (forall o, Market o -> Private o) /\
      (forall o, Not (Market o) -> Not (Pricing o)) /\
      (forall o, Not (Pricing o) -> Not (Calculates o)) /\
      (forall o, Changing o -> Not (Calculates o) -> Not (Rational o)) /\
      (Calculates Order.exchange /\ Rational Order.exchange) /\
      (Socialist Order.commonwealth /\ Changing Order.commonwealth) /\
      (Socialist Order.stationary /\ Rational Order.stationary) := by
  refine Exists.intro (fun o => Not (o = Order.exchange)) (Exists.intro (fun o => o = Order.exchange)
    (Exists.intro (fun o => o = Order.exchange) (Exists.intro (fun o => o = Order.exchange)
      (Exists.intro (fun o => o = Order.exchange) (Exists.intro (fun o => Not (o = Order.stationary))
        (Exists.intro (fun o => Not (o = Order.commonwealth)) ?_))))))
  refine And.intro (fun _ s => s) (And.intro (fun _ m => m) (And.intro (fun _ n => n)
    (And.intro (fun _ n => n) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
  . intro o changing none rational
    cases o with
    | exchange => exact none rfl
    | commonwealth => exact rational rfl
    | stationary => exact changing rfl
  . exact And.intro rfl (fun h => nomatch h)
  . exact And.intro (fun h => nomatch h) (fun h => nomatch h)
  . exact And.intro (fun h => nomatch h) (fun h => nomatch h)

/-- A0160 (INVALID) The same step without `noPricing`: the other four premises hold, the order is socialist,
    its data change, it has no market and no pricing mechanism, and it calculates. -/
theorem KC1_without_pricing_link_countermodel :
    exists (Socialist Private Market Pricing Calculates Changing Rational : Order -> Prop),
      (forall o, Socialist o -> Not (Private o)) /\
      (forall o, Market o -> Private o) /\
      (forall o, Not (Market o) -> Not (Pricing o)) /\
      (forall o, Changing o -> Not (Calculates o) -> Not (Rational o)) /\
      (Socialist Order.commonwealth /\ Changing Order.commonwealth /\ Not (Pricing Order.commonwealth) /\
        Calculates Order.commonwealth) :=
  Exists.intro (fun _ => True) (Exists.intro (fun _ => False) (Exists.intro (fun _ => False)
    (Exists.intro (fun _ => False) (Exists.intro (fun _ => True) (Exists.intro (fun _ => True)
      (Exists.intro (fun _ => True)
        (And.intro (fun _ _ h => h) (And.intro (fun _ h => h) (And.intro (fun _ h => h)
          (And.intro (fun _ _ none _ => none trivial)
            (And.intro trivial (And.intro trivial (And.intro (fun h => h) trivial)))))))))))))

-- KC1_static_state (INCONSISTENT). One line per hypothesis, what it means:
--   everyOrder [definition]: RECONSTRUCTED: "Without economic calculation there can be no economy" (Mises 1920, page 105, F0195) read of every conceivable order, the static one included; a reading Mises himself excludes ("in our sense of the term", "in general", page 105; the static state, page 109)
--   staticCase [Mises's premise]: a socialist order that does not calculate and is rationally controlled is conceivable: the static state, "if we assume that the first disposition of the static socialist economy follows on the basis of the final state of the competitive economy" (page 109, F0195); "only conceptually possible", and "a static state is impossible in real life" (same page)
/-- A0160 (INCONSISTENT) The sentence "Without economic calculation there can be no economy", read without any
    limit, a reading Mises himself excludes, and the static state that he allows as conceivable. -/
theorem KC1_static_state {Economy : Type} (Socialist Calculates Rational : Economy -> Prop)
    (everyOrder : forall o, Not (Calculates o) -> Not (Rational o))
    (staticCase : exists o, Socialist o /\ Not (Calculates o) /\ Rational o) :
    False := by
  have everyOrder : forall o, Not (Calculates o) -> Not (Rational o) := by assumption
  exact staticCase.elim (fun o h => everyOrder o h.2.1 h.2.2)

/-- A0160 (CONSISTENT) Each of the two premises of KC1_static_state holds in some model without the other. -/
theorem KC1_static_state_models :
    (exists Calculates Rational : Order -> Prop,
      forall o, Not (Calculates o) -> Not (Rational o)) /\
    (exists Socialist Calculates Rational : Order -> Prop,
      exists o, Socialist o /\ Not (Calculates o) /\ Rational o) :=
  And.intro (Exists.intro (fun _ => False) (Exists.intro (fun _ => False) (fun _ _ h => h)))
    (Exists.intro (fun _ => True) (Exists.intro (fun _ => False) (Exists.intro (fun _ => True)
      (Exists.intro Order.stationary (And.intro trivial (And.intro (fun h => h) trivial))))))

theorem KC1_no_calculation_twin {Economy : Type}
    (Socialist Private Market Pricing Calculates Changing Rational : Economy -> Prop)
    (socialism : forall o, Socialist o -> Not (Private o))
    (ownership : forall o, Market o -> Private o)
    (noMarket : forall o, Not (Market o) -> Not (Pricing o))
    (noPricing : forall o, Not (Pricing o) -> Not (Calculates o))
    (noEconomy : forall o, Changing o -> Not (Calculates o) -> Not (Rational o)) :
    forall o, Socialist o -> Not (Calculates o) /\ (Changing o -> Not (Rational o)) := by
  have noPricing : forall o, Not (Pricing o) -> Not (Calculates o) := by assumption
  exact fun o s =>
    have none : Not (Calculates o) := noPricing o (noMarket o (fun m => socialism o s (ownership o m)))
    And.intro none (fun c => noEconomy o c none)

theorem KC1_static_state_twin {Economy : Type} (Socialist Calculates Rational : Economy -> Prop)
    (everyOrder : forall o, Not (Calculates o) -> Not (Rational o))
    (staticCase : exists o, Socialist o /\ Not (Calculates o) /\ Rational o) :
    False := by
  have everyOrder : forall o, Not (Calculates o) -> Not (Rational o) := by assumption
  exact staticCase.elim (fun o h => everyOrder o h.2.1 h.2.2)

-- CONTROL A0160.1 KC1_no_calculation: the step from pricing to calculation removed; KC1_without_pricing_link_countermodel satisfies every other premise
theorem KC1_no_calculation_control {Economy : Type}
    (Socialist Private Market Pricing Calculates Changing Rational : Economy -> Prop)
    (socialism : forall o, Socialist o -> Not (Private o))
    (ownership : forall o, Market o -> Private o)
    (noMarket : forall o, Not (Market o) -> Not (Pricing o))
    (noEconomy : forall o, Changing o -> Not (Calculates o) -> Not (Rational o)) :
    forall o, Socialist o -> Not (Calculates o) /\ (Changing o -> Not (Rational o)) := by
  have noPricing : forall o, Not (Pricing o) -> Not (Calculates o) := by assumption
  exact fun o s =>
    have none : Not (Calculates o) := noPricing o (noMarket o (fun m => socialism o s (ownership o m)))
    And.intro none (fun c => noEconomy o c none)

-- CONTROL A0160.2 KC1_static_state: the unlimited reading of "no economy" removed; the second model of KC1_static_state_models satisfies the other premise
theorem KC1_static_state_control {Economy : Type} (Socialist Calculates Rational : Economy -> Prop)
    (staticCase : exists o, Socialist o /\ Not (Calculates o) /\ Rational o) :
    False := by
  have everyOrder : forall o, Not (Calculates o) -> Not (Rational o) := by assumption
  exact staticCase.elim (fun o h => everyOrder o h.2.1 h.2.2)

end Calculation.Debate
