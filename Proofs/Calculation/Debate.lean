/-
  The socialist calculation debate. Mises 1920 (F0195) on calculation without private ownership of the
  means of production; Taylor 1929 (F0198) on valuations found by trial and error; Lange 1938 (F0197) in
  reply to Mises; Hayek 1945 (F0196), later than the others, on dispersed knowledge. One block per row
  (A0160-A0163) of calculation/README.md.

  Lean checks what follows from which premises; it does not say which premises are true.
-/

namespace Calculation.Debate

/-! ## A0160 - Mises: no private ownership, no market, no prices, no calculation -/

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

/-! ## A0161 - Hayek: the relevant knowledge cannot be given to one mind -/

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

/-! ## A0162 - Lange's reply to Mises: two senses of "price" -/

-- KC3_only_market_index (VALID). One line per hypothesis, what it means:
--   needsIndex [Lange's premise]: calculation needs an index of the terms on which alternatives are offered (Lange 1938, pages 60-61, F0197: "It is only in the latter sense that" prices "are indispensable for the allocation of resources")
--   onlyMarket [Mises's premise, as Lange reports it]: such an index exists only where there are market prices (Lange 1938, pages 61-62, F0197); Lange rejects it. Mises's own words: "as soon as one gives up the conception of a freely established monetary price for goods of a higher order, rational production becomes completely impossible" (Mises 1920, page 104, F0195); he grants a valuation without a market, but in no common unit (pages 107-108)
--   noMarketPrice [Lange's premise] [Mises's premise]: a socialist order has no prices of capital goods "in the sense of exchange ratios on a market" (page 61, F0197); Mises holds it too (page 112, F0195)
/-- A0162 (VALID) Mises's conclusion with price in the wide sense: it needs the premise that only a market
    gives an index of alternatives. -/
theorem KC3_only_market_index {Economy : Type} (Socialist MarketPrice Index Calculates : Economy -> Prop)
    (needsIndex : forall o, Calculates o -> Index o)
    (onlyMarket : forall o, Index o -> MarketPrice o)
    (noMarketPrice : forall o, Socialist o -> Not (MarketPrice o)) :
    forall o, Socialist o -> Not (Calculates o) := by
  have onlyMarket : forall o, Index o -> MarketPrice o := by assumption
  exact fun o s c => noMarketPrice o s (onlyMarket o (needsIndex o c))

/-- A0162 (INVALID) The same without `onlyMarket`: calculation needs an index, every market price is one, the
    socialist order has no market price; it has an index of another kind and calculates. -/
theorem KC3_wide_price_countermodel :
    exists (Socialist MarketPrice Index Calculates : Order -> Prop),
      (forall o, Calculates o -> Index o) /\
      (forall o, MarketPrice o -> Index o) /\
      (forall o, Socialist o -> Not (MarketPrice o)) /\
      (Socialist Order.commonwealth /\ Calculates Order.commonwealth) /\
      MarketPrice Order.exchange :=
  Exists.intro (fun o => Not (o = Order.exchange)) (Exists.intro (fun o => o = Order.exchange)
    (Exists.intro (fun _ => True) (Exists.intro (fun _ => True)
      (And.intro (fun _ _ => trivial) (And.intro (fun _ _ => trivial) (And.intro (fun _ s => s)
        (And.intro (And.intro (fun h => nomatch h) trivial) rfl)))))))

-- KC3_soluble_as_in_capitalism (VALID). One line per hypothesis, what it means; "given" is said of those who decide in that economy:
--   threeData [Lange's premise]: preferences, knowledge of the terms on which alternatives are offered, and knowledge of the amount of resources "being given, the problem of choice is soluble" (Lange 1938, page 60, F0197)
--   termsFromRest [Lange's premise]: preferences and resources being given, the terms are determined by the production functions (pages 60-61, F0197), his answer to the question "whether the data under 2", the knowledge of the terms, "are accessible to the administrators" (page 60); that whoever is given all of these is given the terms is RECONSTRUCTED
--   sameData [Lange's premise]: a socialist economy may regard preferences and resources as given "at least in as great a degree as they are given in a capitalist economy" (page 60, F0197)
--   sameTechnique [Lange's premise]: the administrators have "exactly the same knowledge, or lack of knowledge, of the production functions as the capitalist entrepreneurs have" (page 61, F0197)
--   capitalistCase [Lange's premise]: RECONSTRUCTED: in a capitalist economy preferences, resources and production functions are given; Lange 1938 (F0197) compares with that economy and does not state this
/-- A0162 (VALID) Lange's reply to Mises: if the data are given in a capitalist economy, the problem of choice
    is soluble in a socialist one. -/
theorem KC3_soluble_as_in_capitalism {Economy : Type}
    (Preferences Resources Technique Terms Soluble : Economy -> Prop) (capitalist socialist : Economy)
    (threeData : forall e, Preferences e -> Terms e -> Resources e -> Soluble e)
    (termsFromRest : forall e, Preferences e -> Resources e -> Technique e -> Terms e)
    (sameData : (Preferences capitalist -> Preferences socialist) /\ (Resources capitalist -> Resources socialist))
    (sameTechnique : Technique capitalist -> Technique socialist)
    (capitalistCase : Preferences capitalist /\ Resources capitalist /\ Technique capitalist) :
    Soluble socialist := by
  have sameTechnique : Technique capitalist -> Technique socialist := by assumption
  exact
    have p : Preferences socialist := sameData.1 capitalistCase.1
    have r : Resources socialist := sameData.2 capitalistCase.2.1
    threeData socialist p (termsFromRest socialist p r (sameTechnique capitalistCase.2.2)) r

/-- A0162 (INVALID) The same without `sameTechnique`: the other premises hold, and the problem is soluble in the
    capitalist economy and not in the socialist one. -/
theorem KC3_without_technique_countermodel :
    exists (Preferences Resources Technique Terms Soluble : Order -> Prop),
      (forall e, Preferences e -> Terms e -> Resources e -> Soluble e) /\
      (forall e, Preferences e -> Resources e -> Technique e -> Terms e) /\
      ((Preferences Order.exchange -> Preferences Order.commonwealth) /\
        (Resources Order.exchange -> Resources Order.commonwealth)) /\
      (Preferences Order.exchange /\ Resources Order.exchange /\ Technique Order.exchange) /\
      Soluble Order.exchange /\ Not (Soluble Order.commonwealth) :=
  Exists.intro (fun _ => True) (Exists.intro (fun _ => True) (Exists.intro (fun e => e = Order.exchange)
    (Exists.intro (fun e => e = Order.exchange) (Exists.intro (fun e => e = Order.exchange)
      (And.intro (fun _ _ t _ => t) (And.intro (fun _ _ _ t => t)
        (And.intro (And.intro (fun h => h) (fun h => h))
          (And.intro (And.intro trivial (And.intro trivial rfl))
            (And.intro rfl (fun h => nomatch h))))))))))

/-- A0162 (CONSISTENT) Witness for KC3_soluble_as_in_capitalism: its five premises hold together. -/
theorem KC3_lange_model :
    exists (Preferences Resources Technique Terms Soluble : Order -> Prop),
      (forall e, Preferences e -> Terms e -> Resources e -> Soluble e) /\
      (forall e, Preferences e -> Resources e -> Technique e -> Terms e) /\
      ((Preferences Order.exchange -> Preferences Order.commonwealth) /\
        (Resources Order.exchange -> Resources Order.commonwealth)) /\
      (Technique Order.exchange -> Technique Order.commonwealth) /\
      (Preferences Order.exchange /\ Resources Order.exchange /\ Technique Order.exchange) :=
  Exists.intro (fun _ => True) (Exists.intro (fun _ => True) (Exists.intro (fun _ => True)
    (Exists.intro (fun _ => True) (Exists.intro (fun _ => True)
      (And.intro (fun _ _ _ _ => trivial) (And.intro (fun _ _ _ _ => trivial)
        (And.intro (And.intro (fun h => h) (fun h => h)) (And.intro (fun h => h)
          (And.intro trivial (And.intro trivial trivial))))))))))

/-- A0162 (CONSISTENT) Witness for KC3_only_market_index: its three premises hold together, with an order that
    calculates by market prices and a socialist one. -/
theorem KC3_only_market_index_model :
    exists (Socialist MarketPrice Index Calculates : Order -> Prop),
      (forall o, Calculates o -> Index o) /\
      (forall o, Index o -> MarketPrice o) /\
      (forall o, Socialist o -> Not (MarketPrice o)) /\
      (Calculates Order.exchange /\ Socialist Order.commonwealth) :=
  Exists.intro (fun o => Not (o = Order.exchange)) (Exists.intro (fun o => o = Order.exchange)
    (Exists.intro (fun o => o = Order.exchange) (Exists.intro (fun o => o = Order.exchange)
      (And.intro (fun _ h => h) (And.intro (fun _ h => h) (And.intro (fun _ s => s)
        (And.intro rfl (fun h => nomatch h))))))))

-- KC3_both_sides (INCONSISTENT). One line per hypothesis, what it means:
--   noPricing [Mises's premise]: without market prices there is no calculation (Mises 1920, page 111, F0195)
--   noMarketPrice [Lange's premise] [Mises's premise]: as in KC3_only_market_index (Lange 1938, page 61, F0197); Mises holds it too (page 112, F0195)
--   indexGiven [Lange's premise]: a socialist order has an index of alternatives (page 61, F0197: "they are also given in a socialist economy")
--   indexEnough [Lange's premise]: where the index is given there is calculation; RECONSTRUCTED from "Those three data being given, the problem of choice is soluble" (page 60, F0197), the other two data taken as given
--   socialist [definition]: the order in question is socialist
/-- A0162 (INCONSISTENT) What Mises says of calculation without market prices and what Lange says of the index,
    taken together of one socialist order. -/
theorem KC3_both_sides {Economy : Type} (Socialist MarketPrice Index Calculates : Economy -> Prop) (o : Economy)
    (noPricing : forall e, Not (MarketPrice e) -> Not (Calculates e))
    (noMarketPrice : forall e, Socialist e -> Not (MarketPrice e))
    (indexGiven : forall e, Socialist e -> Index e)
    (indexEnough : forall e, Index e -> Calculates e)
    (socialist : Socialist o) :
    False := by
  have indexEnough : forall e, Index e -> Calculates e := by assumption
  exact noPricing o (noMarketPrice o socialist) (indexEnough o (indexGiven o socialist))

/-- A0162 (CONSISTENT) Every set got by leaving out one of the five premises of KC3_both_sides has a model, in the
    order of the premises. -/
theorem KC3_one_left_out_models :
    (exists S M I C : Order -> Prop, (forall e, S e -> Not (M e)) /\ (forall e, S e -> I e) /\
      (forall e, I e -> C e) /\ S Order.commonwealth) /\
    (exists S M I C : Order -> Prop, (forall e, Not (M e) -> Not (C e)) /\ (forall e, S e -> I e) /\
      (forall e, I e -> C e) /\ S Order.commonwealth) /\
    (exists S M I C : Order -> Prop, (forall e, Not (M e) -> Not (C e)) /\ (forall e, S e -> Not (M e)) /\
      (forall e, I e -> C e) /\ S Order.commonwealth) /\
    (exists S M I C : Order -> Prop, (forall e, Not (M e) -> Not (C e)) /\ (forall e, S e -> Not (M e)) /\
      (forall e, S e -> I e) /\ S Order.commonwealth) /\
    (exists S M I C : Order -> Prop, (forall e, Not (M e) -> Not (C e)) /\ (forall e, S e -> Not (M e)) /\
      (forall e, S e -> I e) /\ (forall e, I e -> C e)) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . exact Exists.intro (fun _ => True) (Exists.intro (fun _ => False) (Exists.intro (fun _ => True)
      (Exists.intro (fun _ => True) (And.intro (fun _ _ h => h) (And.intro (fun _ h => h)
        (And.intro (fun _ h => h) trivial))))))
  . exact Exists.intro (fun _ => True) (Exists.intro (fun _ => True) (Exists.intro (fun _ => True)
      (Exists.intro (fun _ => True) (And.intro (fun _ h => h) (And.intro (fun _ h => h)
        (And.intro (fun _ h => h) trivial))))))
  . exact Exists.intro (fun _ => True) (Exists.intro (fun _ => False) (Exists.intro (fun _ => False)
      (Exists.intro (fun _ => False) (And.intro (fun _ h => h) (And.intro (fun _ _ h => h)
        (And.intro (fun _ h => h) trivial))))))
  . exact Exists.intro (fun _ => True) (Exists.intro (fun _ => False) (Exists.intro (fun _ => True)
      (Exists.intro (fun _ => False) (And.intro (fun _ h => h) (And.intro (fun _ _ h => h)
        (And.intro (fun _ h => h) trivial))))))
  . exact Exists.intro (fun _ => False) (Exists.intro (fun _ => False) (Exists.intro (fun _ => False)
      (Exists.intro (fun _ => False) (And.intro (fun _ h => h) (And.intro (fun _ h _ => h)
        (And.intro (fun _ h => h) (fun _ h => h)))))))

/-! ## A0163 - Taylor and Lange: finding the right valuation by trial and error -/

-- KC4_stop_at_the_right_value (VALID). One line per hypothesis, what it means; valuations are whole numbers of a small unit:
--   tooHigh [Taylor's premise]: a valuation above the right one leaves a surplus of the factor (Taylor 1929, page 53 of the reprint, F0198)
--   tooLow [Taylor's premise]: a valuation below the right one leaves a deficit (page 53, F0198)
--   neither [fact, stipulated]: at the end of the period there is neither a surplus nor a deficit (Taylor 1929, page 54, F0198: "until neither a surplus nor a deficit appeared")
/-- A0163 (VALID) Taylor: when neither a surplus nor a deficit appears, the valuation is the right one. -/
theorem KC4_stop_at_the_right_value (value right : Int) (Surplus Deficit : Prop)
    (tooHigh : right < value -> Surplus)
    (tooLow : value < right -> Deficit)
    (neither : Not Surplus /\ Not Deficit) :
    value = right := by
  have tooLow : value < right -> Deficit := by assumption
  exact Int.le_antisymm (Int.not_lt.mp (fun h => neither.1 (tooHigh h)))
    (Int.not_lt.mp (fun h => neither.2 (tooLow h)))

/-- A0163 (INVALID) The same without `tooLow`: a valuation too low, and no sign of it. -/
theorem KC4_no_sign_countermodel :
    exists (value right : Int) (Surplus Deficit : Prop),
      (right < value -> Surplus) /\ (Not Surplus /\ Not Deficit) /\ Not (value = right) :=
  Exists.intro 0 (Exists.intro 1 (Exists.intro False (Exists.intro False
    (And.intro (fun h => absurd h (by decide)) (And.intro (And.intro (fun h => h) (fun h => h)) (by decide))))))

-- KC4_trials_arrive (VALID). One line per hypothesis, what it means; n counts the trials:
--   tooHigh [Taylor's premise]: at every trial a valuation above the right one leaves a surplus (Taylor 1929, page 53, F0198)
--   tooLow [Taylor's premise]: at every trial a valuation below the right one leaves a deficit (page 53, F0198)
--   lower [Taylor's premise]: after a surplus the valuation is lowered (page 54, F0198; Lange 1938, page 86, F0197); by one unit: RECONSTRUCTED
--   raise [Taylor's premise]: after a deficit the valuation is raised (page 54, F0198; Lange 1938, page 86, F0197); by one unit: RECONSTRUCTED
--   still [definition]: RECONSTRUCTED: the right valuation stays the same from one trial to the next (neither Taylor 1929, F0198, nor Lange 1938, F0197, states it)
/-- A0163 (VALID) Taylor and Lange: if the right valuation stays where it is, some trial reaches it. The theorem
    does not say who makes the corrections, a board or buyers and sellers. -/
theorem KC4_trials_arrive (value right : Nat -> Int) (Surplus Deficit : Nat -> Prop)
    (tooHigh : forall n, right n < value n -> Surplus n)
    (tooLow : forall n, value n < right n -> Deficit n)
    (lower : forall n, Surplus n -> value (n + 1) = value n - 1)
    (raise : forall n, Deficit n -> value (n + 1) = value n + 1)
    (still : forall n, right (n + 1) = right n) :
    exists n, value n = right n := by
  have still : forall n, right (n + 1) = right n := by assumption
  have reach : forall (k n : Nat), (value n - right n).natAbs = k -> exists m, value m = right m := by
    intro k
    induction k with
    | zero => intro n h; exact Exists.intro n (by omega)
    | succ k ih =>
      intro n h
      have s := still n
      cases Int.lt_or_le (right n) (value n) with
      | inl high =>
        have c := lower n (tooHigh n high)
        exact ih (n + 1) (by omega)
      | inr low =>
        have c := raise n (tooLow n (by omega))
        exact ih (n + 1) (by omega)
  exact reach _ 0 rfl

/-- A0163 (CONSISTENT) Witness: the premises of KC4_trials_arrive hold together, the first valuation being one
    unit too low; at the second trial there is neither surplus nor deficit, so that those of
    KC4_stop_at_the_right_value hold there too. -/
theorem KC4_trials_model :
    exists (value right : Nat -> Int) (Surplus Deficit : Nat -> Prop),
      (forall n, right n < value n -> Surplus n) /\ (forall n, value n < right n -> Deficit n) /\
      (forall n, Surplus n -> value (n + 1) = value n - 1) /\
      (forall n, Deficit n -> value (n + 1) = value n + 1) /\
      (forall n, right (n + 1) = right n) /\
      value 0 < right 0 /\ (Not (Surplus 1) /\ Not (Deficit 1)) := by
  refine Exists.intro (fun n => if n = 0 then 0 else 1) (Exists.intro (fun _ => 1)
    (Exists.intro (fun _ => False) (Exists.intro (fun n => n = 0) ?_)))
  refine And.intro ?_ (And.intro ?_ (And.intro (fun _ h => h.elim) (And.intro ?_
    (And.intro (fun _ => rfl) (And.intro (by decide) (And.intro (fun h => h) (by decide)))))))
  . intro n h; dsimp only at h; split at h <;> omega
  . intro n h; dsimp only at h; split at h <;> omega
  . intro n h; subst h; rfl

/-- A0163 (INVALID) The same without `still`: the right valuation rises by one unit at each trial. Every
    deficit shows, every correction is made, and no trial reaches the right valuation; the valuation is
    always one unit below it. -/
theorem KC4_moving_target_countermodel :
    exists (value right : Nat -> Int) (Surplus Deficit : Nat -> Prop),
      (forall n, right n < value n -> Surplus n) /\ (forall n, value n < right n -> Deficit n) /\
      (forall n, Surplus n -> value (n + 1) = value n - 1) /\
      (forall n, Deficit n -> value (n + 1) = value n + 1) /\
      (forall n, right n = value n + 1) /\ Not (exists n, value n = right n) := by
  refine Exists.intro (fun n => Int.ofNat n) (Exists.intro (fun n => Int.ofNat n + 1)
    (Exists.intro (fun _ => False) (Exists.intro (fun _ => True) ?_)))
  refine And.intro ?_ (And.intro (fun _ _ => trivial) (And.intro (fun _ h => h.elim)
    (And.intro (fun _ _ => rfl) (And.intro (fun _ => rfl) ?_))))
  . intro n h; dsimp only at h; omega
  . intro h; exact h.elim (fun n e => by dsimp only at e; omega)

end Calculation.Debate
