/-
  NEGATIVE CONTROL for A0162 - Lange's reply to Mises: two senses of "price"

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

theorem KC3_only_market_index_twin {Economy : Type} (Socialist MarketPrice Index Calculates : Economy -> Prop)
    (needsIndex : forall o, Calculates o -> Index o)
    (onlyMarket : forall o, Index o -> MarketPrice o)
    (noMarketPrice : forall o, Socialist o -> Not (MarketPrice o)) :
    forall o, Socialist o -> Not (Calculates o) := by
  have onlyMarket : forall o, Index o -> MarketPrice o := by assumption
  exact fun o s c => noMarketPrice o s (onlyMarket o (needsIndex o c))

theorem KC3_soluble_as_in_capitalism_twin {Economy : Type}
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

theorem KC3_both_sides_twin {Economy : Type} (Socialist MarketPrice Index Calculates : Economy -> Prop) (o : Economy)
    (noPricing : forall e, Not (MarketPrice e) -> Not (Calculates e))
    (noMarketPrice : forall e, Socialist e -> Not (MarketPrice e))
    (indexGiven : forall e, Socialist e -> Index e)
    (indexEnough : forall e, Index e -> Calculates e)
    (socialist : Socialist o) :
    False := by
  have indexEnough : forall e, Index e -> Calculates e := by assumption
  exact noPricing o (noMarketPrice o socialist) (indexEnough o (indexGiven o socialist))

-- CONTROL A0162.1 KC3_only_market_index: the premise that only a market gives an index removed; KC3_wide_price_countermodel satisfies the others
theorem KC3_only_market_index_control {Economy : Type} (Socialist MarketPrice Index Calculates : Economy -> Prop)
    (needsIndex : forall o, Calculates o -> Index o)
    (noMarketPrice : forall o, Socialist o -> Not (MarketPrice o)) :
    forall o, Socialist o -> Not (Calculates o) := by
  have onlyMarket : forall o, Index o -> MarketPrice o := by assumption
  exact fun o s c => noMarketPrice o s (onlyMarket o (needsIndex o c))

-- CONTROL A0162.2 KC3_soluble_as_in_capitalism: equal knowledge of the production functions removed; KC3_without_technique_countermodel satisfies the others
theorem KC3_soluble_as_in_capitalism_control {Economy : Type}
    (Preferences Resources Technique Terms Soluble : Economy -> Prop) (capitalist socialist : Economy)
    (threeData : forall e, Preferences e -> Terms e -> Resources e -> Soluble e)
    (termsFromRest : forall e, Preferences e -> Resources e -> Technique e -> Terms e)
    (sameData : (Preferences capitalist -> Preferences socialist) /\ (Resources capitalist -> Resources socialist))
    (capitalistCase : Preferences capitalist /\ Resources capitalist /\ Technique capitalist) :
    Soluble socialist := by
  have sameTechnique : Technique capitalist -> Technique socialist := by assumption
  exact
    have p : Preferences socialist := sameData.1 capitalistCase.1
    have r : Resources socialist := sameData.2 capitalistCase.2.1
    threeData socialist p (termsFromRest socialist p r (sameTechnique capitalistCase.2.2)) r

-- CONTROL A0162.3 KC3_both_sides: the premise that the index is enough removed; the fourth model of KC3_one_left_out_models satisfies the others
theorem KC3_both_sides_control {Economy : Type} (Socialist MarketPrice Index Calculates : Economy -> Prop) (o : Economy)
    (noPricing : forall e, Not (MarketPrice e) -> Not (Calculates e))
    (noMarketPrice : forall e, Socialist e -> Not (MarketPrice e))
    (indexGiven : forall e, Socialist e -> Index e)
    (socialist : Socialist o) :
    False := by
  have indexEnough : forall e, Index e -> Calculates e := by assumption
  exact noPricing o (noMarketPrice o socialist) (indexEnough o (indexGiven o socialist))

end Calculation.Debate
