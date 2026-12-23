**English** | [Italiano](MAP.it.md)

# The map: The socialist calculation debate - Mises, Taylor, Lange, Hayek

This page is a view of what Lean checked for [this debate](README.md). It is not a verdict on the question: no side is
marked as right, and a colour never stands for a side. It is made by `tools/map.py` from the checked theorems and from
[`map.tsv`](map.tsv), where a person wrote the short sentences and said which premises count as one.

Setting a premise aside does not say it is false, and a conclusion left open is not refuted. Which premises are true
is not decided here.

## Where the sides part

```mermaid
flowchart LR
  subgraph point_1["Point 1 - Whether calculation needs market prices or an index of alternatives (A0162)"]
    direction LR
    noMarketPriceNoCalc["Mises 1920, STATED IN THE TEXT (F0195)<br/>Without market prices there is no calculation.<br/>(noPricing)"]:::disputed
    noMarketPrice["Lange 1938, Mises 1920, STATED IN THE TEXT (F0197, F0195)<br/>A socialist order has no market prices for capital goods.<br/>(noMarketPrice)"]:::plain
    indexGiven["Lange 1938, STATED IN THE TEXT (F0197)<br/>A socialist order has an index of alternatives.<br/>(indexGiven)"]:::disputed
    indexEnough["Lange 1938, RECONSTRUCTED (F0197)<br/>Where the index is given there is calculation, if preferences and resources are given too.<br/>(indexEnough)"]:::disputed
    orderSocialist["DEFINITION<br/>The order in question is socialist.<br/>(socialist)"]:::plain
    clashIndex{{"CANNOT ALL HOLD<br/>KC3_both_sides"}}:::clash
    noCalculationWide(["From the premises of Lange 1938, Mises 1920:<br/>Mises's conclusion, with price in the wide sense: no socialist order can calculate."]):::plain
    noMarketPriceNoCalc --- clashIndex
    noMarketPrice --- clashIndex
    indexGiven --- clashIndex
    indexEnough --- clashIndex
    orderSocialist --- clashIndex
    noMarketPrice -->|"A0162, 2 premises not drawn"| noCalculationWide
  end
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

- <a id="point-1"></a>**Point 1, Whether calculation needs market prices or an index of alternatives**: Lean proved, in `KC3_both_sides` (A0162), that the 5 statements joined to the six-sided box cannot all hold.

## Where no two sides part

Lean proved that the premises of each point below cannot all hold. Those that have a holder have the same one: the
others are nobody's, or a reading of ours. So the point is not a disagreement between two sides.

```mermaid
flowchart LR
  subgraph point_2["Point 2 - Mises's sentence on calculation, read without the limit he sets, and the static state (A0160)"]
    direction LR
    everyOrder["A READING OF OURS, RECONSTRUCTED (F0195)<br/>In every order, the static one included, no calculation means no economy. Mises excludes this reading.<br/>(everyOrder)"]:::plain
    staticCase["Mises 1920, STATED IN THE TEXT (F0195)<br/>A static socialist order, rational without calculating, is conceivable, though impossible in real life.<br/>(staticCase)"]:::plain
    clashStatic{{"CANNOT ALL HOLD<br/>KC1_static_state"}}:::clash
    everyOrder --- clashStatic
    staticCase --- clashStatic
  end
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

- <a id="point-2"></a>**Point 2, Mises's sentence on calculation, read without the limit he sets, and the static state**: Lean proved, in `KC1_static_state` (A0160), that the 2 statements joined to the six-sided box cannot all hold.

A theorem named in no point has only its card: no theorem here sets it against the others. That is a sign neither of
agreement nor of refutation.

How to read it:

- **Thick border**: a premise that one side holds and that belongs to a clash. **Dashed border**: a premise in none of
  the texts, ADDED BY US TO COMPARE them. **Six-sided box**: a clash, proved by Lean.
- **Rounded box**: a conclusion. An arrow says that it follows together with the other premises of that theorem. It does
  not say that the conclusion holds.
- **RECONSTRUCTED**: not written in the text, added by us to make the step explicit.
- A name that both sides use inside one theorem is read as one thing on both sides. That too is declared by us; this page
  does not list those names yet.
- **Thin border**: a premise that every side of the point holds, or that nobody is said to hold, or that stands only in
  points where no two sides part.
- **An id in brackets**, F and four digits: a text that the comment of the premise names. A comment can also name a text to
  say what is not in it.

The texts that the premises name: **F0195** Mises 1920, Economic Calculation in the Socialist Commonwealth (in Hayek, ed., Collectivist Economic Planning, 1935; archive.org); **F0196** Hayek 1945, The Use of Knowledge in Society, American Economic Review 35 (https://www.econlib.org/library/Essays/hykKnw.html); **F0197** Lange 1938, On the Economic Theory of Socialism (in Lippincott, ed.; archive.org); **F0198** Taylor 1929, The Guidance of Production in a Socialist State (in Lippincott, ed., 1938; archive.org).

## One premise set aside

Setting a premise aside does not say it is false, and a conclusion left open is not refuted. Which premises are true
is not decided here.

Each row sets one premise aside, in every theorem where it stands, and leaves the others assumed. LEFT OPEN means that, with what is still assumed, the conclusion can hold or fail.

| set aside | conclusions | clash | behind it |
|---|---|---|---|
| one at a time:<br/>In a socialist order the means of production are not privately owned. (`socialism`)<br/>Production-goods can be exchanged only where the means of production are privately owned. (`ownership`)<br/>Where there is no free market, for us that of production-goods, there is no pricing mechanism. (`noMarket`)<br/>Where the data change, without economic calculation there is no rational economy. (`noEconomy`) | No socialist order can calculate or, where the data change, have a rational economy. **LEFT OPEN** | none | `KC1_no_calculation`: NEEDED: model found by the search |
| Without a pricing mechanism there is no economic calculation. (`noPricing`) | No socialist order can calculate or, where the data change, have a rational economy. **LEFT OPEN** | none | `KC1_no_calculation`: NEEDED: model found by the search; model written by hand: `KC1_without_pricing_link_countermodel` |
| Calculation needs an index of the terms on which alternatives are offered. (`needsIndex`) | Mises's conclusion, with price in the wide sense: no socialist order can calculate. **LEFT OPEN** | none | `KC3_only_market_index`: NEEDED: model found by the search |
| An index of the alternatives exists only where there are market prices. Lange rejects this. (`onlyMarket`) | Mises's conclusion, with price in the wide sense: no socialist order can calculate. **LEFT OPEN** | none | `KC3_only_market_index`: NEEDED: model found by the search; model written by hand: `KC3_wide_price_countermodel` |
| A socialist order has no market prices for capital goods. (`noMarketPrice`) | Mises's conclusion, with price in the wide sense: no socialist order can calculate. **LEFT OPEN** | [point 1](#point-1): the others CAN HOLD TOGETHER | `KC3_only_market_index`: NEEDED: model found by the search<br/>`KC3_both_sides`: NEEDED: model found by the search |
| one at a time:<br/>Given preferences, the terms of the alternatives and resources, the problem of choice is soluble. (`threeData`)<br/>Given preferences, resources and production functions, the terms of the alternatives are given: in part ours. (`termsFromRest`)<br/>Preferences and resources are given in a socialist economy at least as much as in a capitalist one. (`sameData`)<br/>In a capitalist economy preferences, resources and production functions are given. Lange does not state this. (`capitalistCase`) | In a socialist economy the problem of choice is soluble, if the data are given in a capitalist one. **LEFT OPEN** | none | `KC3_soluble_as_in_capitalism`: NEEDED: model found by the search |
| Socialist administrators know the production functions as much, or as little, as capitalist entrepreneurs. (`sameTechnique`) | In a socialist economy the problem of choice is soluble, if the data are given in a capitalist one. **LEFT OPEN** | none | `KC3_soluble_as_in_capitalism`: NEEDED: model found by the search; model written by hand: `KC3_without_technique_countermodel` |
| one at a time:<br/>Without market prices there is no calculation. (`noPricing`)<br/>A socialist order has an index of alternatives. (`indexGiven`)<br/>The order in question is socialist. (`socialist`) | no conclusion uses it: each still **FOLLOWS** from its own premises | [point 1](#point-1): the others CAN HOLD TOGETHER | `KC3_both_sides`: NEEDED: model found by the search |
| Where the index is given there is calculation, if preferences and resources are given too. (`indexEnough`) | no conclusion uses it: each still **FOLLOWS** from its own premises | [point 1](#point-1): the others CAN HOLD TOGETHER | `KC3_both_sides`: NEEDED: model found by the search; model written by hand: `KC3_one_left_out_models` |
| In every order, the static one included, no calculation means no economy. Mises excludes this reading. (`everyOrder`) | no conclusion uses it: each still **FOLLOWS** from its own premises | [point 2](#point-2): the others CAN HOLD TOGETHER | `KC1_static_state`: NEEDED: model found by the search; model written by hand: `KC1_static_state_models` |
| A static socialist order, rational without calculating, is conceivable, though impossible in real life. (`staticCase`) | no conclusion uses it: each still **FOLLOWS** from its own premises | [point 2](#point-2): the others CAN HOLD TOGETHER | `KC1_static_state`: NEEDED: model found by the search |
| For every mind there is a relevant fact that cannot be given to it. (`dispersed`) | No single mind can work out the best use of resources from the facts. **LEFT OPEN** If fixing balancing prices needs every relevant fact, no board can come to fix them. **LEFT OPEN** | none | `KC2_no_single_mind`: NEEDED: model found by the search; model written by hand: `KC2_apart_from_mises_models`<br/>`KC2_no_board_with_holding`: NEEDED: model found by the search |
| A mind can work out the answer from the facts only if all the relevant facts can be given to it. (`onlyIfAll`) | No single mind can work out the best use of resources from the facts. **LEFT OPEN** | none | `KC2_no_single_mind`: NEEDED: model found by the search |
| Whoever can come to fix the balancing prices can be given every relevant fact. Hayek does not state this. (`settingNeedsAll`) | If fixing balancing prices needs every relevant fact, no board can come to fix them. **LEFT OPEN** | none | `KC2_no_board_with_holding`: NEEDED: model found by the search; model written by hand: `KC2_board_countermodel` |
| one at a time:<br/>A valuation above the right one leaves a surplus of the factor. (`tooHigh`)<br/>The case considered: at the end of the period there is neither a surplus nor a deficit. (`neither`) | When neither a surplus nor a deficit appears, the valuation is the right one. **LEFT OPEN** | none | `KC4_stop_at_the_right_value`: NEEDED: model found by the search |
| A valuation below the right one leaves a deficit of the factor. (`tooLow`) | When neither a surplus nor a deficit appears, the valuation is the right one. **LEFT OPEN** | none | `KC4_stop_at_the_right_value`: NEEDED: model found by the search; model written by hand: `KC4_no_sign_countermodel` |
| one at a time:<br/>At every trial, a valuation above the right one leaves a surplus. (`tooHigh`)<br/>At every trial, a valuation below the right one leaves a deficit. (`tooLow`)<br/>After a surplus the valuation is lowered, and that the step is one unit is ours. (`lower`)<br/>After a deficit the valuation is raised, and that the step is one unit is ours. (`raise`) | If the right valuation stays where it is, some trial reaches it. **NOT STUDIED** | none | `KC4_trials_arrive`: the search gave no answer (OUT OF REACH) |
| The right valuation stays the same during the trials. Neither Taylor nor Lange states this. (`still`) | If the right valuation stays where it is, some trial reaches it. **LEFT OPEN** | none | `KC4_trials_arrive`: model written by hand: `KC4_moving_target_countermodel` |

## Counted as one premise (declared by us)

A box that stands in more than one theorem is there because we declared that the premise is the same. For each pair Lean
checked the form alone: one statement becomes the other when its variables are renamed one to one, and the table gives the
renaming. That the two mean the same is declared by us, and Lean did not check it. A premise that is a bare name has the
form of any other bare name, so there the check says nothing. The comments of the two Lean files stand side by side, so
that a reader can judge.

| premise | in one theorem | in another | form, checked by Lean |
|---|---|---|---|
| A socialist order has no market prices for capital goods. | `KC3_only_market_index`, `noMarketPrice`: a socialist order has no prices of capital goods "in the sense of exchange ratios on a market" (page 61, F0197); Mises holds it too (page 112, F0195) | `KC3_both_sides`, `noMarketPrice`: as in KC3_only_market_index (Lange 1938, page 61, F0197); Mises holds it too (page 112, F0195) | SAME FORM, with the same names |
| For every mind there is a relevant fact that cannot be given to it. | `KC2_no_single_mind`, `dispersed`: for every mind there is a relevant fact that cannot be given to it (Hayek 1945, section I, F0196: the data "are never for the whole society" given "to a single mind which could work out the implications and can never be so given") | `KC2_no_board_with_holding`, `dispersed`: as in KC2_no_single_mind (Hayek 1945, section I, F0196) | SAME FORM, with the same names |

## The theorems, one by one

Each card gives the premises of one theorem and what happens when one of them is set aside. NEEDED: Lean checked a model
where the other premises hold and the conclusion does not. IDLE: Lean checked a proof without it. NOT STUDIED: the
search gave no answer, which says nothing about the premise. A model written by hand is a theorem that Lean checked;
that it speaks of this premise is read from the negative control that names it, and Lean did not check that.

The browser editor runs the current stable Lean, not always the version of this repository. The reference check is
`verify.sh`.

### A0160 `KC1_no_calculation`

Conclusion: No socialist order can calculate or, where the data change, have a rational economy. Lean's word for the step is VALID: it follows from the premises of the card. That does not say that it holds.

<details><summary>show the card</summary>

```mermaid
flowchart LR
  commonOwnership["Mises 1920, DEFINITION (F0195)<br/>In a socialist order the means of production are not privately owned.<br/>(socialism)"]:::plain
  exchangeNeedsOwners["Mises 1920, STATED IN THE TEXT (F0195)<br/>Production-goods can be exchanged only where the means of production are privately owned.<br/>(ownership)"]:::plain
  noMarketNoPricing["Mises 1920, STATED IN THE TEXT, in part RECONSTRUCTED (F0195)<br/>Where there is no free market, for us that of production-goods, there is no pricing mechanism.<br/>(noMarket)"]:::plain
  noPricingNoCalc["Mises 1920, STATED IN THE TEXT (F0195)<br/>Without a pricing mechanism there is no economic calculation.<br/>(noPricing)"]:::plain
  noCalcNoEconomy["Mises 1920, STATED IN THE TEXT (F0195)<br/>Where the data change, without economic calculation there is no rational economy.<br/>(noEconomy)"]:::plain
  noCalculation(["From the premises of Mises 1920:<br/>No socialist order can calculate or, where the data change, have a rational economy."]):::plain
  commonOwnership -->|"NEEDED"| noCalculation
  exchangeNeedsOwners -->|"NEEDED"| noCalculation
  noMarketNoPricing -->|"NEEDED"| noCalculation
  noPricingNoCalc -->|"NEEDED"| noCalculation
  noCalcNoEconomy -->|"NEEDED"| noCalculation
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Setting a premise aside does not say it is false, and a conclusion left open is not refuted. Which premises are true
is not decided here.

| set aside | result | behind it | also in |
|---|---|---|---|
| In a socialist order the means of production are not privately owned. (`socialism`) | LEFT OPEN | NEEDED: model found by the search | - |
| Production-goods can be exchanged only where the means of production are privately owned. (`ownership`) | LEFT OPEN | NEEDED: model found by the search | - |
| Where there is no free market, for us that of production-goods, there is no pricing mechanism. (`noMarket`) | LEFT OPEN | NEEDED: model found by the search | - |
| Without a pricing mechanism there is no economic calculation. (`noPricing`) | LEFT OPEN | NEEDED: model found by the search; model written by hand: `KC1_without_pricing_link_countermodel` | - |
| Where the data change, without economic calculation there is no rational economy. (`noEconomy`) | LEFT OPEN | NEEDED: model found by the search | - |

Set aside together with any others, a premise answered LEFT OPEN gives LEFT OPEN again: fewer premises never give more.
Of the 32 ways to assume or set aside these premises, 32 are answered and 0 are NOT STUDIED.
1 condition(s) stand inside the conclusion, without a name: part of what it says, so not a switch.

[Open the proof in the browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0160.lean) - [open its negative control](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0160_control.lean): the same statement with a premise removed or weakened, which must fail.

</details>

### A0162 `KC3_only_market_index`

Conclusion: Mises's conclusion, with price in the wide sense: no socialist order can calculate. Lean's word for the step is VALID: it follows from the premises of the card. That does not say that it holds.

<details><summary>show the card</summary>

```mermaid
flowchart LR
  calcNeedsIndex["Lange 1938, STATED IN THE TEXT (F0197)<br/>Calculation needs an index of the terms on which alternatives are offered.<br/>(needsIndex)"]:::plain
  onlyMarketIndex["Mises 1920, as reported in Lange 1938 (F0197, F0195)<br/>An index of the alternatives exists only where there are market prices. Lange rejects this.<br/>(onlyMarket)"]:::plain
  noMarketPrice["Lange 1938, Mises 1920, STATED IN THE TEXT (F0197, F0195)<br/>A socialist order has no market prices for capital goods.<br/>(noMarketPrice)"]:::plain
  noCalculationWide(["From the premises of Lange 1938, Mises 1920:<br/>Mises's conclusion, with price in the wide sense: no socialist order can calculate."]):::plain
  calcNeedsIndex -->|"NEEDED"| noCalculationWide
  onlyMarketIndex -->|"NEEDED"| noCalculationWide
  noMarketPrice -->|"NEEDED"| noCalculationWide
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Setting a premise aside does not say it is false, and a conclusion left open is not refuted. Which premises are true
is not decided here.

| set aside | result | behind it | also in |
|---|---|---|---|
| Calculation needs an index of the terms on which alternatives are offered. (`needsIndex`) | LEFT OPEN | NEEDED: model found by the search | - |
| An index of the alternatives exists only where there are market prices. Lange rejects this. (`onlyMarket`) | LEFT OPEN | NEEDED: model found by the search; model written by hand: `KC3_wide_price_countermodel` | - |
| A socialist order has no market prices for capital goods. (`noMarketPrice`) | LEFT OPEN | NEEDED: model found by the search | [point 1](#point-1) |

Set aside together with any others, a premise answered LEFT OPEN gives LEFT OPEN again: fewer premises never give more.
Of the 8 ways to assume or set aside these premises, 8 are answered and 0 are NOT STUDIED.
1 condition(s) stand inside the conclusion, without a name: part of what it says, so not a switch.

[Open the proof in the browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0162.lean) - [open its negative control](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0162_control.lean): the same statement with a premise removed or weakened, which must fail.

</details>

### A0162 `KC3_soluble_as_in_capitalism`

Conclusion: In a socialist economy the problem of choice is soluble, if the data are given in a capitalist one. Lean's word for the step is VALID: it follows from the premises of the card. That does not say that it holds.

<details><summary>show the card</summary>

```mermaid
flowchart LR
  threeData["Lange 1938, STATED IN THE TEXT (F0197)<br/>Given preferences, the terms of the alternatives and resources, the problem of choice is soluble.<br/>(threeData)"]:::plain
  termsFromRest["Lange 1938, STATED IN THE TEXT, in part RECONSTRUCTED (F0197)<br/>Given preferences, resources and production functions, the terms of the alternatives are given: in part ours.<br/>(termsFromRest)"]:::plain
  sameData["Lange 1938, STATED IN THE TEXT (F0197)<br/>Preferences and resources are given in a socialist economy at least as much as in a capitalist one.<br/>(sameData)"]:::plain
  sameTechnique["Lange 1938, STATED IN THE TEXT (F0197)<br/>Socialist administrators know the production functions as much, or as little, as capitalist entrepreneurs.<br/>(sameTechnique)"]:::plain
  capitalistCase["Lange 1938, RECONSTRUCTED (F0197)<br/>In a capitalist economy preferences, resources and production functions are given. Lange does not state this.<br/>(capitalistCase)"]:::plain
  solubleSocialist(["From the premises of Lange 1938:<br/>In a socialist economy the problem of choice is soluble, if the data are given in a capitalist one."]):::plain
  threeData -->|"NEEDED"| solubleSocialist
  termsFromRest -->|"NEEDED"| solubleSocialist
  sameData -->|"NEEDED"| solubleSocialist
  sameTechnique -->|"NEEDED"| solubleSocialist
  capitalistCase -->|"NEEDED"| solubleSocialist
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Setting a premise aside does not say it is false, and a conclusion left open is not refuted. Which premises are true
is not decided here.

| set aside | result | behind it | also in |
|---|---|---|---|
| Given preferences, the terms of the alternatives and resources, the problem of choice is soluble. (`threeData`) | LEFT OPEN | NEEDED: model found by the search | - |
| Given preferences, resources and production functions, the terms of the alternatives are given: in part ours. (`termsFromRest`) | LEFT OPEN | NEEDED: model found by the search | - |
| Preferences and resources are given in a socialist economy at least as much as in a capitalist one. (`sameData`) | LEFT OPEN | NEEDED: model found by the search | - |
| Socialist administrators know the production functions as much, or as little, as capitalist entrepreneurs. (`sameTechnique`) | LEFT OPEN | NEEDED: model found by the search; model written by hand: `KC3_without_technique_countermodel` | - |
| In a capitalist economy preferences, resources and production functions are given. Lange does not state this. (`capitalistCase`) | LEFT OPEN | NEEDED: model found by the search | - |

Set aside together with any others, a premise answered LEFT OPEN gives LEFT OPEN again: fewer premises never give more.
Of the 32 ways to assume or set aside these premises, 32 are answered and 0 are NOT STUDIED.

[Open the proof in the browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0162.lean) - [open its negative control](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0162_control.lean): the same statement with a premise removed or weakened, which must fail.

</details>

### A0162 `KC3_both_sides`

[point 1](#point-1): Whether calculation needs market prices or an index of alternatives. Lean's word is INCONSISTENT: the 5 premises of the card CANNOT ALL HOLD.

<details><summary>show the card</summary>

```mermaid
flowchart LR
  noMarketPriceNoCalc["Mises 1920, STATED IN THE TEXT (F0195)<br/>Without market prices there is no calculation.<br/>(noPricing)"]:::disputed
  noMarketPrice["Lange 1938, Mises 1920, STATED IN THE TEXT (F0197, F0195)<br/>A socialist order has no market prices for capital goods.<br/>(noMarketPrice)"]:::plain
  indexGiven["Lange 1938, STATED IN THE TEXT (F0197)<br/>A socialist order has an index of alternatives.<br/>(indexGiven)"]:::disputed
  indexEnough["Lange 1938, RECONSTRUCTED (F0197)<br/>Where the index is given there is calculation, if preferences and resources are given too.<br/>(indexEnough)"]:::disputed
  orderSocialist["DEFINITION<br/>The order in question is socialist.<br/>(socialist)"]:::plain
  clashIndex{{"CANNOT ALL HOLD<br/>KC3_both_sides"}}:::clash
  noMarketPriceNoCalc ---|"NEEDED"| clashIndex
  noMarketPrice ---|"NEEDED"| clashIndex
  indexGiven ---|"NEEDED"| clashIndex
  indexEnough ---|"NEEDED"| clashIndex
  orderSocialist ---|"NEEDED"| clashIndex
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Setting a premise aside does not say it is false, and a conclusion left open is not refuted. Which premises are true
is not decided here.

| set aside | result | behind it | also in |
|---|---|---|---|
| Without market prices there is no calculation. (`noPricing`) | CAN HOLD TOGETHER | NEEDED: model found by the search | - |
| A socialist order has no market prices for capital goods. (`noMarketPrice`) | CAN HOLD TOGETHER | NEEDED: model found by the search | - |
| A socialist order has an index of alternatives. (`indexGiven`) | CAN HOLD TOGETHER | NEEDED: model found by the search | - |
| Where the index is given there is calculation, if preferences and resources are given too. (`indexEnough`) | CAN HOLD TOGETHER | NEEDED: model found by the search; model written by hand: `KC3_one_left_out_models` | - |
| The order in question is socialist. (`socialist`) | CAN HOLD TOGETHER | NEEDED: model found by the search | - |

Set aside together with any others, a premise answered CAN HOLD TOGETHER gives CAN HOLD TOGETHER again: fewer premises never give more.
Of the 32 ways to assume or set aside these premises, 32 are answered and 0 are NOT STUDIED.

[Open the proof in the browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0162.lean) - [open its negative control](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0162_control.lean): the same statement with a premise removed or weakened, which must fail.

</details>

### A0160 `KC1_static_state`

[point 2](#point-2): Mises's sentence on calculation, read without the limit he sets, and the static state. Lean's word is INCONSISTENT: the 2 premises of the card CANNOT ALL HOLD.

<details><summary>show the card</summary>

```mermaid
flowchart LR
  everyOrder["A READING OF OURS, RECONSTRUCTED (F0195)<br/>In every order, the static one included, no calculation means no economy. Mises excludes this reading.<br/>(everyOrder)"]:::plain
  staticCase["Mises 1920, STATED IN THE TEXT (F0195)<br/>A static socialist order, rational without calculating, is conceivable, though impossible in real life.<br/>(staticCase)"]:::plain
  clashStatic{{"CANNOT ALL HOLD<br/>KC1_static_state"}}:::clash
  everyOrder ---|"NEEDED"| clashStatic
  staticCase ---|"NEEDED"| clashStatic
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Setting a premise aside does not say it is false, and a conclusion left open is not refuted. Which premises are true
is not decided here.

| set aside | result | behind it | also in |
|---|---|---|---|
| In every order, the static one included, no calculation means no economy. Mises excludes this reading. (`everyOrder`) | CAN HOLD TOGETHER | NEEDED: model found by the search; model written by hand: `KC1_static_state_models` | - |
| A static socialist order, rational without calculating, is conceivable, though impossible in real life. (`staticCase`) | CAN HOLD TOGETHER | NEEDED: model found by the search | - |

Set aside together with any others, a premise answered CAN HOLD TOGETHER gives CAN HOLD TOGETHER again: fewer premises never give more.
Of the 4 ways to assume or set aside these premises, 4 are answered and 0 are NOT STUDIED.

[Open the proof in the browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0160.lean) - [open its negative control](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0160_control.lean): the same statement with a premise removed or weakened, which must fail.

</details>

### A0161 `KC2_no_single_mind`

Conclusion: No single mind can work out the best use of resources from the facts. Lean's word for the step is VALID: it follows from the premises of the card. That does not say that it holds.

<details><summary>show the card</summary>

```mermaid
flowchart LR
  dispersed["Hayek 1945, STATED IN THE TEXT (F0196)<br/>For every mind there is a relevant fact that cannot be given to it.<br/>(dispersed)"]:::plain
  onlyIfAll["Hayek 1945, STATED IN THE TEXT (F0196)<br/>A mind can work out the answer from the facts only if all the relevant facts can be given to it.<br/>(onlyIfAll)"]:::plain
  noSingleMind(["From premises held by: Hayek 1945.<br/>No single mind can work out the best use of resources from the facts."]):::plain
  dispersed -->|"NEEDED"| noSingleMind
  onlyIfAll -->|"NEEDED"| noSingleMind
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Setting a premise aside does not say it is false, and a conclusion left open is not refuted. Which premises are true
is not decided here.

| set aside | result | behind it | also in |
|---|---|---|---|
| For every mind there is a relevant fact that cannot be given to it. (`dispersed`) | LEFT OPEN | NEEDED: model found by the search; model written by hand: `KC2_apart_from_mises_models` | - |
| A mind can work out the answer from the facts only if all the relevant facts can be given to it. (`onlyIfAll`) | LEFT OPEN | NEEDED: model found by the search | - |

Set aside together with any others, a premise answered LEFT OPEN gives LEFT OPEN again: fewer premises never give more.
Of the 4 ways to assume or set aside these premises, 4 are answered and 0 are NOT STUDIED.

[Open the proof in the browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0161.lean) - [open its negative control](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0161_control.lean): the same statement with a premise removed or weakened, which must fail.

</details>

### A0161 `KC2_no_board_with_holding`

Conclusion: If fixing balancing prices needs every relevant fact, no board can come to fix them. Lean's word for the step is VALID: it follows from the premises of the card. That does not say that it holds.

<details><summary>show the card</summary>

```mermaid
flowchart LR
  dispersed["Hayek 1945, STATED IN THE TEXT (F0196)<br/>For every mind there is a relevant fact that cannot be given to it.<br/>(dispersed)"]:::plain
  settingNeedsAll["A READING OF OURS, RECONSTRUCTED (F0196, F0197)<br/>Whoever can come to fix the balancing prices can be given every relevant fact. Hayek does not state this.<br/>(settingNeedsAll)"]:::plain
  noBoard(["From premises held by: Hayek 1945. With: a premise of ours.<br/>If fixing balancing prices needs every relevant fact, no board can come to fix them."]):::plain
  dispersed -->|"NEEDED"| noBoard
  settingNeedsAll -->|"NEEDED"| noBoard
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Setting a premise aside does not say it is false, and a conclusion left open is not refuted. Which premises are true
is not decided here.

| set aside | result | behind it | also in |
|---|---|---|---|
| For every mind there is a relevant fact that cannot be given to it. (`dispersed`) | LEFT OPEN | NEEDED: model found by the search | - |
| Whoever can come to fix the balancing prices can be given every relevant fact. Hayek does not state this. (`settingNeedsAll`) | LEFT OPEN | NEEDED: model found by the search; model written by hand: `KC2_board_countermodel` | - |

Set aside together with any others, a premise answered LEFT OPEN gives LEFT OPEN again: fewer premises never give more.
Of the 4 ways to assume or set aside these premises, 4 are answered and 0 are NOT STUDIED.

[Open the proof in the browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0161.lean) - [open its negative control](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0161_control.lean): the same statement with a premise removed or weakened, which must fail.

</details>

### A0163 `KC4_stop_at_the_right_value`

Conclusion: When neither a surplus nor a deficit appears, the valuation is the right one. Lean's word for the step is VALID: it follows from the premises of the card. That does not say that it holds.

<details><summary>show the card</summary>

```mermaid
flowchart LR
  highSurplus["Taylor 1929, STATED IN THE TEXT (F0198)<br/>A valuation above the right one leaves a surplus of the factor.<br/>(tooHigh)"]:::plain
  lowDeficit["Taylor 1929, STATED IN THE TEXT (F0198)<br/>A valuation below the right one leaves a deficit of the factor.<br/>(tooLow)"]:::plain
  noSign["Taylor 1929, STATED AS A FACT, not checked (F0198)<br/>The case considered: at the end of the period there is neither a surplus nor a deficit.<br/>(neither)"]:::plain
  rightValue(["From the premises of Taylor 1929:<br/>When neither a surplus nor a deficit appears, the valuation is the right one."]):::plain
  highSurplus -->|"NEEDED"| rightValue
  lowDeficit -->|"NEEDED"| rightValue
  noSign -->|"NEEDED"| rightValue
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Setting a premise aside does not say it is false, and a conclusion left open is not refuted. Which premises are true
is not decided here.

| set aside | result | behind it | also in |
|---|---|---|---|
| A valuation above the right one leaves a surplus of the factor. (`tooHigh`) | LEFT OPEN | NEEDED: model found by the search | - |
| A valuation below the right one leaves a deficit of the factor. (`tooLow`) | LEFT OPEN | NEEDED: model found by the search; model written by hand: `KC4_no_sign_countermodel` | - |
| The case considered: at the end of the period there is neither a surplus nor a deficit. (`neither`) | LEFT OPEN | NEEDED: model found by the search | - |

Set aside together with any others, a premise answered LEFT OPEN gives LEFT OPEN again: fewer premises never give more.
Of the 8 ways to assume or set aside these premises, 8 are answered and 0 are NOT STUDIED.

[Open the proof in the browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0163.lean) - [open its negative control](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0163_control.lean): the same statement with a premise removed or weakened, which must fail.

</details>

### A0163 `KC4_trials_arrive`

Conclusion: If the right valuation stays where it is, some trial reaches it. Lean's word for the step is VALID: it follows from the premises of the card. That does not say that it holds.

<details><summary>show the card</summary>

```mermaid
flowchart LR
  highSurplusEach["Taylor 1929, STATED IN THE TEXT (F0198)<br/>At every trial, a valuation above the right one leaves a surplus.<br/>(tooHigh)"]:::plain
  lowDeficitEach["Taylor 1929, STATED IN THE TEXT (F0198)<br/>At every trial, a valuation below the right one leaves a deficit.<br/>(tooLow)"]:::plain
  lowerAfter["Taylor 1929, STATED IN THE TEXT, in part RECONSTRUCTED (F0198, F0197)<br/>After a surplus the valuation is lowered, and that the step is one unit is ours.<br/>(lower)"]:::plain
  raiseAfter["Taylor 1929, STATED IN THE TEXT, in part RECONSTRUCTED (F0198, F0197)<br/>After a deficit the valuation is raised, and that the step is one unit is ours.<br/>(raise)"]:::plain
  still["A READING OF OURS, RECONSTRUCTED (F0198, F0197)<br/>The right valuation stays the same during the trials. Neither Taylor nor Lange states this.<br/>(still)"]:::plain
  someTrial(["From premises held by: Taylor 1929. With: a premise of ours.<br/>If the right valuation stays where it is, some trial reaches it."]):::plain
  highSurplusEach -->|"NOT STUDIED"| someTrial
  lowDeficitEach -->|"NOT STUDIED"| someTrial
  lowerAfter -->|"NOT STUDIED"| someTrial
  raiseAfter -->|"NOT STUDIED"| someTrial
  still -->|"model written by hand: KC4_moving_target_countermodel"| someTrial
  classDef plain fill:#ffffff,stroke:#222222,color:#111111
  classDef disputed fill:#ffffff,stroke:#222222,stroke-width:3px,color:#111111
  classDef added fill:#ececea,stroke:#4a4a4a,stroke-dasharray: 5 5,color:#4a4a4a
  classDef clash fill:#f6e2e2,stroke:#8a1c1c,stroke-width:2px,color:#8a1c1c
```

Setting a premise aside does not say it is false, and a conclusion left open is not refuted. Which premises are true
is not decided here.

| set aside | result | behind it | also in |
|---|---|---|---|
| At every trial, a valuation above the right one leaves a surplus. (`tooHigh`) | NOT STUDIED | the search gave no answer (OUT OF REACH) | - |
| At every trial, a valuation below the right one leaves a deficit. (`tooLow`) | NOT STUDIED | the search gave no answer (OUT OF REACH) | - |
| After a surplus the valuation is lowered, and that the step is one unit is ours. (`lower`) | NOT STUDIED | the search gave no answer (OUT OF REACH) | - |
| After a deficit the valuation is raised, and that the step is one unit is ours. (`raise`) | NOT STUDIED | the search gave no answer (OUT OF REACH) | - |
| The right valuation stays the same during the trials. Neither Taylor nor Lange states this. (`still`) | LEFT OPEN | model written by hand: `KC4_moving_target_countermodel` | - |
| two or more among `tooHigh`, `tooLow`, `lower`, `raise` | NOT STUDIED | nobody asked about them together | - |

Set aside together with any others, a premise answered LEFT OPEN gives LEFT OPEN again: fewer premises never give more.
Of the 32 ways to assume or set aside these premises, 17 are answered and 15 are NOT STUDIED.

[Open the proof in the browser](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/snippets/A0163.lean) - [open its negative control](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/marcodelpin/tollens/main/calculation/controls/A0163_control.lean): the same statement with a premise removed or weakened, which must fail.

</details>

## What this map does not say

- Which premises to accept, and which side is right.
- That a premise set aside is denied. Its opposite is another premise, with its own theorem.
- Whether another reconstruction of the texts would place the disagreement elsewhere.
- Anything about a state marked NOT STUDIED.
- Any link between two theorems beyond the boxes declared as one.

In all: 9 theorems, 156 switch states, 141 answered, 15 NOT STUDIED.
