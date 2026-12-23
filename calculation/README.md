**English** | [Italiano](README.it.md)

# The socialist calculation debate - Mises, Taylor, Lange, Hayek

Status of the analysis: depth 3: 3 rows, 2: 1 (criteria met on their own, of 4 rows: every premise sourced 4, objections and replies 3, calibrated against a published result 0); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root. Lean: `Proofs/Calculation/Debate.lean`, one block per row
(A0160-A0163); each row has a standalone snippet `calculation/snippets/<id>.lean` and a negative
control `calculation/controls/<id>_control.lean`.

Core Lean 4 only (version pinned in `lean-toolchain`). Method guide v8. Search level: 1 (each source
below was opened). Passages analysed: Mises 1920, the Introduction, sections 1 and 2, the opening of section 3 (to page 115) and
the Conclusion; Hayek 1945, whole; Lange, pages 59-90 of the 1938 reprint; Taylor, pages 48-54 of the same volume. Barone (pages 287-289) and
Hayek 1935 (pages 207-209) were read only for the pages named.

Can an economy whose means of production are common property calculate, that is, compare the ways of using its resources? Mises
said in 1920 that it cannot, since it has no market prices for them. Taylor described in 1929 how the authorities of a socialist state
can find the right valuations by trial and error. Lange answered Mises in 1936-37 that the prices calculation needs are not only
market prices, and took up Taylor's method. Hayek wrote in 1945 that the knowledge involved cannot be given to any single mind. His article (A0161) is
later than the texts that A0162 and A0163 report, so neither Taylor nor Lange replies to it. This page sets out what each argument assumes
and where they part. A verdict says what follows from which premises; it never says which side is right, and
nothing here is a judgement on socialism or on markets. Mises writes of his own result that it "cannot, of course, be used as an argument either for or
against socialism" (page 130). What happened after the debate is not used as an argument.

## The map

[MAP.md](MAP.md) draws the premises and conclusions below: where the texts part, one card per theorem, and what
happens to each conclusion when one premise is set aside. A premise set aside is not assumed; it is not said to be
false. The map gives no verdict on socialism, on markets or on the four authors. Its short labels, and the choice to
count a premise that occurs in two theorems as one, are ours and are written in `map.tsv`: Lean has not checked them.

Four things to know when reading it.

- Point 1 is the disagreement between Mises and Lange. That a socialist order has no market prices for capital goods is not
  disputed between them: the box names both and has a thin border.
- Point 2 is not a disagreement between two authors, so it stands under a heading of its own. It sets a reading of ours, which Mises excludes, beside the static
  state he allows, and shows why the limit he puts to his sentence matters.
- The main argument of Mises (`KC1_no_calculation`) is in no point. Its premise speaks of a pricing mechanism, the one of
  point 1 of market prices. Since the sense of the word price is what Lange disputes, we did not count the two as one.
- Hayek's article (A0161) and the trials of Taylor and Lange (A0163) have cards and no point: no theorem here sets their
  premises against those of another text. Lange wrote before that article and does not reply to it. That whoever fixes prices must be
  able to have every relevant fact is a premise of ours, not of Hayek.

## How to read this page

- `KC1` to `KC4`: the theorems of A0160, A0161, A0162 and A0163, in page order. F-numbers are sources. M, L and T with a number are pages of
  Mises 1920, Lange 1938 and Taylor 1929 in the volumes named under "Sources"; H with a roman number is a section of Hayek 1945.
- VALID means "follows from the premises", not "true". INVALID means that a countermodel makes the premises true and the
  conclusion false. INCONSISTENT means that the premises together imply False; it does not say which one
  has to go. CONSISTENT means that a model makes them all true together; it does not say that they are true.
- `[Mises's premise]`, `[Hayek's premise]`, `[Lange's premise]`, `[Taylor's premise]`, `[definition]`: the holder or
  the kind of a premise, in the comments of the snippets. `[fact, stipulated]`: a fact the case assumes, not
  asserted by this page.
- RECONSTRUCTED: added by this page so that the argument follows, or a clause added to an author's premise; no source
  states it in those words. A verdict that rests on such a premise carries the mark `+`.
- A witness is a model in which all the premises of a VALID theorem hold together, so that the verdict
  does not rest on premises that contradict each other.
- "Order": any conceivable order of an economy. The premises of A0160 speak of all of them, which gives the "can" and "impossible" of the text.
- "Socialist", as in the authors: the means of production are common property. "Market price": the exchange ratio of two goods on
  a market. "Index of alternatives": the terms on which one thing can be had instead of another, market price or not.

## The premise sets

| id | argument | verdict (Lean) | premise that decides |
|----|----------|----------------|----------------------|
| A0160 | Mises 1920: without private ownership of the means of production there is no market for them, without a market no prices, without prices no economic calculation | VALID: in no socialist order can there be calculation, nor, where the data change, rational economy, mark `+` (`KC1_no_calculation`); INVALID without the step from prices to calculation (`KC1_without_pricing_link_countermodel`); INCONSISTENT: "without economic calculation there can be no economy" read of every conceivable order, a reading Mises himself excludes, with the static state he allows as conceivable, mark `+` (`KC1_static_state`); CONSISTENT: either of those two alone (`KC1_static_state_models`) | `noPricing`, "without a pricing mechanism, there is no economic calculation"; the reply of A0162 concerns it |
| A0161 | Hayek 1945: the relevant knowledge is dispersed and cannot be given to a single mind | VALID: no single mind can work out the best use of resources from the facts (`KC2_no_single_mind`); INVALID: from there to the claim that no board can come to fix the balancing prices (`KC2_board_countermodel`); VALID with the premise that whoever can fix them can be given every relevant fact, mark `+` (`KC2_no_board_with_holding`); CONSISTENT: Hayek's premises without Mises's conclusion, and Mises's premises without Hayek's (`KC2_apart_from_mises_models`) | `dispersed`, for one mind; for a board that fixes prices also `settingNeedsAll`, which Hayek does not state here and Lange denies |
| A0162 | Lange 1938, reply to Mises: calculation needs an index of alternatives, not a market price | VALID: Mises's conclusion, if only a market gives an index (`KC3_only_market_index`); INVALID without that premise (`KC3_wide_price_countermodel`); VALID: if the data are given in a capitalist economy, the problem of choice is soluble in a socialist one, mark `+` (`KC3_soluble_as_in_capitalism`); INVALID without equal knowledge of the production functions (`KC3_without_technique_countermodel`); INCONSISTENT: Mises's premise on prices with Lange's on the index, of one socialist order, mark `+` (`KC3_both_sides`); CONSISTENT: every set got by leaving out one of the five (`KC3_one_left_out_models`) | `onlyMarket` against `indexGiven`: whether there is an index of alternatives where there is no market |
| A0163 | Taylor 1929, taken up by Lange 1938 in reply to Hayek 1935 and Robbins: the right valuations are found by trial and error | VALID: when neither a surplus nor a deficit appears, the valuation is right (`KC4_stop_at_the_right_value`); INVALID if a valuation too low gives no sign (`KC4_no_sign_countermodel`); VALID: some trial reaches the right valuation, if that valuation does not move meanwhile, mark `+` (`KC4_trials_arrive`); INVALID without that condition: a value that rises by one step at each trial may never be reached (`KC4_moving_target_countermodel`) | `still`, the right valuation stays the same during the trials; no premise says who makes the corrections |

### Premises in words and their sources

- **Ownership and market (A0160)**: M 89 (F0195): "Under socialism all the means of production are the property of the community." This gives
  `socialism`. `ownership` is M 112: "Exchange relations between production-goods can only be established on the basis of private
  ownership of the means of production." Mises says it against a plan in which the branches of a socialist economy pay each other.
- **Market, prices, calculation (A0160)**: M 111: "Where there is no free market, there is no pricing mechanism; without a pricing mechanism, there is
  no economic calculation." The two halves are `noMarket` and `noPricing`. That the free market of this sentence is the
  exchange of production-goods of the other is RECONSTRUCTED; a socialist order may have a market and money for consumption-goods (M 91-92).
- **Calculation and economy (A0160)**: M 105: "Without economic calculation there can be no economy." `noEconomy` keeps this for orders whose data change,
  since M 109 says: "The static state can dispense with economic calculation", and "if we assume that the first disposition of the static socialist economy
  follows on the basis of the final state of the competitive economy, we might at all events conceive of a socialist production system
  which is rationally controlled from an economic point of view. But this is only conceptually possible." This is `staticCase`, under that condition; he adds that "a static state
  is impossible in real life" (M 109). `everyOrder` reads the sentence of M 105 without any limit. It is RECONSTRUCTED, and a reading Mises himself excludes: where calculation is impossible there can be, he
  goes on, "in our sense of the term - no economy whatsoever", and "in general it would be impossible to speak of rational production any more" (M 105). He also exempts simple conditions,
  such as a household (M 102), and "trivial and secondary matters" (M 105).
- **Dispersed knowledge (A0161)**: H I (F0196): the data "are never for the whole society 'given' to a single mind which could work
  out the implications and can never be so given". This is `dispersed`. `onlyIfAll` is H VII, on the values of the factors of production: "Only to a mind to which all these facts were
  simultaneously known would the answer necessarily follow from the facts given to it."
- **A board that fixes prices (A0161)**: `settingNeedsAll` is RECONSTRUCTED. Lange (F0197) denies something close to it: "Neither is there needed any knowledge
  of the demand and supply functions" (L 89). Hayek does speak of a central board: "We cannot expect that this problem will be solved by first communicating all this knowledge to a central board
  which, after integrating all knowledge, issues its orders" (H V). That board is given all the knowledge and issues orders; it is not the board that sets prices, of which the row speaks. H VII names Lange,
  for the statue he promises to Mises, and does not describe his scheme.
- **Two senses of price (A0162)**: Lange charges Mises with confusing two senses of the word: Mises's contention "is based on a confusion concerning the nature of prices" (L 59). The rows keep
  the two senses apart, as `MarketPrice` and `Index`. L 59-60: price may mean "the exchange ratio of two commodities on a market", or it "may have the generalized meaning of
  'terms on which alternatives are offered.'" `needsIndex` is L 61: "It is only in the latter sense that 'prices' are indispensable for the allocation of
  resources". `noMarketPrice` is also L 61: "there are obviously no prices of capital goods in the sense of exchange ratios on a market".
- **What Lange reports of Mises (A0162)**: `onlyMarket` is L 61-62: "according to him, without private ownership of the means of production no determinate index of alternatives exists (at least
  in the sphere of capital goods)". The words are Lange's. Mises's own are about prices: "as soon as one gives up the conception of a freely established monetary price for goods of a higher
  order, rational production becomes completely impossible" (M 104), and "it is precisely in market dealings that market prices to be taken as the bases of calculation are formed" (M 111). He grants that
  a means of production may be valued without a market, but not in a common unit (M 107-108, quoted under A0160 below). The premise is stated with the market in place of ownership, which L 61 allows: from there being no market for capital goods,
  "Professor Mises argues, there is no 'index of alternatives' available in the sphere of capital goods."
- **The three data (A0162)**: L 60: "To solve the problem three data are needed", a preference scale, "knowledge of the 'terms on which alternatives are offered'", and "knowledge of the amount of
  resources available". "Those three data being given, the problem of choice is soluble." This is `threeData`. `sameData`: a socialist economy may regard the
  first and the third as given, "at least in as great a degree as they are given in a capitalist economy" (L 60). `termsFromRest`: these being given, the terms "are determined ultimately
  by the technical possibilities of transformation of one commodity into another, i.e., by the production functions" (L 61). `sameTechnique`: the administrators "will have exactly the same knowledge, or lack of knowledge, of
  the production functions as the capitalist entrepreneurs have" (L 61).
- **What is added to them (A0162)**: Lange's own question is "whether the data under 2 are accessible to the administrators of a socialist economy. Professor Mises denies this" (L 60); 2 is the knowledge
  of the terms. His answer is that the terms "are determined" (L 61); that whoever is given the rest is given the terms is
  RECONSTRUCTED. So is `capitalistCase`, that in a capitalist economy the data are given: he only compares. `indexGiven` is L 61: "they are also
  given in a socialist economy". `indexEnough` is RECONSTRUCTED from the sentence on the three data, the other two taken as given. That "soluble" and
  Mises's "calculation" are one question is how Lange takes it: he concludes that the "denial of the possibility of economic calculation in a socialist system must be rejected" (L 62).
- **Signs of a wrong valuation (A0163)**: T 53 (F0198): "a too-high valuation of any factor would cause the stock of that factor to show a surplus at the end of the productive
  period"; "a too-low valuation of any factor in the tables would be certain to cause a deficit in the stock of that factor". These are `tooHigh` and `tooLow`.
- **Corrections (A0163)**: T 54: the authorities "would now proceed to lower valuations which had proved too high and raise those which had proved too low", and would repeat this "until neither a surplus nor
  a deficit appeared, when they would rightly conclude that the valuation which was then attached to any particular factor correctly expressed the effective importance of that
  factor". Lange: the price "has to be raised if demand exceeds supply and lowered if the reverse is the case" (L 86). The step
  of one unit is RECONSTRUCTED.
- **A right valuation that does not move (A0163)**: `still` is RECONSTRUCTED. Taylor takes the quantity of each factor in a period to be "substantially determinate" (T 52); Lange says that in general "each successive
  set of prices is nearer to satisfying the objective equilibrium condition than the preceding one" (L 71, note 20), and names cases in which it
  is not so.

### Witnesses

- A0160: `KC1_mises_model`, with an order of private ownership that calculates, a socialist one that does not, and a static one.
- A0161: `KC2_hayek_model`, two people who each know what the other does not; it satisfies the premises of both VALID theorems.
- A0162: `KC3_only_market_index_model` and `KC3_lange_model`, one for each VALID theorem.
- A0163: `KC4_trials_model` satisfies the premises of both VALID theorems.

## What each row answers

**A0160.** *Question*: does the impossibility of calculation follow from common ownership? *Argument*: with common ownership production-goods are not
exchanged; what is not exchanged has no price; without prices there is no calculation; without calculation, where the data change, no rational economy. *Shows*:
the conclusion follows for every conceivable socialist order, and not only for those that have existed. It takes four links, and the one from prices to calculation is a claim
about what calculating requires, not about ownership. The last sentence of the chain has a limit, which Mises states himself: taken of every order without exception, a reading he himself excludes, it
contradicts what he says of the static state. *Open*: whether something other than a market price can do the work of one. Mises considers calculation in kind and
calculation in labour time and rejects both (M 104, M 113-115). He grants that the administration may "be able to calculate the value of any means of production by calculating the
consequence of its withdrawal in relation to the satisfaction of needs", and adds that "it cannot reduce this value to the uniform expression of a money price" (M 107-108). An index fixed for accounting is Lange's proposal.

**A0161.** *Question*: is Hayek's argument the same as Mises's, and does it reach a board that fixes prices? *Argument*: working the answer out from the facts takes all the relevant facts; no mind
can be given them all. *Shows*: no single mind can do it. The premises do not mention ownership, markets or prices, and the two arguments do not contain each other: each set of premises has a model in which the
conclusion of the other fails. They meet elsewhere. Mises too writes that "the mind of one man alone - be it never so cunning, is too weak to grasp the importance of any single one among the countlessly many goods of a higher
order" (M 102), and adds that no one can make such judgements "without the aid of some system of computation"; and Hayek recalls
the thesis of Mises on the price system and the difficulties "which some still find in accepting it" (H VII). What Hayek adds is a reason: prices carry to each person the little that person needs of what others know (H VI). *Open*: the step to a board that only fixes
prices and corrects them. It needs `settingNeedsAll`, or another premise in its place. Hayek writes that a central planner "will have to find some way or other in which the decisions
depending on them can be left to the 'man on the spot'" (H IV); in Lange's scheme the managers decide output and method, and the board the prices. Whether that
is enough of what Hayek asks is not settled by the row.

**A0162.** *Question*: does calculation need market prices, or only an index of alternatives? *Argument*: choosing takes preferences, resources and the terms on which one thing can be had for another; the
terms depend on technique, and administrators know as much of it as entrepreneurs do. *Shows*: with "price" in the wide sense the conclusion of A0160 needs one more premise, that only a market gives an index; and
on Lange's premises a socialist economy can solve the problem if a capitalist one can. His conclusion is a comparison: he
claims the same knowledge "or lack of knowledge", not that anyone knows everything. The premises of the two sides cannot all be held of one socialist order, and
any four of the five can. *Open*: what it takes for the terms to be given. Lange passes from their being determined to their being accessible; Hayek writes of a step of this kind, in Schumpeter, that to assume
"all the knowledge to be given to a single mind" is "to assume the problem away" (H VII).

**A0163.** *Question*: can the right valuations be found without knowing them beforehand? *Argument*: a wrong valuation leaves a surplus or a deficit; lower it
after the first, raise it after the second, and stop when there is neither. *Shows*: whoever stops there has the right valuation, and whoever continues gets there, with no knowledge but the
two signs, if the right valuation stays where it is. In the countermodel it rises by one unit at each trial, starting
one unit above the valuation in use: the signs are all there, the corrections are all made, and the right valuation is never reached, though the error stays at one unit. No premise says who corrects. Lange describes the same procedure for a competitive market (L 70-72), so that the theorem
and the countermodel hold of both. *Open*: how fast the data change compared with the trials, which is a question of fact. Hayek writes that
"economic problems arise always and only in consequence of change" (H IV), and says of the price system too that its adjustments "are probably never 'perfect' in the sense in which the economist conceives of them in his equilibrium analysis" (H VI). Lange
thinks the board could need fewer trials than a market does (L 89).

**What each reply answers.** Lange's pages 59-62 answer Mises and name him; page 80 comes back to him, on whether prices fixed by a board
must be arbitrary. The rest of pages 62-90 answers Hayek and Robbins as they wrote in 1935 and 1934, not Hayek's article of 1945, which is later; this page sets that article beside the reply, Lange does not. Taylor wrote
before both: he meets a doubt that he expects from "more than one economist" (T 51), and it is Lange who says that his paper "provides in substance the answer to Professor
Hayek's and Professor Robbins' argument" (L 64-65).

**In principle and in practice.** Mises says "impossible" of every socialist order. Hayek in 1935 (F0200) says that fixing values from complete data "is not an impossibility in the sense that it is logically
contradictory", and goes on that whoever takes this for an answer has not perceived "the real nature of the problem": in practice it is "humanly impracticable and impossible" (pages 207-208). Lange quotes the first half and reads it as giving up "the essential point of
Professor Mises' position" (L 62-63). Barone (F0199), whom Lange cites for the view that the equations "must be solved also in a socialist society by trial and error" (L 64), writes that they "are not soluble *a priori*, on paper" (page 288) and that experiments on a large scale are needed. Hayek's note on
him in 1945 says that stating the conditions of a rational allocation is "something altogether different from knowing how the allocation of resources satisfying these conditions can be found in practice". A0162 is about the
first question, A0163 about the second.

## Where the two sides part

- *Price* (definition): whether calculation needs the exchange ratio of a market or any index of alternatives. Settled only by agreeing on what calculation has to do. Hayek uses the wide sense
  too: even a single mind in possession of all the data would need "a numerical index" for each resource (H V).
- *Given* (definition): whether data are given when they determine the answer, or when someone has them.
- *Signs and speed* (fact): whether surplus and deficit show for every good, and whether corrections keep up with change. Settled by observing the procedures at work; no such study is used here.
- *Agreed*: under common ownership capital goods have no market price; a choice between uses needs some measure of what is given up; not every decision is taken
  at the centre (H V; L 75-79, on the managers).

## Existing rows

The rows on economics, in the repository [tollens-debates](https://github.com/marcodelpin/tollens-debates), are about the euro and share no premise with these.

## What core Lean cannot express faithfully

- **One valuation at a time.** A0163 follows one factor. Taylor's tables hold many, and correcting one price can move the right value of another. Lange names cases, as with crops, in which
  trials approach equilibrium "only under special conditions" (L 71-72, note 20). There is no row for them.
- **More or less rational.** Calculation and rational economy are here yes or no. Hayek's comparison is of degree: which system can be expected to make "fuller use" of the existing knowledge (H II).
- **Knowledge that cannot be put into statistics.** Hayek speaks of knowledge that "by its nature cannot enter into statistics" (H IV). The row says only that some relevant fact cannot be given to a mind, not why.
- **Incentives.** Whether managers would follow the rules is discussed by both sides and is not in these rows.

## Sources

- F0195: Mises 1920, Economic Calculation in the Socialist Commonwealth, English of S. Adler in Hayek (ed.), Collectivist Economic Planning, 1935, pages
  87-130, read at https://archive.org/details/in.ernet.dli.2015.274950 ; the German original was not read
- F0196: Hayek 1945, The Use of Knowledge in Society, American Economic Review 35, 4, pages 519-530, read at
  https://www.econlib.org/library/Essays/hykKnw.html (in the copy of the Internet Archive)
- F0197: Lange 1936-37, On the Economic Theory of Socialism, reprinted with additions and some changes in Lippincott (ed.), On the Economic Theory of Socialism, 1938, pages 55-143,
  read at https://archive.org/details/in.ernet.dli.2015.263328 ; the first version, in the Review of Economic Studies, was not read
- F0198: Taylor 1929, The Guidance of Production in a Socialist State, American Economic Review 19, 1, reprinted in the same volume of 1938, pages 41-54
- F0199: Barone 1908, The Ministry of Production in the Collectivist State, English in Collectivist Economic Planning, 1935, pages 245-290 (same copy as F0195)
- F0200: Hayek 1935, The Present State of the Debate, in Collectivist Economic Planning, 1935, pages 201-243 (same copy)

Not read, and given no verdict: Hayek 1940, Socialist Calculation: The Competitive "Solution", his direct reply to Lange, named in the note of F0196; Robbins 1934, The Great Depression, known here through Lange's
quotation. In the quotations spacing and line-end hyphens are normalized and errors of the scanned text corrected.

## Checklist (Method guide v8, rule 5.3)

| rule | answer |
|---|---|
| 1.1, 4.11 | yes: the passages used are named; those the rows rest on were read whole |
| 1.2 | n/a: units are cited by page or section of the author |
| 1.3, 1.5, 2.5, 4.5, 5.2 | n/a: published texts, no discussion |
| 1.4 | in part: no stake of the analyst was declared; formalization and text were written with AI assistance |
| 2.1 | yes: each position cites its source id |
| 2.2, 2.3 | yes: every premise tagged, every added one marked RECONSTRUCTED |
| 2.4 | yes: two readings of "no economy" and two senses of "price", each with its own theorem; two readings of "given", in words |
| 2.6 | n/a: no study is used |
| 2.7, 2.8 | in part: the premises are the authors' own claims, tagged by holder and not graded as facts; the one fact is stipulated |
| 2.9, 2.10 | yes: search level 1; Mises and Barone read in English translation, Lange and Taylor in the reprint of 1938; what was not read is named |
| 3.1, 3.2 | yes |
| 4.1, 4.2, 4.3, 4.4 | yes; the five fields are given per row |
| 4.6 | n/a: no count of a group is claimed |
| 4.7 | yes: "Where the two sides part" |
| 4.8, 4.10 | n/a: plain Markdown page, no colour and no print layout |
| 4.9 | yes: mark `+` on the six verdicts with a reconstructed premise |
| 5.1 | human review: none yet; the authors cannot be asked |
| 5.3 | yes |

## How to verify

```
bash verify.sh                            # all tables, the calculation table among them
lean calculation/snippets/A0160.lean      # one row
lake build                                # the whole library, Proofs/Calculation/Debate.lean included
```
