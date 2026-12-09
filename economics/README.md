**English** | [Italiano](README.it.md)

# Economics and politics

Status of the analysis: depth 1: 13 rows (criteria met on their own, of 13 rows: every premise sourced 0, objections and replies 13, calibrated against a published result 0); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root.

A third domain, economics and politics, starts with the EU and the euro (`Proofs/Economics/`,
A0087-A0099): the theses of a blog critical of the euro (`economics/GOOFYNOMICS.md`, E1-E15), the published
case for the euro answering them (`economics/PRO-EURO.md`, C1-C15), and EU-level arguments paired in
`economics/PRO-EURO.md` (C16-C20 against E16-E20: E16-E18 from the same blog, E19-E20 from other
critics), with their contested empirical premises side by side (`economics/COMPARISON.md`). Lean formalizes the pairs where logic can say

Topic 1, the EU and the euro: `Proofs/Economics/Euro.lean`, one id per pair of a thesis E and its answer C.
Lean 4 core has no real numbers: quantities are whole numbers on a stated scale (multipliers and
elasticities in hundredths, changes in points or tenths of a point), ratios are compared by
cross-multiplication, and A0088 is proved for any type satisfying a short list of algebraic laws declared as
explicit hypotheses (the integers are shown to satisfy them). Numbers marked "illustrative" in a model are
not data. Verdicts say what follows from which premises, never which side is right.

| id | pair | verdicts | premise that decides |
|----|------|----------|----------------------|
| A0087 (was X1) | E7 / C7, debt ratio after a spending cut | VALID: the ratio rises exactly when multiplier x debt ratio > 1; E7's reading (m = 1, debt above GDP) and C7's (m <= 0) each VALID; CONSISTENT: state-dependent multiplier | the value of the multiplier (R9 of `COMPARISON.md`), not the algebra |
| A0088 (was X2) | E13 / C13, Tinbergen | VALID: one instrument cannot reach every pair of targets (any scalars without zero divisors); VALID: E13's collinear pair (each instrument moves output and balance by equal and opposite amounts, so the targets always sum to zero) misses (1, 1), a property of this pair, not of collinearity (columns (1, 1) and (2, 2) reach it); CONSISTENT: C13's two independent instruments reach every target | whether the second instrument is independent of the first (rank) |
| A0089 (was X3) | E5 / C5, adjustment channels | VALID: fixed rate + two channels + Phillips + a positive competitiveness gain => unemployment above the natural rate; INVALID without exhaustiveness (productivity countermodel); VALID again with "productivity rises only with labour shedding" and a positive gain | exhaustiveness of the two channels |
| A0090 (was X4) | E11 / C11, Marshall-Lerner | VALID to first order with supply prices fixed: with balanced initial trade, the linearized change of the balance after a devaluation is positive iff the elasticities sum to more than 1; E11 P2 (Greece, 1.1) satisfies it; INVALID without balanced trade | the elasticity values (R13); both sides accept the condition |
| A0091 (was X5) | E9 / C9, pass-through | VALID: one episode (1992-93, observed inflation 4% against a 20% depreciation) refutes the universal claim "devaluation = equal observed inflation" (not a causal pass-through coefficient, which would need the counterfactual price path); VALID: partial historical => partial after exit, with invariance; INVALID without it | whether the monetary regime changes pass-through (C9 denies) |
| A0092 (was X6) | E2 / C2, private foreign debt | VALID as a contribution inequality: public debt flat => the change in private foreign debt is at least the change in total foreign debt (it does not assume that foreign debt rose), with the bridge "no shift of public debt to foreign holders"; INVALID without it; CONSISTENT: joint model of both sides' premises (Spain) | the bridge, left implicit by E2 |
| A0093 (was X7) | E1 / C1, OCA and endogeneity | VALID: union, no mobility, no transfers, asymmetric shock, with the absorption premise `Absorbs` (the shock is absorbed through some channel, and only through one that exists) and the exhaustiveness premise `four_channels` (no channel besides mobility, transfers, wages and the exchange rate) => adjustment through wages; VALID: C1's endogeneity read as a two-part assumption (integration => synchronization, synchronization => no asymmetric shock), with integration actually achieved => no asymmetric shock, a stronger premise than the correlation C1 P1 states; INVALID without the shock; CONSISTENT: a union with a shock absorber | whether trade integration raises synchronization (E1 P4 against C1 P1) |
| A0094 (was X8) | E6 / C6, who adjusts | VALID: in a closed area the periphery cannot adjust unless the core does; INVALID without closure; computed: the asymmetric scoreboard thresholds (C6 P3) | closure of the area; both sides accept the identity |
| A0095 (was X9) | E8 / C8, what "sustainable" means | VALID: C8's reading (the backstop removes the self-fulfilling run) and E8's (the backstop leaves the real imbalance where it was), each under its premise; CONSISTENT: joint model, sustainable in C8's sense and not in E8's; INVALID without the unmoved-imbalance premise | which sense of "sustainable" (liquidity or real imbalance); then whether the backstop moves the imbalance |
| A0096 (was X10) | E10 / C10, real wages after a devaluation | VALID: one decade (1970s) refutes "inflation cuts real wages", one episode (1992) refutes the one-for-one cut; VALID: C10 with a flat reference path; CONSISTENT: joint model on 1992; INVALID: the observed change does not decide the gap from the reference path | the counterfactual path, which neither side measures (R12) |
| A0097 (was X11) | E16 / C20, Italy and the EU budget | CONSISTENT: net contributor (97 or 64 billion) while receiving a plan of 194.4 billion; VALID: with loans counted, net contributor iff loans < balance; computed, as a hypothetical accounting exercise (a 2000-2022 balance against the whole 2021-2026 allocation, different periods): the loan rule turns the sign, the grant rule does not | DEFINITION: whether loans (repaid) count as receipts (R18) |
| A0098 (was X12) | E17 / C16, the single market in a recession | VALID: partners cutting domestic demand, with their import share fixed and positive => intra-EU exports fall; INVALID without the cut; CONSISTENT: the level gain (8%, C16) holds while intra-EU exports fall | whether partners respond by cutting demand (C6 P4, a point of agreement); level and flow are different quantities (R19) |
| A0099 (was X13) | E18 / C19, the euro's international role | CONSISTENT: second most traded and a falling reserve share; INVALID: the rank does not decide the reserve share; INVALID: more independence need not give more sovereignty (C19's "not necessarily") | different quantities (R20); for sovereignty, the empirical link between instruments and outcomes |

Not yet formalized (listed with the reason on the site): E3, E4, E12, E14, E15, E19, E20 and
C3, C4, C12, C14, C15, C17, C18; also E6 P3 (a dynamic response rule) and the policy inferences of E2
and C2. For each of them logic can still say which steps follow and which premise decides; the truth
of the deciding premise (a datum, a forecast or a value principle) stays outside logic.
