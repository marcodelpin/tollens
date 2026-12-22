**English** | [Italiano](README.it.md)

# Editorials - two opposing pieces on nuclear power in Italy

Status of the analysis: depth 3: 4 rows, 2: 1 (criteria met on their own, of 5 rows: every premise sourced 5, objections and replies 4, calibrated against a published result 0); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root. Lean: `Proofs/Editorials/Nuclear.lean`, one block per row
(A0143-A0147); each row has a standalone snippet `editorials/snippets/<id>.lean` and a negative
control `editorials/controls/<id>_control.lean`.

What this topic tests: formalizing ordinary public argument. Two opinion pieces published on the
same day, one against and one for the return of nuclear power in Italy, after the Senate's final
vote on the enabling law. Each main argument is written as premises and a conclusion; the
premises the authors leave implicit are added and marked RECONSTRUCTED. Empirical claims are
declared as premises tagged `[fact]` with the source the editorial gives, or "no source given":
Tollens does not check them, it shows which conclusions depend on them. A verdict says what
follows from which premises; it says nothing on nuclear power itself, and nothing on which
editorial is right.

## The sources

- **F0176** (against): Elisabetta Ambrosi, "C'è un doppio furto nel via libera definitivo del
  governo al ritorno del nucleare: di scienza e di democrazia", Il Fatto Quotidiano (blog section
  of its official site), 25 September 2026,
  https://www.ilfattoquotidiano.it/2026/09/25/nucleare-italia-governo-ddl-notizie/8517745/
- **F0177** (for): Cristofaro Sola, "Il nuovo nucleare? Un sì grande quanto l'Italia",
  L'Opinione delle Libertà (editorials section of its official site), 25 September 2026,
  https://opinione.it/editoriali/2026/09/25/cristofaro-sola-nucleare-legge-delega-pichetto-smr-senato/

Both pages were freely readable when this topic was written (9 December 2026). Titles and
quotations are given in the original Italian spelling, accents included, on this page as on the
Italian one; quotations are short, and the English that follows each is a translation made for
this page, marked [translation]. The pieces contain other material (party politics in F0177, the
expropriation clause and the waste depository in F0176) that is not formalized here.

## Numbers and scale

Years are whole numbers, counted as the delay from the 2026 law. Energy is in TWh per year,
whole numbers. Every general claim is proved for any values satisfying the stated premises; the
specific numbers (391 TWh, 8 years) are the figures the editorials give, and other numbers appear
only in countermodels.

## The arguments

| id | argument | verdicts | premise that decides |
|----|----------|----------|----------------------|
| A0143 | F0176, democracy: the voters rejected nuclear power in the 2011 referendum, no vote since, the 2026 law reintroduces it; so the law goes against the popular will. Reply drawn from F0177: the 2011 result was driven by fear | VALID only with the added premise `stands` (and the bridge `against`: if the rejection is still the popular will, the law goes against it); INVALID without `stands` (countermodel `N1_without_stands_countermodel`); VALID (the reply, from `fear`, `noStand` and the reading `onlyIf`, `N1_reply_not_against`); INCONSISTENT (the two readings together with the facts `rejected` and `noVote` and with `fear`, `N1_readings_inconsistent`); CONSISTENT (the two rules can both hold, in one model where the 2011 result is not driven by fear, `N1_readings_without_fear_model`) | RECONSTRUCTED, interpretive: a rejection by referendum stays the popular will until a new popular vote (`stands`); the reply denies it for a result driven by fear (`noStand`), and needs two more premises: that the 2011 result was driven by fear (`fear`, F0177 says it of the past referendums collectively) and that the law goes against the popular will only if the rejection still stands (`onlyIf`) |
| A0144 | The delay: F0176 says the first reactor comes in 2034-35 and that is too late for cutting emissions; F0177 replies to that objection (`N2_delay_acceptable`): 2033, at most 2034, and eight years pass quickly | VALID only with the added premise (Ambrosi's horizon, `N2_delay_too_long`); VALID only with the added premise (Sola's horizon, `N2_delay_acceptable`); CONSISTENT (the dates overlap at 2034, `N2_dates_overlap`) | RECONSTRUCTED, a value: each piece's acceptable horizon `H` for its own goal (under 8 years for F0176, at least 8 for F0177; the two theorems are separate, so the two `H` need not be equal); the dates alone decide neither conclusion (`N2_dates_alone_countermodel` for F0176's, `N2_dates_alone_countermodel_acceptable` for F0177's) |
| A0145 | F0176, sufficiency: renewables are available when needed thanks to storage and smart grids; so a supply that meets demand exists with no nuclear power | VALID only with the added premise `volume` (the proof does not use `available`); INVALID from availability alone (countermodel `N3_availability_alone_countermodel`) | RECONSTRUCTED, a fact: the non-nuclear low-carbon supply with storage covers the whole demand, compared as annual totals for one year (`volume`); F0176 gives no year and no figure |
| A0146 | F0177, demand: demand grows to 391 TWh in 2035 (Terna), solar alone is not enough; so nuclear power is needed. It is F0177's answer to the renewables-only position of A0145 | VALID with `mixShort` (RECONSTRUCTED, no figure given; of the stated premises only `mixShort` is needed); INVALID without it (countermodel `N4_solar_short_countermodel`) | RECONSTRUCTED as a bound on annual totals: the whole non-nuclear mix (solar, wind, hydro, storage) falls short of demand (`mixShort`); F0177 asserts the importance of nuclear power with no figure for the whole mix, and "solar is not enough" does not give it |
| A0147 | Where the two pieces disagree: the premises on which their quantitative conclusions turn, with the comparison premises needed to set them against each other | INCONSISTENT (sufficiency, with the comparison premises `sameDemand` and `sameSupply`, `N5_sufficiency_inconsistent`); INCONSISTENT (horizon, only with the comparison premise `sameHorizon`, `N5_horizon_inconsistent`); CONSISTENT (two different horizons satisfy both pieces, `N5_two_horizons_model`); CONSISTENT (the inputs fixed for the comparison are open to both sides, `N5_shared_facts_open`); VALID (the disputed premises decide, `N5_disputed_premises_decide`) | one fact (can the non-nuclear mix cover the demand, once both pieces are read as annual totals for the same year, demand and supply?) and one value (the acceptable delay), whose conflict needs the premise that the two horizons are one; the referendum reading is in A0143, not in these theorems |

### Premises in words and their sources

- **A0143, F0176.** Explicit: the voters were called "l'ultima volta nel 2011" and "in massa si
  sono espressi contro questa fonte di energia" ([translation] "the last time in 2011" ... "they
  voted against this source of energy in large numbers"): two facts, no source given beyond the
  piece. Explicit: the law reintroduces nuclear power (a fact; both pieces report the final vote).
  Conclusion as written: "un grave furto di democrazia" ([translation] "a serious theft of
  democracy"), read here as "the law goes against the popular will" (`[definition]` in the
  snippet). Added, RECONSTRUCTED: the 2011 rejection is still the popular will, because no vote
  has been held since (`stands`). The reply is drawn from F0177, which calls the past votes "qualche
  referendum ideologico ... dove la paura dell'olocausto nucleare l'ha fatta da padrona"
  ([translation] "some ideological referendum ... where the fear of nuclear holocaust ruled");
  RECONSTRUCTED from it: a result driven by fear does not stay the popular will (`noStand`). F0177
  says this of the past referendums collectively ("qualche referendum"); applying it to the 2011
  vote (`fear`) is a further reconstruction. The reply also uses the reading that the law goes
  against the popular will only if the rejection still stands (`onlyIf`, `[definition]` in the
  snippet). The two rules `stands` and `noStand` conflict only together with the 2011 facts and
  `fear`: without `fear` both can hold: one model has both rules and a 2011 result not driven by fear
  (`N1_readings_without_fear_model`).
  F0177 does not argue this point at length; the reply is its premise made explicit, not its main
  argument. Whether a referendum result binds the legislator in law is a legal question this page
  does not formalize: it would need the official legal texts and the case law, and no verdict here
  rests on it.
- **A0144.** F0176 reports the minister's estimate, "Lo stesso Pichetto Fratin parla di 2034-35"
  ([translation] "Pichetto Fratin himself speaks of 2034-35"), adds her own assessment,
  "probabilmente peccando per ottimismo" ([translation] "probably erring on optimism"), and "dieci anni per un
  clima che cambia velocemente e drammaticamente sono tantissimi" ([translation] "ten years, for a
  climate that changes fast and dramatically, are a very long time"). F0177 reports the schedule:
  "il 2033, massimo il 2034" ([translation] "2033, at most 2034"), and replies "otto anni passano
  in fretta" ([translation] "eight years pass quickly"). The dates are facts that each piece takes
  from the government (not checked here); the horizons are value premises, RECONSTRUCTED from the
  two quoted sentences. The weakest horizon premise that gives F0176's conclusion from the earliest
  date it accepts (2034) is "under 8 years"; F0177's "eight years pass quickly" is read as "8 years
  are acceptable". The two goals differ: F0176 judges the delay against emission cuts, F0177
  against a supply free of fossil fuels; the predicate "the delay is acceptable for the goal" is
  the same form for both, not the same goal, and each piece has its own horizon. A delay of 8
  with a horizon of 8 refutes F0176's conclusion, and a delay of 8 with a horizon of 7 refutes
  F0177's: the dates alone decide neither.
- **A0145, F0176.** Explicit: renewables "possono tranquillamente essere disponibili grazie ai
  sistemi di accumulo o alle 'smart grids'" ([translation] "can easily be available thanks to
  storage systems or smart grids"), a fact, no source given. Conclusion: relying on "rinnovabili da
  sole" ([translation] "renewables alone") is possible, "riducendo progressivamente la quota di
  dipendenza dal gas" ([translation] "progressively reducing the share of dependence on gas").
  Added, RECONSTRUCTED: the non-nuclear supply with storage delivers at least the demand
  (`volume`), the quantity the availability claim does not state. The piece names no year and no
  figure; `volume` compares annual totals for one year, a reading of the piece, not a commitment it
  makes to cover a given demand in a given year.
- **A0146, F0177.** Explicit, sourced: Terna's report "Adeguatezza Italia" gives 311.3 TWh of
  demand in 2025 and 391 TWh in 2035 (a fact the editorial cites; not checked here). Explicit, no
  figure: "Non basta l'energia solare per coprire il fabbisogno energetico della Nazione"
  ([translation] "Solar energy is not enough to cover the nation's energy needs"). Explicit, no
  figure: "senza il piatto forte, che è il nucleare, non si va da nessuna parte" ([translation]
  "without the main course, which is nuclear, we get nowhere"), RECONSTRUCTED as `mixShort`, a
  bound on the annual total of the whole non-nuclear mix that the piece does not state. The piece itself
  lists the rest of the mix ("solare, eolico, idroelettrico, accumuli"); the snippet declares solar
  as part of it (`[definition]`).
- **A0147.** The inputs fixed for the comparison: demand of 391 TWh (F0177's figure, not
  contested by F0176) and a first reactor in 2034 (inside both ranges; neither piece fixes that
  date). The 2011 result is shared too, but it
  appears only in the theorems of A0143, not in those of A0147. The disputed premises: `volume`
  against `mixShort` (a fact about how much the non-nuclear mix can deliver), the two horizons (a
  value), and `stands` against `noStand` (an interpretation of the 2011 vote, A0143). Setting them
  against each other needs comparison premises that neither piece states: for sufficiency, that
  both speak of the same year and demand and the same non-nuclear supply (`sameDemand`,
  `sameSupply`); for the horizons, that the two acceptable waits are one (`sameHorizon`), while
  the pieces judge the delay against different goals and two different horizons satisfy both
  (`N5_two_horizons_model`); for the referendum, the 2011 facts and the reading `fear` (A0143).
  `N5_shared_facts_open` shows that the inputs fixed for the comparison are consistent with both sides'
  conclusions; `N5_disputed_premises_decide` shows that, given those facts, the disputed premises
  fix the quantitative conclusions, each pair on its own branch. None of the disputed pairs is
  inconsistent on its own: each conflict needs the comparison premises or facts listed above. This
  does not mean that no other reconstruction of the two pieces could locate the disagreement
  elsewhere.

## What the verdicts say and do not say

- The countermodels show that, without the named premise, the other premises of the row can hold
  while the conclusion fails. They are about the logical form, not about Italy: "a non-nuclear
  supply of 400 TWh" in `N4_solar_short_countermodel` is a value chosen to make the premises true,
  not an estimate.
- A rejected control shows that the published proof uses the premise it removes; necessity is
  claimed only where a countermodel is named (the `model:` entries of `tools/controls.tsv`).
- Which of the disputed premises is true is not decided here. One of them (`volume` against
  `mixShort`) is an empirical question that neither piece supports with a figure; the other two are
  value or interpretive premises, on which no proof can decide.

## How to verify

`lean editorials/snippets/<id>.lean` for one row; `bash verify.sh` for every row of every topic
(see the root `README.md`).
