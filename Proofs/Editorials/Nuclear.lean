/-
  Editorials - two opposing newspaper editorials on one issue: a return to nuclear power in Italy.

  F0176: Elisabetta Ambrosi, "C'e' un doppio furto nel via libera definitivo del governo al ritorno
  del nucleare: di scienza e di democrazia", Il Fatto Quotidiano (blog section of its site),
  25 September 2026 (AGAINST the return).
  F0177: Cristofaro Sola, "Il nuovo nucleare? Un si' grande quanto l'Italia", L'Opinione delle
  Liberta' (editorials section of its site), 25 September 2026 (FOR the return).
  (Titles are transliterated to ASCII in this source file; the topic pages give the exact
  spelling, accents included.)

  Each piece's main argument is reconstructed as premises and a conclusion. Explicit premises
  are quoted short in the topic pages; implicit premises are added and tagged as RECONSTRUCTED.
  Empirical claims are declared as premises tagged [fact] with the source the editorial gives
  (or "no source given"): Lean does not check them, it shows which conclusions depend on them.
  As everywhere in this repository, a verdict says what FOLLOWS from which premises, never
  whether nuclear power is a good idea.

  Numbers. Years are whole numbers (delays counted from the 2026 law); energy is in TWh per
  year, whole numbers. Every general claim is proved for any values satisfying the stated
  premises; specific numbers appear only in countermodels and in the figures the editorials give.

  Each block below (one per id) is self-contained: the snippet `editorials/snippets/<id>.lean`
  is the block copied unchanged.
-/

/-! ## A0143 - the democracy argument (against): the 2011 referendum and the 2026 law -/

namespace Editorials.Referendum

/-- A0143 (VALID only with the added premise) Ambrosi's first argument: in 2011 the voters
    rejected nuclear power, no popular vote has been held since, the 2026 law reintroduces it;
    so the law goes against the popular will. The step needs the RECONSTRUCTED premise that a
    rejection by referendum stays the popular will until a new popular vote (`stands`). -/
theorem N1_law_against_popular_will
    (Rejected2011 NoVoteSince StillTheWill Law Contrary : Prop)
    -- [fact] in the 2011 referendum the voters rejected nuclear power (F0176, 2026; no source given)
    (rejected : Rejected2011)
    -- [fact] no popular vote on nuclear power since 2011: "l'ultima volta nel 2011" (F0176, 2026)
    (noVote : NoVoteSince)
    -- [fact] the 2026 law reintroduces nuclear power (F0176 and F0177, 2026, both report the final vote)
    (law : Law)
    -- [Ambrosi's premise] RECONSTRUCTED (implicit): a rejection by referendum stays the popular will until a new popular vote
    (stands : Rejected2011 -> NoVoteSince -> StillTheWill)
    -- [definition] a law that reintroduces what is still the popular will's rejection goes against the popular will
    (against : StillTheWill -> Law -> Contrary) :
    Contrary :=
  against (stands rejected noVote) law

/-- A0143 (countermodel) What `stands` does for `N1_law_against_popular_will`: when the 2011
    rejection is NOT read as still binding (`StillTheWill` false, so `Contrary` false), the three
    facts and the definition hold and the conclusion fails. Without the reconstructed premise
    the conclusion does not follow. -/
theorem N1_without_stands_countermodel :
    True /\ True /\ True /\ (False -> True -> False) /\ Not False :=
  And.intro trivial (And.intro trivial (And.intro trivial
    (And.intro (fun h _ => h) (fun h => h))))

/-- A0143 (VALID) The reply drawn from Sola: the 2011 result was driven by fear (F0177 says of
    the past referendums collectively "qualche referendum ideologico ... dove la paura ... l'ha
    fatta da padrona"; applying it to 2011 is RECONSTRUCTED) and, RECONSTRUCTED, a result driven
    by fear does not stay the popular will; with the reading `onlyIf` (the law goes against the
    popular will only if the rejection still stands), the law does NOT go against it. -/
theorem N1_reply_not_against
    (FearDriven StillTheWill Contrary : Prop)
    -- [Sola's premise] RECONSTRUCTED: the 2011 result was driven by fear; F0177 (2026) says it of the past referendums collectively, applied here to 2011
    (fear : FearDriven)
    -- [Sola's premise] RECONSTRUCTED (implicit): a result driven by fear does not stay the popular will
    (noStand : FearDriven -> Not StillTheWill)
    -- [definition] the law goes against the popular will only if the rejection still stands
    (onlyIf : Contrary -> StillTheWill) :
    Not Contrary :=
  fun c => noStand fear (onlyIf c)

/-- A0143 (INCONSISTENT) The two readings together with the facts `rejected` and `noVote` and
    Sola's reading `fear`: Ambrosi's `stands` and Sola's `noStand` cannot all hold with them. The
    two rules alone are compatible (`N1_readings_without_fear_model`): the conflict needs the 2011
    facts and the premise that the 2011 result was driven by fear. -/
theorem N1_readings_inconsistent
    (Rejected2011 NoVoteSince FearDriven StillTheWill : Prop)
    -- [fact] in the 2011 referendum the voters rejected nuclear power (F0176, 2026; no source given)
    (rejected : Rejected2011)
    -- [fact] no popular vote on nuclear power since 2011 (F0176, 2026)
    (noVote : NoVoteSince)
    -- [Ambrosi's premise] RECONSTRUCTED (implicit): the rejection stands until a new vote
    (stands : Rejected2011 -> NoVoteSince -> StillTheWill)
    -- [Sola's premise] RECONSTRUCTED: the 2011 result was driven by fear; F0177 (2026) says it of the past referendums collectively, applied here to 2011
    (fear : FearDriven)
    -- [Sola's premise] RECONSTRUCTED (implicit): a result driven by fear does not stay the popular will
    (noStand : FearDriven -> Not StillTheWill) :
    False :=
  noStand fear (stands rejected noVote)

/-- A0143 (model) Without `fear` the two rules are compatible: with the 2011 rejection, no vote
    since and the rejection still the popular will (all true) and the 2011 result NOT driven by
    fear (false), both `stands` and `noStand` hold. -/
theorem N1_readings_without_fear_model :
    (True -> True -> True) /\ (False -> Not True) :=
  And.intro (fun _ _ => trivial) (fun h => False.elim h)

end Editorials.Referendum

/-! ## A0144 - the delay: the same dates, two horizons -/

namespace Editorials.Delay

/-- A0144 (VALID only with the added premise) Ambrosi: the first reactor comes at the earliest
    eight years after the 2026 law (the minister's "2034-35", quoted by F0176), and a delay of
    eight years or more is too long for the goal she names (emission cuts): RECONSTRUCTED from
    "dieci anni per un clima che cambia velocemente ... sono tantissimi" as an acceptable
    horizon `H` below 8. So the delay is not acceptable for that goal. -/
theorem N2_delay_too_long (delay H : Nat)
    -- [fact] first reactor no earlier than 2034, eight years after the law: the minister's estimate quoted by F0176 (2026)
    (dates : 8 <= delay)
    -- [Ambrosi's premise] RECONSTRUCTED: the acceptable horizon for the goal is under eight years
    (horizon : H < 8) :
    Not (delay <= H) := by
  omega

/-- A0144 (VALID only with the added premise) Sola: the first reactor comes in 2033, "massimo il
    2034", at most eight years after the law (the government's schedule, as F0177 reports it),
    and eight years are an acceptable horizon for the goal he names (supply without fossil
    fuels): RECONSTRUCTED from "otto anni passano in fretta". So the delay is acceptable. -/
theorem N2_delay_acceptable (delay H : Nat)
    -- [fact] first reactor in 2033, at most 2034: the schedule as reported by F0177 (2026)
    (dates : delay <= 8)
    -- [Sola's premise] RECONSTRUCTED: an eight-year horizon is acceptable for the goal
    (horizon : 8 <= H) :
    delay <= H := by
  omega

/-- A0144 (countermodel) What `horizon` does for `N2_delay_too_long`: with the delay at 8 (the
    year 2034, inside both editorials' ranges) and a horizon of 8, the fact premise holds and
    the conclusion fails: the dates alone do not give it. -/
theorem N2_dates_alone_countermodel : (8 : Nat) <= 8 /\ (8 : Nat) <= 8 :=
  And.intro (Nat.le_refl 8) (Nat.le_refl 8)

/-- A0144 (countermodel) What `horizon` does for `N2_delay_acceptable`: with the delay at 8 and a
    horizon of 7, the fact premise (`delay <= 8`) holds and the conclusion (`delay <= H`) fails:
    the dates alone do not give Sola's conclusion either. -/
theorem N2_dates_alone_countermodel_acceptable : (8 : Nat) <= 8 /\ Not ((8 : Nat) <= 7) :=
  And.intro (Nat.le_refl 8) (by decide)

/-- A0144 (CONSISTENT) The two editorials' dates overlap: a delay of 8 (2034) satisfies both
    fact premises at once. Their opposite conclusions come from the horizons, not from the dates. -/
theorem N2_dates_overlap : Exists fun delay : Nat => 8 <= delay /\ delay <= 8 :=
  Exists.intro 8 (And.intro (Nat.le_refl 8) (Nat.le_refl 8))

end Editorials.Delay

/-! ## A0145 - renewables with storage are enough (against) -/

namespace Editorials.Sufficiency

/-- A0145 (VALID only with the added premise) Ambrosi: renewables "possono tranquillamente essere
    disponibili grazie ai sistemi di accumulo" (availability, explicit). The conclusion that a
    supply meeting demand exists with no nuclear power needs the RECONSTRUCTED premise that the
    non-nuclear low-carbon sources with storage deliver at least the demand (`volume`): demand
    `D` and non-nuclear supply `N` in TWh per year, for one year. F0176 names no year and no
    figure, so `volume` is a reconstruction as a comparison of annual totals. The proof uses
    `volume`, not `available`. -/
theorem N3_no_nuclear_needed (Available : Prop) (D N : Nat)
    -- [fact] renewables are available when needed thanks to storage and smart grids (F0176, 2026; no source given)
    (available : Available)
    -- [Ambrosi's premise] RECONSTRUCTED (implicit): non-nuclear low-carbon supply with storage covers demand
    (volume : D <= N) :
    Exists fun nuc : Nat => nuc = 0 /\ D <= N + nuc :=
  Exists.intro 0 (And.intro rfl (by omega))

/-- A0145 (countermodel) What `volume` does for `N3_no_nuclear_needed`: availability holds, demand
    is 391 TWh (the Terna figure cited by F0177) and the non-nuclear supply is 300: no supply with
    no nuclear power meets demand. Availability alone does not give the conclusion. -/
theorem N3_availability_alone_countermodel :
    True /\ Not (Exists fun nuc : Nat => nuc = 0 /\ 391 <= 300 + nuc) :=
  And.intro trivial (fun h => match h with
    | Exists.intro nuc hn => by have := hn.1; have := hn.2; omega)

end Editorials.Sufficiency

/-! ## A0146 - demand grows, solar alone is not enough (for) -/

namespace Editorials.Demand

/-- A0146 (VALID only with the added premise) Sola: demand in 2035 is 391 TWh (Terna's projection,
    as cited by F0177); solar alone is not enough ("Non basta l'energia solare"); so a supply that
    meets demand needs nuclear power (`nuc > 0`). From these premises it follows only with the
    premise that the WHOLE non-nuclear mix `N` (solar, wind, hydro, storage) falls short of
    demand (`mixShort`), RECONSTRUCTED as a bound on annual totals from F0177 ("senza il piatto
    forte ... non si va da nessuna parte"), which gives no figure for the whole mix. Of the
    stated premises only `mixShort` is needed. -/
theorem N4_nuclear_needed (D S N : Nat)
    -- [fact] demand in 2035 is 391 TWh per year: Terna, "Adeguatezza Italia", as cited by F0177 (2026); not checked here
    (demand : D = 391)
    -- [fact] solar alone does not cover demand (F0177, 2026; no figure given)
    (solarShort : S < D)
    -- [definition] solar is part of the non-nuclear mix
    (solarInMix : S <= N)
    -- [Sola's premise] RECONSTRUCTED as a bound on annual totals: the whole non-nuclear mix does not cover demand (F0177, 2026; no figure given)
    (mixShort : N < D) :
    forall nuc : Nat, D <= N + nuc -> 0 < nuc := by
  intro nuc h
  omega

/-- A0146 (countermodel) What `mixShort` does for `N4_nuclear_needed`: demand 391, solar 300 (short
    of demand), the non-nuclear mix 400 (solar included): every other premise holds and a supply
    with no nuclear power meets demand. "Solar is not enough" does not give "nuclear is needed". -/
theorem N4_solar_short_countermodel :
    (391 : Nat) = 391 /\ (300 : Nat) < 391 /\ (300 : Nat) <= 400 /\
      Not (forall nuc : Nat, 391 <= 400 + nuc -> 0 < nuc) :=
  And.intro rfl (And.intro (by decide) (And.intro (by decide)
    (fun h => absurd (h 0 (by decide)) (by decide))))

end Editorials.Demand

/-! ## A0147 - where the two editorials disagree -/

namespace Editorials.Disagreement

/-- A0147 (INCONSISTENT) The two sufficiency premises contradict each other once the two pieces
    are compared on the same terms: Ambrosi's `volume` (the non-nuclear supply covers demand,
    A0145) and Sola's `mixShort` (it does not, A0146), with the comparison premises that both
    speak of the same year and demand (`sameDemand`) and of the same non-nuclear supply
    (`sameSupply`). Neither piece states these; they are added to compare them. On those terms the
    disagreement is on an EMPIRICAL quantity, the supply the non-nuclear mix can deliver. -/
theorem N5_sufficiency_inconsistent (DA NA DS NS : Nat)
    -- [Ambrosi's premise] RECONSTRUCTED: non-nuclear supply covers demand, annual totals (F0176, 2026; no year or figure given)
    (volume : DA <= NA)
    -- [Sola's premise] RECONSTRUCTED: the non-nuclear mix does not cover demand (F0177, 2026; no figure given)
    (mixShort : NS < DS)
    -- [definition] RECONSTRUCTED, a comparison premise: the two pieces speak of the same year and the same demand
    (sameDemand : DA = DS)
    -- [definition] RECONSTRUCTED, a comparison premise: and of the same non-nuclear supply
    (sameSupply : NA = NS) :
    False := by
  omega

/-- A0147 (INCONSISTENT) The two horizon premises contradict each other only if the two horizons
    are one: Ambrosi's (under eight years, A0144, for emission cuts) and Sola's (eight years
    acceptable, A0144, for a supply without fossil fuels), with the comparison premise that the two
    acceptable waits are the same (`sameHorizon`). The pieces judge the delay against different
    goals, and two different horizons satisfy both (`N5_two_horizons_model`). -/
theorem N5_horizon_inconsistent (HA HS : Nat)
    -- [Ambrosi's premise] RECONSTRUCTED: the acceptable horizon for emission cuts is under eight years (F0176, 2026)
    (hA : HA < 8)
    -- [Sola's premise] RECONSTRUCTED: an eight-year horizon is acceptable for a supply without fossil fuels (F0177, 2026)
    (hS : 8 <= HS)
    -- [moral premise] RECONSTRUCTED, a comparison premise: the two horizons are one and the same
    (sameHorizon : HA = HS) :
    False := by
  omega

/-- A0147 (model) Without `sameHorizon` the two horizon premises are compatible: a horizon of 7
    years for Ambrosi's goal and one of 8 years for Sola's satisfy both. -/
theorem N5_two_horizons_model : Exists fun HA : Nat => Exists fun HS : Nat => HA < 8 /\ 8 <= HS :=
  Exists.intro 7 (Exists.intro 8 (And.intro (by decide) (by decide)))

/-- A0147 (CONSISTENT) The quantitative facts the two pieces share do not decide between them:
    with demand at 391 TWh and the first reactor eight years away, one choice of the disputed
    quantities (non-nuclear supply `N`, horizon `H`) gives both of Ambrosi's conclusions (no
    nuclear needed, delay too long) and another gives both of Sola's (nuclear needed, delay
    acceptable). The referendum is not in this theorem (see A0143). -/
theorem N5_shared_facts_open :
    (Exists fun N : Nat => Exists fun H : Nat =>
      (391 <= N + 0) /\ Not (8 <= H)) /\
    (Exists fun N : Nat => Exists fun H : Nat =>
      (forall nuc : Nat, 391 <= N + nuc -> 0 < nuc) /\ 8 <= H) :=
  And.intro
    (Exists.intro 400 (Exists.intro 5 (And.intro (by decide) (by decide))))
    (Exists.intro 300 (Exists.intro 10 (And.intro (fun nuc h => by omega) (by decide))))

/-- A0147 (VALID) The inputs fixed for the comparison plus the disputed premises decide the
    quantitative conclusions: for ANY values, with demand 391 and the delay 8, the pair
    (`D <= N`, `H < 8`) gives Ambrosi's two conclusions and the pair (`N < D`, `8 <= H`) gives
    Sola's. The two pairs are separate hypotheses, so `N` and `H` may stand for different values
    in each; the theorem compares annual totals for one year and demand. The referendum is not in
    this theorem (see A0143). -/
theorem N5_disputed_premises_decide (D N delay H : Nat)
    -- [fact] demand in 2035 is 391 TWh: Terna as cited by F0177 (2026); not contested by F0176
    (demand : D = 391)
    -- [fact] the first reactor in 2034, eight years after the law: inside the ranges of F0176 and F0177 (2026)
    (dates : delay = 8) :
    ((D <= N /\ H < 8) ->
        (Exists fun nuc : Nat => nuc = 0 /\ D <= N + nuc) /\ Not (delay <= H)) /\
    ((N < D /\ 8 <= H) ->
        (forall nuc : Nat, D <= N + nuc -> 0 < nuc) /\ delay <= H) := by
  constructor
  . intro h
    exact And.intro (Exists.intro 0 (And.intro rfl (by omega))) (by omega)
  . intro h
    exact And.intro (fun nuc hn => by omega) (by omega)

end Editorials.Disagreement
