/-
  A0143 - the democracy argument (against): the 2011 referendum and the 2026 law
  Verdict: VALID only with the added premise `stands`; INVALID without it (countermodel `N1_without_stands_countermodel`); VALID (the reply, `N1_reply_not_against`); INCONSISTENT (the two readings together, with the 2011 facts and `fear`); CONSISTENT (the two rules alone, without `fear`)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Editorials/Nuclear.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean editorials/snippets/A0143.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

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

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Editorials.Referendum.N1_law_against_popular_will
#print axioms Editorials.Referendum.N1_without_stands_countermodel
#print axioms Editorials.Referendum.N1_reply_not_against
#print axioms Editorials.Referendum.N1_readings_inconsistent
#print axioms Editorials.Referendum.N1_readings_without_fear_model
