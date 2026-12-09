/-
  NEGATIVE CONTROL for A0143 - the democracy argument (against): the 2011 referendum and the 2026 law

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

/-- A0143 (VALID) The reply drawn from Sola: the 2011 result was driven by fear ("qualche
    referendum ideologico ... dove la paura ... l'ha fatta da padrona", F0177) and, RECONSTRUCTED,
    a result driven by fear does not stay the popular will; with the reading that the law goes
    against the popular will only if the rejection still stands, the law does NOT go against it. -/
theorem N1_reply_not_against
    (FearDriven StillTheWill Contrary : Prop)
    -- [Sola's premise] the 2011 result was driven by fear, an interpretation (F0177, 2026)
    (fear : FearDriven)
    -- [Sola's premise] RECONSTRUCTED (implicit): a result driven by fear does not stay the popular will
    (noStand : FearDriven -> Not StillTheWill)
    -- [definition] the law goes against the popular will only if the rejection still stands
    (onlyIf : Contrary -> StillTheWill) :
    Not Contrary :=
  fun c => noStand fear (onlyIf c)

/-- A0143 (INCONSISTENT) The two readings together, with the shared facts: Ambrosi's `stands`
    and Sola's `noStand` cannot both hold. The disagreement is on whether the 2011 result still
    binds (an interpretive premise), not on what happened in 2011. -/
theorem N1_readings_inconsistent
    (Rejected2011 NoVoteSince FearDriven StillTheWill : Prop)
    -- [fact] in the 2011 referendum the voters rejected nuclear power (F0176, 2026; no source given)
    (rejected : Rejected2011)
    -- [fact] no popular vote on nuclear power since 2011 (F0176, 2026)
    (noVote : NoVoteSince)
    -- [Ambrosi's premise] RECONSTRUCTED (implicit): the rejection stands until a new vote
    (stands : Rejected2011 -> NoVoteSince -> StillTheWill)
    -- [Sola's premise] the 2011 result was driven by fear (F0177, 2026)
    (fear : FearDriven)
    -- [Sola's premise] RECONSTRUCTED (implicit): a result driven by fear does not stay the popular will
    (noStand : FearDriven -> Not StillTheWill) :
    False :=
  noStand fear (stands rejected noVote)

theorem N1_law_against_popular_will_twin
    (Rejected2011 NoVoteSince StillTheWill Law Contrary : Prop)
    (rejected : Rejected2011)
    (noVote : NoVoteSince)
    (law : Law)
    (stands : Rejected2011 -> NoVoteSince -> StillTheWill)
    (against : StillTheWill -> Law -> Contrary) :
    Contrary := by
  refine against ?_ law
  exact stands rejected noVote

theorem N1_reply_not_against_twin
    (FearDriven StillTheWill Contrary : Prop)
    (fear : FearDriven)
    (noStand : FearDriven -> Not StillTheWill)
    (onlyIf : Contrary -> StillTheWill) :
    Not Contrary := by
  intro c
  have h := onlyIf c
  exact noStand fear h

theorem N1_readings_inconsistent_twin
    (Rejected2011 NoVoteSince FearDriven StillTheWill : Prop)
    (rejected : Rejected2011)
    (noVote : NoVoteSince)
    (stands : Rejected2011 -> NoVoteSince -> StillTheWill)
    (fear : FearDriven)
    (noStand : FearDriven -> Not StillTheWill) :
    False := by
  have h := stands rejected noVote
  exact noStand fear h

-- CONTROL A0143.1 N1_law_against_popular_will without `stands` (N1_without_stands_countermodel is a countermodel)
theorem N1_law_against_popular_will_control
    (Rejected2011 NoVoteSince StillTheWill Law Contrary : Prop)
    (rejected : Rejected2011)
    (noVote : NoVoteSince)
    (law : Law)
    (against : StillTheWill -> Law -> Contrary) :
    Contrary := by
  refine against ?_ law

-- CONTROL A0143.2 N1_reply_not_against without `noStand`
theorem N1_reply_not_against_control
    (FearDriven StillTheWill Contrary : Prop)
    (fear : FearDriven)
    (onlyIf : Contrary -> StillTheWill) :
    Not Contrary := by
  intro c
  have h := onlyIf c

-- CONTROL A0143.3 N1_readings_inconsistent without Sola's `noStand`
theorem N1_readings_inconsistent_control
    (Rejected2011 NoVoteSince FearDriven StillTheWill : Prop)
    (rejected : Rejected2011)
    (noVote : NoVoteSince)
    (stands : Rejected2011 -> NoVoteSince -> StillTheWill)
    (fear : FearDriven) :
    False := by
  have h := stands rejected noVote

end Editorials.Referendum
