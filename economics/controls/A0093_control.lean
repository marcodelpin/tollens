/-
  NEGATIVE CONTROL for A0093 (was X7) - E1 against C1: optimum currency area and endogeneity

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed, or the
  positive form of a countermodel, or an added premise a model violates.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Economics.Euro.OCA

/-- The ways an asymmetric shock can be absorbed (E1, formalization note): the four named
    channels, and `other` for any further channel (price flexibility outside wages, migration of
    capital, ...). That only the four are used is not built into this type: it is the premise
    `four_channels` of `e1_wages`. -/
inductive Channel where
  | mobility
  | transfers
  | wages
  | exchangeRate
  | other

/-- A currency area, described by yes/no facts. -/
structure Area where
  /-- one currency: no national exchange rate -/
  union : Bool
  /-- labour moves easily between regions -/
  mobility : Bool
  /-- large fiscal transfers or a common shock absorber -/
  transfers : Bool
  /-- trade integration has risen -/
  integrated : Bool
  /-- business cycles are synchronized -/
  synchronized : Bool
  /-- a large asymmetric shock hits -/
  asymmetricShock : Bool
  /-- the shock is absorbed through this channel -/
  adjustsBy : Channel -> Bool

/-- An asymmetric shock is absorbed through some channel, and a channel is used only if it
    exists (no exchange rate in a union). -/
def Absorbs (a : Area) : Prop :=
  (a.asymmetricShock = true -> exists c, a.adjustsBy c = true) /\
  (a.adjustsBy .mobility = true -> a.mobility = true) /\
  (a.adjustsBy .transfers = true -> a.transfers = true) /\
  (a.adjustsBy .exchangeRate = true -> a.union = false)

/-- A0093 (VALID) E1's core step (E1 P1-P3, E5). Premises: `absorbs` (the shock is absorbed
    through some channel, and only through a channel that exists), `union`, `no_mobility` and
    `no_transfers` (both conceded by C1 P4), `four_channels` (exhaustiveness: no channel besides
    mobility, transfers, wages and the exchange rate takes the shock), `shock`. Then the
    asymmetric shock is absorbed through wages. -/
theorem e1_wages (a : Area) (absorbs : Absorbs a) (union : a.union = true)
    (no_mobility : a.mobility = false) (no_transfers : a.transfers = false)
    (four_channels : a.adjustsBy .other = false)
    (shock : a.asymmetricShock = true) : a.adjustsBy .wages = true := by
  cases absorbs.1 shock with
  | intro c hc =>
    cases c with
    | mobility => rw [absorbs.2.1 hc] at no_mobility; contradiction
    | transfers => rw [absorbs.2.2.1 hc] at no_transfers; contradiction
    | wages => exact hc
    | exchangeRate => rw [absorbs.2.2.2 hc] at union; contradiction
    | other => rw [four_channels] at hc; contradiction

/-- C1 P1 (strong reading, a two-part assumption stronger than the correlation C1 P1 states):
    trade integration makes cycles synchronized; with synchronized cycles no large asymmetric
    shock arises. -/
def Endogeneity (a : Area) : Prop :=
  (a.integrated = true -> a.synchronized = true) /\
  (a.synchronized = true -> a.asymmetricShock = false)

/-- A0093 (VALID) C1's reading: with endogeneity and with integration actually achieved
    (`integrated`), the union faces no asymmetric shock, and E1's conclusion loses its
    antecedent. -/
theorem c1_no_shock (a : Area) (endo : Endogeneity a) (integrated : a.integrated = true) :
    a.asymmetricShock = false :=
  endo.2 (endo.1 integrated)

/-- A union under C1's premise: integrated, synchronized, no shock, nothing to absorb. -/
def endogenousUnion : Area :=
  { union := true, mobility := false, transfers := false, integrated := true,
    synchronized := true, asymmetricShock := false, adjustsBy := fun _ => false }

/-- A0093 (INVALID without the shock) In a union with no mobility and no transfers, adjustment
    through wages does not follow when integration has synchronized the cycles: the premise
    that decides E1 is whether integration raises synchronization (E1 P4 against C1 P1). -/
theorem endogeneity_countermodel :
    Absorbs endogenousUnion /\ Endogeneity endogenousUnion /\
      endogenousUnion.union = true /\ endogenousUnion.mobility = false /\
      endogenousUnion.transfers = false /\
      Not (endogenousUnion.adjustsBy .wages = true) := by
  unfold Absorbs Endogeneity endogenousUnion
  refine And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))) (And.intro ?_ ?_)
  all_goals first | decide | (intro h; exact absurd h (by decide))

/-- C1's proposal as a model: a common shock absorber (transfers := true) takes the shock. -/
def completedUnion : Area :=
  { union := true, mobility := false, transfers := true, integrated := true,
    synchronized := false, asymmetricShock := true,
    adjustsBy := fun c => match c with
      | .transfers => true
      | _ => false }

/-- A0093 (CONSISTENT) A union with a shock absorber: the shock hits, it is absorbed, and not
    through wages. E1's conclusion needs "no transfers", which is a fact about the present
    design (C1 P4), not about every union. -/
theorem completed_union_model :
    Absorbs completedUnion /\ completedUnion.asymmetricShock = true /\
      Not (completedUnion.adjustsBy .wages = true) := by
  unfold Absorbs completedUnion
  refine And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))) ?_
  . intro _
    exact Exists.intro .transfers rfl
  all_goals first | decide | (intro h; exact absurd h (by decide))

theorem e1_wages_twin (a : Area) (absorbs : Absorbs a) (union : a.union = true)
    (no_mobility : a.mobility = false) (no_transfers : a.transfers = false)
    (four_channels : a.adjustsBy .other = false)
    (shock : a.asymmetricShock = true) : a.adjustsBy .wages = true := by
  cases absorbs.1 shock with
  | intro c hc =>
    cases c with
    | mobility => rw [absorbs.2.1 hc] at no_mobility; contradiction
    | transfers => rw [absorbs.2.2.1 hc] at no_transfers; contradiction
    | wages => exact hc
    | exchangeRate => rw [absorbs.2.2.2 hc] at union; contradiction
    | other => rw [four_channels] at hc; contradiction

-- CONTROL A0093.1 e1_wages: drop "no transfers" (C1 P4's concession)
theorem e1_wages_control (a : Area) (absorbs : Absorbs a) (union : a.union = true)
    (no_mobility : a.mobility = false)
    (four_channels : a.adjustsBy .other = false)
    (shock : a.asymmetricShock = true) : a.adjustsBy .wages = true := by
  cases absorbs.1 shock with
  | intro c hc =>
    cases c with
    | mobility => rw [absorbs.2.1 hc] at no_mobility; contradiction
    | transfers => contradiction
    | wages => exact hc
    | exchangeRate => rw [absorbs.2.2.2 hc] at union; contradiction
    | other => rw [four_channels] at hc; contradiction

-- CONTROL A0093.2 endogeneity_countermodel: its positive form (adjustment through wages)
theorem endogeneity_control : endogenousUnion.adjustsBy .wages = true := by
  unfold endogenousUnion
  decide

-- CONTROL A0093.3 e1_wages: drop "four_channels" (the exhaustiveness premise)
theorem e1_wages_exhaustiveness_control (a : Area) (absorbs : Absorbs a)
    (union : a.union = true)
    (no_mobility : a.mobility = false) (no_transfers : a.transfers = false)
    (shock : a.asymmetricShock = true) : a.adjustsBy .wages = true := by
  cases absorbs.1 shock with
  | intro c hc =>
    cases c with
    | mobility => rw [absorbs.2.1 hc] at no_mobility; contradiction
    | transfers => rw [absorbs.2.2.1 hc] at no_transfers; contradiction
    | wages => exact hc
    | exchangeRate => rw [absorbs.2.2.2 hc] at union; contradiction
    | other => contradiction

-- CONTROL A0093.4 c1_no_shock: drop "integrated" (integration actually achieved)
theorem c1_no_shock_control (a : Area) (endo : Endogeneity a) :
    a.asymmetricShock = false :=
  endo.2 (endo.1 rfl)

end Economics.Euro.OCA
