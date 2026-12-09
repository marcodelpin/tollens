/-
  NEGATIVE CONTROL for A0099 (was X13) - E18 against C19: the euro's international role

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed, or the
  positive form of a countermodel, or an added premise a model violates.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Economics.Euro.Reserves

/-- Shares in tenths of a percent (illustrative: C19 gives a rank, E18 a direction).
    Trading: the dollar, the euro, the largest other currency. Reserves: the euro's share of
    official reserves in 2009 and in 2016. -/
structure Shares where
  usdTrading : Int
  eurTrading : Int
  otherTrading : Int
  eurReserves2009 : Int
  eurReserves2016 : Int

/-- C19 (EMPIRICAL, Draghi 2019): the euro is the second most traded currency. -/
def SecondMostTraded (s : Shares) : Prop := s.usdTrading > s.eurTrading /\ s.eurTrading > s.otherTrading

/-- E18 (EMPIRICAL, IMF COFER as cited by the blog): the euro's reserve share fell 2009-2016. -/
def ReserveShareFell (s : Shares) : Prop := s.eurReserves2016 < s.eurReserves2009

def falling : Shares :=
  { usdTrading := 880, eurTrading := 320, otherTrading := 220, eurReserves2009 := 280,
    eurReserves2016 := 190 }

def steady : Shares :=
  { usdTrading := 880, eurTrading := 320, otherTrading := 220, eurReserves2009 := 280,
    eurReserves2016 := 280 }

/-- A0099 (CONSISTENT) Both data hold together; and (INVALID either way) the trading rank does
    not decide the reserve share: with the same rank, the share falls in one model and not in
    the other. -/
theorem joint_model :
    SecondMostTraded falling /\ ReserveShareFell falling /\
      SecondMostTraded steady /\ Not (ReserveShareFell steady) := by
  unfold SecondMostTraded ReserveShareFell falling steady
  decide

/-- C19 P2, two notions (THEORETICAL, Draghi 2019): policy independence (formal control of the
    instruments) and sovereignty (control of outcomes), on an ordinal scale. -/
structure Choice where
  independence : Int
  sovereignty : Int

/-- An illustrative pair: outside the union more independence, less control of outcomes. -/
def inside : Choice := { independence := 0, sovereignty := 1 }
def outside : Choice := { independence := 1, sovereignty := 0 }

/-- The inference C19 P2 denies: more independence gives more sovereignty. -/
def IndependenceGivesSovereignty (xs : List Choice) : Prop :=
  forall x y, List.Mem x xs -> List.Mem y xs ->
    x.independence > y.independence -> x.sovereignty > y.sovereignty

/-- A0099 (INVALID) C19 P2's "not necessarily": one model refutes the inference. Whether exit
    would in fact lower control of outcomes is the empirical premise, not decided here. -/
theorem independence_not_sovereignty : Not (IndependenceGivesSovereignty [inside, outside]) := by
  intro h
  have h1 := h outside inside (List.Mem.tail _ (List.Mem.head _)) (List.Mem.head _) (by decide)
  unfold outside inside at h1
  contradiction

theorem joint_model_twin : SecondMostTraded falling /\ ReserveShareFell falling := by
  unfold SecondMostTraded ReserveShareFell falling
  decide

-- CONTROL A0099.1 joint_model: add a premise the model violates (the reserve share did not fall)
theorem joint_model_control : Not (ReserveShareFell falling) := by
  unfold ReserveShareFell falling
  decide

-- CONTROL A0099.2 the trading rank decides the reserve share
theorem rank_decides_control (s : Shares) (h : SecondMostTraded s) : ReserveShareFell s := by
  unfold SecondMostTraded ReserveShareFell at *
  omega

-- CONTROL A0099.3 independence_not_sovereignty: the positive form
theorem independence_control : IndependenceGivesSovereignty [inside, outside] := by
  intro x y hx hy hlt
  cases hx with
  | head =>
    cases hy with
    | head => exact absurd hlt (by decide)
    | tail _ h2 => cases h2 with
      | head => exact absurd hlt (by decide)
      | tail _ h3 => cases h3
  | tail _ h1 =>
    cases h1 with
    | head =>
      cases hy with
      | head => decide
      | tail _ h2 => cases h2 with
        | head => exact absurd hlt (by decide)
        | tail _ h3 => cases h3
    | tail _ h3 => cases h3

end Economics.Euro.Reserves
