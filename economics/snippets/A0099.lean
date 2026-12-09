/-
  A0099 (was X13) - E18 against C19: the euro's international role
  Verdict: CONSISTENT (trading rank and reserve share); INVALID: the rank does not decide the
  reserve share; INVALID: more independence need not give more sovereignty

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Economics/Euro.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean economics/snippets/A0099.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Economics.Euro.Reserves

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Economics.Euro.Reserves.joint_model
#print axioms Economics.Euro.Reserves.independence_not_sovereignty
