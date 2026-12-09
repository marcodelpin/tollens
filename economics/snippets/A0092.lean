/-
  A0092 (was X6) - E2 against C2: a private foreign-debt crisis
  Verdict: VALID as a contribution inequality (private change >= total foreign change) with the no-shift bridge, INVALID without it, CONSISTENT (joint model of both sides)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Economics/Euro.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean economics/snippets/A0092.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Economics.Euro.ForeignDebt

/-- Changes 2000-2007 in tenths of a point of GDP (600 = 60 points). -/
structure Changes where
  publicDebt : Int
  publicForeign : Int
  privateForeign : Int

/-- E2 P2 (DEFINITION): foreign debt is public foreign debt plus private foreign debt. -/
def foreign (c : Changes) : Int := c.publicForeign + c.privateForeign

/-- The bridge E2 leaves implicit (its own formalization note): while total public debt was
    flat or falling, the part of it held abroad did not grow. -/
def NoForeignShift (c : Changes) : Prop := c.publicDebt <= 0 -> c.publicForeign <= 0

/-- E2's conclusion, as a contribution inequality: the change in private foreign debt is at
    least the change in total foreign debt. It does not by itself say that foreign debt rose. -/
def PrivateIncrease (c : Changes) : Prop := c.privateForeign >= foreign c

/-- A0092 (VALID) E2 P1-P3 with the bridge. Premise `public_flat`: total public debt flat or
    falling (E2 P1, P3). Premise `bridge`: no shift of public debt to foreign holders. -/
theorem e2_private (c : Changes) (public_flat : c.publicDebt <= 0)
    (bridge : NoForeignShift c) : PrivateIncrease c := by
  have h := bridge public_flat
  unfold PrivateIncrease foreign
  omega

/-- Public debt flat, but foreigners buy 60 points of it (illustrative). -/
def shiftModel : Changes := { publicDebt := 0, publicForeign := 600, privateForeign := 0 }

/-- A0092 (INVALID without the bridge) Foreign debt up 60 points, public debt flat, and the
    increase is not private. -/
theorem shift_countermodel :
    foreign shiftModel = 600 /\ shiftModel.publicDebt <= 0 /\
      Not (PrivateIncrease shiftModel) := by
  unfold foreign PrivateIncrease shiftModel
  decide

/-- The joint claims of E2 and C2 on Spain. Spain's public debt from 62.4% to 36.3% of GDP
    (C2 P1, ECB): a change of -26.1 points. Foreign debt up about 60 points (E2 P1, Lane and
    Milesi-Ferretti, Greece, Portugal, Spain). Euro-area private debt up 27% (C2 P1, a
    different quantity, kept apart as `privateGrowth`). No source gives the split of foreign
    debt into public and private: that part of the model is illustrative. -/
structure Joint where
  c : Changes
  privateGrowth : Int

def spainModel : Joint :=
  { c := { publicDebt := 363 - 624, publicForeign := -100, privateForeign := 700 },
    privateGrowth := 27 }

/-- A0092 (CONSISTENT) The premises of both sides hold together, and both reach the same
    diagnosis: the increase in foreign debt was private. -/
theorem joint_model :
    spainModel.c.publicDebt = -261 /\ foreign spainModel.c = 600 /\
      0 < spainModel.privateGrowth /\ NoForeignShift spainModel.c /\
      PrivateIncrease spainModel.c := by
  unfold spainModel NoForeignShift PrivateIncrease foreign
  decide

end Economics.Euro.ForeignDebt

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Economics.Euro.ForeignDebt.e2_private
#print axioms Economics.Euro.ForeignDebt.shift_countermodel
#print axioms Economics.Euro.ForeignDebt.joint_model
