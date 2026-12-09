/-
  NEGATIVE CONTROL for A0092 (was X6) - E2 against C2: a private foreign-debt crisis

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed, or the
  positive form of a countermodel, or an added premise a model violates.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

theorem e2_private_twin (c : Changes) (public_flat : c.publicDebt <= 0)
    (bridge : NoForeignShift c) : PrivateIncrease c := by
  have h := bridge public_flat
  unfold PrivateIncrease foreign
  omega

-- CONTROL A0092.1 e2_private: drop the bridge (no shift of public debt to foreign holders)
theorem e2_private_control (c : Changes) (public_flat : c.publicDebt <= 0) :
    PrivateIncrease c := by
  unfold PrivateIncrease foreign
  omega

-- CONTROL A0092.2 joint_model: add a premise the model violates (public foreign debt rose)
theorem joint_model_control : 0 < spainModel.c.publicForeign := by
  unfold spainModel
  decide

end Economics.Euro.ForeignDebt
