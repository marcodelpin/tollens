/-
  NEGATIVE CONTROL for A0097 (was X11) - E16 against C20: Italy and the EU budget

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed, or the
  positive form of a countermodel, or an added premise a model violates.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Economics.Euro.Budget

/-- Italy and the EU budget, in tenths of a billion euro. `netExGrants`: cumulative net balance
    2000-2022, paid minus received, NGEU grants not counted (E16: 97 billion). `netWithGrants`:
    the same balance with the NGEU grants counted (E16: 64 billion). `grants`, `loans`: the
    recovery plan's allocation 2021-2026 (C20: 71.8 and 122.6 billion). -/
structure Flows where
  netExGrants : Int
  netWithGrants : Int
  grants : Int
  loans : Int

/-- E16 (EMPIRICAL, Commission data as cited by the blog) and C20 (EMPIRICAL, Commission
    country page as amended 2023-12-08), on one record. -/
def italy : Flows := { netExGrants := 970, netWithGrants := 640, grants := 718, loans := 1226 }

/-- C20's total: grants plus loans. -/
def allocation (f : Flows) : Int := f.grants + f.loans

/-- The counting rules (DEFINITION, the disputed part): whether the grants count as receipts
    (E16 counts them in its second figure and adds that they will be repaid through new own
    resources), and whether loans count as receipts (they are repaid). -/
def balance (countGrants countLoans : Bool) (f : Flows) : Int :=
  (if countGrants then f.netWithGrants else f.netExGrants) - (if countLoans then f.loans else 0)

/-- A net contributor: positive balance (paid minus received). -/
def NetContributor (b : Int) : Prop := 0 < b

/-- A0097 (computed) C20: 71.8 + 122.6 = 194.4 billion. -/
theorem c20_total : allocation italy = 1944 := by
  unfold allocation italy
  decide

/-- A0097 (CONSISTENT) Both sides' figures hold together: Italy is a net contributor under either
    grant rule while receiving a plan worth 194.4 billion. -/
theorem joint_model :
    NetContributor (balance false false italy) /\ NetContributor (balance true false italy) /\
      0 < allocation italy := by
  unfold NetContributor balance allocation italy
  decide

/-- A0097 (VALID) With loans counted as receipts, a net contributor exactly when the loans are
    smaller than the balance under the grant rule chosen. -/
theorem loans_rule (countGrants : Bool) (f : Flows) :
    NetContributor (balance countGrants true f) <->
      f.loans < (if countGrants then f.netWithGrants else f.netExGrants) := by
  unfold NetContributor balance
  cases countGrants <;> simp <;> omega

/-- A0097 (computed) The loan rule decides: counting the whole loan allocation as received (a
    reading that sets a 2021-2026 allocation against a 2000-2022 balance, shown only to expose
    the rule) turns the sign under both grant rules. -/
theorem counting_decides :
    NetContributor (balance true false italy) /\ Not (NetContributor (balance true true italy)) /\
      Not (NetContributor (balance false true italy)) := by
  unfold NetContributor balance italy
  decide

theorem counting_twin : NetContributor (balance true false italy) := by
  unfold NetContributor balance italy
  decide

-- CONTROL A0097.1 counting_decides: the positive form (net contributor with loans counted)
theorem counting_control : NetContributor (balance true true italy) := by
  unfold NetContributor balance italy
  decide

-- CONTROL A0097.2 the sign does not depend on the loan rule
theorem rule_free_control (countLoans : Bool) :
    NetContributor (balance true countLoans italy) := by
  unfold NetContributor balance italy
  cases countLoans <;> decide

end Economics.Euro.Budget
