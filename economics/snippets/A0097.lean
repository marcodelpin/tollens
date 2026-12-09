/-
  A0097 (was X11) - E16 against C20: Italy and the EU budget
  Verdict: CONSISTENT (both sides' figures); VALID the loan rule; computed, as a hypothetical accounting exercise over different periods: the counting rule
  for loans decides the sign, the rule for grants does not

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Economics/Euro.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean economics/snippets/A0097.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Economics.Euro.Budget

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Economics.Euro.Budget.c20_total
#print axioms Economics.Euro.Budget.joint_model
#print axioms Economics.Euro.Budget.loans_rule
#print axioms Economics.Euro.Budget.counting_decides
