/-
  A0090 (was X4) - E11 against C11: the Marshall-Lerner condition
  Verdict: VALID to first order with supply prices fixed, with balanced initial trade, INVALID without it

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Economics/Euro.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean economics/snippets/A0090.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Economics.Euro.MarshallLerner

/-- First-order change of the trade balance, in domestic currency, times 10,000 (one factor
    100 from the elasticities in hundredths, one from dev in whole percent), after a
    devaluation of dev percent. Exports X0 (value) grow in volume by ex * dev / 100 at fixed
    domestic prices; imports M0 cost dev percent more in domestic currency and fall in volume
    by em * dev / 100. Elasticities ex, em in hundredths and in absolute value. The standard
    approximation (E11 P1): supply prices fixed (infinite supply elasticities), first order
    (the product of two small changes dropped). -/
def balanceChange (X0 M0 ex em dev : Int) : Int := X0 * ex * dev - M0 * (100 - em) * dev

/-- Algebra: with balanced initial trade the change is (X0 * dev) times (ex + em - 100). -/
theorem balanced_identity (X0 ex em dev : Int) :
    balanceChange X0 X0 ex em dev = (X0 * dev) * (ex + em - 100) := by
  unfold balanceChange
  grind

/-- A0090 (VALID) Marshall-Lerner. Premise `balanced`: trade is balanced before the devaluation
    (X0 = M0). Premises `hX`, `hdev`: positive trade and a devaluation. Then the balance
    improves exactly when the two elasticities sum to more than 1 (100 in hundredths). -/
theorem marshall_lerner (X0 M0 ex em dev : Int) (balanced : X0 = M0) (hX : 0 < X0)
    (hdev : 0 < dev) : 0 < balanceChange X0 M0 ex em dev <-> ex + em > 100 := by
  subst balanced
  rw [balanced_identity]
  have hp : 0 < X0 * dev := Int.mul_pos hX hdev
  constructor
  . intro h
    have h2 := Int.pos_of_mul_pos_right h hp
    omega
  . intro h
    exact Int.mul_pos hp (by omega)

/-- A0090, E11 P2 (Greece): an export elasticity of 1.1, whatever the import elasticity (at
    least 0), satisfies the condition; with balanced trade the devaluation improves the
    balance. -/
theorem e11_greece (X0 em dev : Int) (hX : 0 < X0) (hdev : 0 < dev) (hem : 0 <= em) :
    0 < balanceChange X0 X0 110 em dev :=
  (marshall_lerner X0 X0 110 em dev rfl hX hdev).mpr (by omega)

/-- A0090 (INVALID without balanced trade) The condition is not sufficient when trade starts in
    deficit (illustrative numbers): imports ten times exports, elasticities 0.6 and 0.5 (sum
    1.1), a 10% devaluation, and the balance worsens. -/
theorem unbalanced_countermodel :
    60 + 50 > 100 /\ Not (0 < balanceChange 1 10 60 50 10) := by
  unfold balanceChange
  decide

end Economics.Euro.MarshallLerner

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Economics.Euro.MarshallLerner.balanced_identity
#print axioms Economics.Euro.MarshallLerner.marshall_lerner
#print axioms Economics.Euro.MarshallLerner.e11_greece
#print axioms Economics.Euro.MarshallLerner.unbalanced_countermodel
