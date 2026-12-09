/-
  NEGATIVE CONTROL for A0090 (was X4) - E11 against C11: the Marshall-Lerner condition

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed, or the
  positive form of a countermodel, or an added premise a model violates.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

theorem marshall_lerner_twin (X0 M0 ex em dev : Int) (balanced : X0 = M0) (hX : 0 < X0)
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

-- CONTROL A0090.1 marshall_lerner: drop balanced initial trade (X0 = M0)
theorem marshall_lerner_control (X0 M0 ex em dev : Int) (hX : 0 < X0)
    (hdev : 0 < dev) : 0 < balanceChange X0 M0 ex em dev <-> ex + em > 100 := by
  rw [balanced_identity]
  have hp : 0 < X0 * dev := Int.mul_pos hX hdev
  constructor
  . intro h
    have h2 := Int.pos_of_mul_pos_right h hp
    omega
  . intro h
    exact Int.mul_pos hp (by omega)

-- CONTROL A0090.2 unbalanced_countermodel: its positive form (the balance improves)
theorem unbalanced_control : 0 < balanceChange 1 10 60 50 10 := by
  unfold balanceChange
  decide

end Economics.Euro.MarshallLerner
