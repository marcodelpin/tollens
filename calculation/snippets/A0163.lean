/-
  A0163 - Taylor and Lange: finding the right valuation by trial and error
  Verdict: VALID (no surplus and no deficit: the valuation is right); INVALID (if a low valuation gives no sign); VALID (some trial reaches a right valuation that stays still); INVALID (without that condition: a value that rises by one step at each trial may never be reached)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Calculation/Debate.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean calculation/snippets/A0163.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Calculation.Debate

-- KC4_stop_at_the_right_value (VALID). One line per hypothesis, what it means; valuations are whole numbers of a small unit:
--   tooHigh [Taylor's premise]: a valuation above the right one leaves a surplus of the factor (Taylor 1929, page 53 of the reprint, F0198)
--   tooLow [Taylor's premise]: a valuation below the right one leaves a deficit (page 53, F0198)
--   neither [fact, stipulated]: at the end of the period there is neither a surplus nor a deficit (Taylor 1929, page 54, F0198: "until neither a surplus nor a deficit appeared")
/-- A0163 (VALID) Taylor: when neither a surplus nor a deficit appears, the valuation is the right one. -/
theorem KC4_stop_at_the_right_value (value right : Int) (Surplus Deficit : Prop)
    (tooHigh : right < value -> Surplus)
    (tooLow : value < right -> Deficit)
    (neither : Not Surplus /\ Not Deficit) :
    value = right := by
  have tooLow : value < right -> Deficit := by assumption
  exact Int.le_antisymm (Int.not_lt.mp (fun h => neither.1 (tooHigh h)))
    (Int.not_lt.mp (fun h => neither.2 (tooLow h)))

/-- A0163 (INVALID) The same without `tooLow`: a valuation too low, and no sign of it. -/
theorem KC4_no_sign_countermodel :
    exists (value right : Int) (Surplus Deficit : Prop),
      (right < value -> Surplus) /\ (Not Surplus /\ Not Deficit) /\ Not (value = right) :=
  Exists.intro 0 (Exists.intro 1 (Exists.intro False (Exists.intro False
    (And.intro (fun h => absurd h (by decide)) (And.intro (And.intro (fun h => h) (fun h => h)) (by decide))))))

-- KC4_trials_arrive (VALID). One line per hypothesis, what it means; n counts the trials:
--   tooHigh [Taylor's premise]: at every trial a valuation above the right one leaves a surplus (Taylor 1929, page 53, F0198)
--   tooLow [Taylor's premise]: at every trial a valuation below the right one leaves a deficit (page 53, F0198)
--   lower [Taylor's premise]: after a surplus the valuation is lowered (page 54, F0198; Lange 1938, page 86, F0197); by one unit: RECONSTRUCTED
--   raise [Taylor's premise]: after a deficit the valuation is raised (page 54, F0198; Lange 1938, page 86, F0197); by one unit: RECONSTRUCTED
--   still [definition]: RECONSTRUCTED: the right valuation stays the same from one trial to the next (neither Taylor 1929, F0198, nor Lange 1938, F0197, states it)
/-- A0163 (VALID) Taylor and Lange: if the right valuation stays where it is, some trial reaches it. The theorem
    does not say who makes the corrections, a board or buyers and sellers. -/
theorem KC4_trials_arrive (value right : Nat -> Int) (Surplus Deficit : Nat -> Prop)
    (tooHigh : forall n, right n < value n -> Surplus n)
    (tooLow : forall n, value n < right n -> Deficit n)
    (lower : forall n, Surplus n -> value (n + 1) = value n - 1)
    (raise : forall n, Deficit n -> value (n + 1) = value n + 1)
    (still : forall n, right (n + 1) = right n) :
    exists n, value n = right n := by
  have still : forall n, right (n + 1) = right n := by assumption
  have reach : forall (k n : Nat), (value n - right n).natAbs = k -> exists m, value m = right m := by
    intro k
    induction k with
    | zero => intro n h; exact Exists.intro n (by omega)
    | succ k ih =>
      intro n h
      have s := still n
      cases Int.lt_or_le (right n) (value n) with
      | inl high =>
        have c := lower n (tooHigh n high)
        exact ih (n + 1) (by omega)
      | inr low =>
        have c := raise n (tooLow n (by omega))
        exact ih (n + 1) (by omega)
  exact reach _ 0 rfl

/-- A0163 (CONSISTENT) Witness: the premises of KC4_trials_arrive hold together, the first valuation being one
    unit too low; at the second trial there is neither surplus nor deficit, so that those of
    KC4_stop_at_the_right_value hold there too. -/
theorem KC4_trials_model :
    exists (value right : Nat -> Int) (Surplus Deficit : Nat -> Prop),
      (forall n, right n < value n -> Surplus n) /\ (forall n, value n < right n -> Deficit n) /\
      (forall n, Surplus n -> value (n + 1) = value n - 1) /\
      (forall n, Deficit n -> value (n + 1) = value n + 1) /\
      (forall n, right (n + 1) = right n) /\
      value 0 < right 0 /\ (Not (Surplus 1) /\ Not (Deficit 1)) := by
  refine Exists.intro (fun n => if n = 0 then 0 else 1) (Exists.intro (fun _ => 1)
    (Exists.intro (fun _ => False) (Exists.intro (fun n => n = 0) ?_)))
  refine And.intro ?_ (And.intro ?_ (And.intro (fun _ h => h.elim) (And.intro ?_
    (And.intro (fun _ => rfl) (And.intro (by decide) (And.intro (fun h => h) (by decide)))))))
  . intro n h; dsimp only at h; split at h <;> omega
  . intro n h; dsimp only at h; split at h <;> omega
  . intro n h; subst h; rfl

/-- A0163 (INVALID) The same without `still`: the right valuation rises by one unit at each trial. Every
    deficit shows, every correction is made, and no trial reaches the right valuation; the valuation is
    always one unit below it. -/
theorem KC4_moving_target_countermodel :
    exists (value right : Nat -> Int) (Surplus Deficit : Nat -> Prop),
      (forall n, right n < value n -> Surplus n) /\ (forall n, value n < right n -> Deficit n) /\
      (forall n, Surplus n -> value (n + 1) = value n - 1) /\
      (forall n, Deficit n -> value (n + 1) = value n + 1) /\
      (forall n, right n = value n + 1) /\ Not (exists n, value n = right n) := by
  refine Exists.intro (fun n => Int.ofNat n) (Exists.intro (fun n => Int.ofNat n + 1)
    (Exists.intro (fun _ => False) (Exists.intro (fun _ => True) ?_)))
  refine And.intro ?_ (And.intro (fun _ _ => trivial) (And.intro (fun _ h => h.elim)
    (And.intro (fun _ _ => rfl) (And.intro (fun _ => rfl) ?_))))
  . intro n h; dsimp only at h; omega
  . intro h; exact h.elim (fun n e => by dsimp only at e; omega)

end Calculation.Debate

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Calculation.Debate.KC4_stop_at_the_right_value
#print axioms Calculation.Debate.KC4_no_sign_countermodel
#print axioms Calculation.Debate.KC4_trials_arrive
#print axioms Calculation.Debate.KC4_trials_model
#print axioms Calculation.Debate.KC4_moving_target_countermodel
