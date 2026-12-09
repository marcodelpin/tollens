/-
  Core - the quantifier shift.

  "Everything has a cause, so there is a cause of everything"; "each thing at some time does
  not exist, so at some time nothing exists". Both move from "for every x there is a y" to
  "there is a y for every x". The two statements differ only in the ORDER of the
  quantifiers, and the step is invalid: one countermodel with two things suffices
  (`shift_invalid`). The opposite direction is valid (`shift_valid`).

  When an argument needs the step, the verdict depends on the premises that would repair
  it, and those premises must be stated and named (see A0034, `tertia_step_valid`).

  Used by: Classics/Aquinas.lean (A0034, the step of the Tertia via; A0033, a first mover for
  each chain is not one first mover for all), Classics/Cogito.lean (A0054, a thinker for each
  thought is not one subject of all thoughts) and Classics/Contingency.lean (A0071, a mother for
  each man is not one mother of the human race).
-/

namespace Core.QuantifierShift

/-- Valid direction: if one y works for every x, every x has some y. -/
theorem shift_valid {A B : Type} (Q : A -> B -> Prop) (h : exists b, forall a, Q a b) :
    forall a, exists b, Q a b := by
  intro a
  cases h with
  | intro b hb => exact Exists.intro b (hb a)

/-- Invalid direction: "every x has some y" does not give "some y for every x".
    Countermodel: two things, each related only to itself. -/
theorem shift_invalid :
    Not (forall (Q : Bool -> Bool -> Prop),
      (forall a, exists b, Q a b) -> exists b, forall a, Q a b) := by
  intro h
  cases h (fun a b => a = b) (fun a => Exists.intro a rfl) with
  | intro b hb =>
    have ht : true = b := hb true
    have hf : false = b := hb false
    rw [<- hf] at ht
    exact Bool.noConfusion ht

end Core.QuantifierShift
