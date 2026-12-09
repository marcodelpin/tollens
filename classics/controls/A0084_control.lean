/-
  NEGATIVE CONTROL for A0084 (was K57) - Replies to Kripke's sceptic: meaning as a primitive fact, dispositions

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): reduction to the record, in the model of primitive_meaning_model; the sceptical conclusion, in the model of dispositional_model; same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Classics.Wittgenstein

/-! ### A0083 - Kripke's sceptic: plus and quus

  A function on numbers is `Nat -> Nat -> Nat`. A record of past use is a finite list of
  computations `(x, y, z)`: asked "x + y", the answer was z. `Fits f r`: f gives every answer
  of r. `means f`: by "plus" the speaker means f. -/

/-! ### A0084 - Replies to the sceptic

  The record is Kripke's: only small numbers, here the single computation 2 + 3 = 5. -/

/-- Kripke's quus: "x quus y = x + y, if x, y < 57; = 5 otherwise" (1982, p. 9). -/
def quus (x y : Nat) : Nat := if x < 57 /\ y < 57 then x + y else 5

/-- f gives every answer of the record. -/
def Fits (f : Nat -> Nat -> Nat) : List (Prod Nat (Prod Nat Nat)) -> Prop
  | [] => True
  | (x, y, z) :: rest => f x y = z /\ Fits f rest

/-- A0084 (CONSISTENT) Meaning as a fact of its own, not reduced to the record ("a state even
    more sui generis", which Kripke considers and finds "desperate", p. 51): the speaker
    means plus, fidelity and uniqueness hold, quus fits the record and is not meant. What
    fails is `reduction`. -/
theorem primitive_meaning_model :
    let means := fun (f : Nat -> Nat -> Nat) => forall x y, f x y = x + y
    (forall f, means f -> Fits f [(2, 3, 5)]) /\
    (forall f g, means f -> means g -> forall x y, f x y = g x y) /\
    means (fun x y => x + y) /\ Fits quus [(2, 3, 5)] /\ Not (means quus) :=
  And.intro (fun _ hf => And.intro (hf 2 3) trivial)
    (And.intro (fun _ _ hf hg x y => (hf x y).trans (hg x y).symm)
      (And.intro (fun _ _ => rfl) (And.intro (And.intro rfl trivial)
        (fun h => absurd (h 68 57) (by decide)))))

/-- A0084 (CONSISTENT) The dispositional reply (pp. 22-26): meaning reduces to a disposition
    that answers every query, here the total disposition `x + y`. Reduction to the
    disposition, fidelity and uniqueness hold and plus is meant. Kripke's answer, "not only my
    actual performance, but also the totality of my dispositions, is finite" (p. 26), turns
    the disposition back into a finite record, and A0083 applies again. -/
theorem dispositional_model :
    let means := fun (f : Nat -> Nat -> Nat) => forall x y, f x y = x + y
    (forall f g, means f -> (forall x y, g x y = x + y) -> means g) /\
    (forall f, means f -> Fits f [(2, 3, 5)]) /\
    (forall f g, means f -> means g -> forall x y, f x y = g x y) /\
    means (fun x y => x + y) :=
  And.intro (fun _ _ _ hg => hg)
    (And.intro (fun _ hf => And.intro (hf 2 3) trivial)
      (And.intro (fun _ _ hf hg x y => (hf x y).trans (hg x y).symm) (fun _ _ => rfl)))

theorem primitive_meaning_model_twin :
    let means := fun (f : Nat -> Nat -> Nat) => forall x y, f x y = x + y
    (forall f, means f -> Fits f [(2, 3, 5)]) /\
    (forall f g, means f -> means g -> forall x y, f x y = g x y) /\
    means (fun x y => x + y) /\ Fits quus [(2, 3, 5)] /\ Not (means quus) := by
  first | assumption | trivial | grind | solve_by_elim [primitive_meaning_model] | (apply primitive_meaning_model <;> assumption)

theorem dispositional_model_twin :
    let means := fun (f : Nat -> Nat -> Nat) => forall x y, f x y = x + y
    (forall f g, means f -> (forall x y, g x y = x + y) -> means g) /\
    (forall f, means f -> Fits f [(2, 3, 5)]) /\
    (forall f g, means f -> means g -> forall x y, f x y = g x y) /\
    means (fun x y => x + y) := by
  first | assumption | trivial | grind | solve_by_elim [dispositional_model] | (apply dispositional_model <;> assumption)

-- CONTROL A0084.1 reduction to the record, in the model of primitive_meaning_model (quus fits and is not meant)
theorem reduction_in_primitive_model_control :
    let means := fun (f : Nat -> Nat -> Nat) => forall x y, f x y = x + y
    forall f g, means f -> Fits g [(2, 3, 5)] -> means g := by
  first | assumption | trivial | grind | solve_by_elim [primitive_meaning_model] | (apply primitive_meaning_model <;> assumption)

-- CONTROL A0084.2 the sceptical conclusion, in the model of dispositional_model (plus is meant)
theorem sceptical_in_dispositional_model_control :
    let means := fun (f : Nat -> Nat -> Nat) => forall x y, f x y = x + y
    Not (means (fun x y => x + y)) := by
  first | assumption | trivial | grind | solve_by_elim [dispositional_model] | (apply dispositional_model <;> assumption)

end Classics.Wittgenstein
