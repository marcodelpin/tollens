/-
  A0084 (was K57) - Replies to Kripke's sceptic: meaning as a primitive fact, dispositions
  Verdict: CONSISTENT: meaning as a fact of its own, not reduced to the record: fidelity and uniqueness hold, quus fits the record and is not meant, plus is meant; only reduction fails; CONSISTENT: the dispositional reply, meaning reduced to a total disposition; Kripke's answer, that dispositions are finite too, returns it to A0083
  Interpretive caveat: Wittgenstein rarely writes premise-conclusion arguments; this is a reconstruction the secondary literature itself gives (Kripke 1982, whose attribution to Wittgenstein is disputed), an interpretive choice, and other readings exist.
  Reading: a verdict says what follows from which premises; it does not say which premises to accept, or who is right.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Wittgenstein.lean of the repository (same statements, same proofs);
  they use no definition from Proofs/Core/.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0084.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Classics.Wittgenstein

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Wittgenstein.primitive_meaning_model
#print axioms Classics.Wittgenstein.dispositional_model
