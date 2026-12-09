/-
  A0086 (was K59) - The Cartesian reply to the private language argument
  Verdict: CONSISTENT: the Cartesian reply, a private rule without an independent check where seeming to follow is following (infallible first-person access, Descartes, Principles I, 9): the diary premise and "whatever seems correct is correct" hold, "a rule needs an independent check" and the PI 202 distinction fail; CONSISTENT: a private rule with a private check, rejecting the diary premise instead
  Interpretive caveat: Wittgenstein rarely writes premise-conclusion arguments; this is a reconstruction the secondary literature itself gives (the reading SEP "Private Language" Sec. 3.3 calls Orthodox, through Kenny), an interpretive choice, and other readings exist.
  Reading: a verdict says what follows from which premises; it does not say which premises to accept, or who is right.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Wittgenstein.lean of the repository (same statements, same proofs);
  the Core declarations they use are inlined from Proofs/Core/Sufficiency.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0086.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Core.Sufficiency

/-- `P` is sufficient for `Q`: whatever has `P` has `Q`. -/
def Sufficient {A : Type} (P Q : A -> Prop) : Prop := forall x, P x -> Q x

end Core.Sufficiency

namespace Classics.Wittgenstein

open Core.Sufficiency

/-! ### A0086 - The Cartesian reply

  One rule, private (the diary sign), one occasion. -/

/-- A0086 (CONSISTENT) The Cartesian reply: "I can infallibly avoid error if I confine my
    judgments to my immediate sensations" (SEP "Private Language", Sec. 2, on Descartes,
    Principles I, 9). A private rule with no independent check, where seeming to follow is
    following: `diary` and `whatever_seems` hold; `needs_check` and `distinction` fail, and
    the rule is a rule. The cogito pages (A0053) rest on the same first-person access. -/
theorem cartesian_model :
    let rule := fun (_ : Unit) => True
    let private_ := fun (_ : Unit) => True
    let check := fun (_ : Unit) => False
    let seems := fun (_ _ : Unit) => True
    let follows := fun (_ _ : Unit) => True
    (forall r, private_ r -> Not (check r)) /\
    (forall r, private_ r -> forall s, seems r s -> follows r s) /\
    private_ () /\ rule () :=
  And.intro (fun _ _ h => h) (And.intro (fun _ _ _ _ => trivial) (And.intro trivial trivial))

/-- A0086 (CONSISTENT) The other critics' route (Kenny, reported in SEP Sec. 3.3: "sought to show
    that checking is possible in the private case too"): a private rule with a check, for
    instance a second memory. `needs_check` holds, `diary` fails. PI 265 answers that such a
    check "must now actually call forth the correct memory" ("As if someone were to buy
    several copies of today's morning paper"); that answer is not formalized. -/
theorem private_check_model :
    let rule := fun (_ : Unit) => True
    let private_ := fun (_ : Unit) => True
    let check := fun (_ : Unit) => True
    Sufficient rule check /\ private_ () /\ rule () :=
  And.intro (fun _ _ => trivial) (And.intro trivial trivial)

end Classics.Wittgenstein

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Wittgenstein.cartesian_model
#print axioms Classics.Wittgenstein.private_check_model
