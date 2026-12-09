/-
  A0085 (was K58) - The private language argument (PI 243-315), Orthodox reading
  Verdict: VALID: "a rule needs a possible check independent of the impression of following it" (PI 265) and "a private sensation diary offers none" (PI 258) give "no private rule"; VALID: the same with PI 202, "to think one is following a rule is not to follow a rule" and "whatever is going to seem correct to me is correct"
  Interpretive caveat: Wittgenstein rarely writes premise-conclusion arguments; this is a reconstruction the secondary literature itself gives (the reading SEP "Private Language" Sec. 3.3 calls Orthodox, through Kenny), an interpretive choice, and other readings exist.
  Reading: a verdict says what follows from which premises; it does not say which premises to accept, or who is right.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Wittgenstein.lean of the repository (same statements, same proofs);
  the Core declarations they use are inlined from Proofs/Core/Sufficiency.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0085.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Core.Sufficiency

/-- `P` is sufficient for `Q`: whatever has `P` has `Q`. -/
def Sufficient {A : Type} (P Q : A -> Prop) : Prop := forall x, P x -> Q x

end Core.Sufficiency

namespace Classics.Wittgenstein

open Core.Sufficiency

/-! ### A0085 - The private language argument, Orthodox reading

  `R`: candidate rules for the use of a sign; `private_ r`: r governs a sign for "what only the
  speaker can know - to his immediate private sensations" (PI 243); `check r`: there is a way
  to check one's following of r that is independent of the impression of following it;
  `S`: occasions of use; `seems r s`: on s it seems to the speaker that she follows r;
  `follows r s`: she does. -/

/-- A0085 (VALID) The argument with the criterion of correctness. `needs_check`: a rule needs a
    possible check independent of the impression of following it ("justification consists in
    appealing to an independent authority", PI 265); `diary`: a private sensation diary offers
    none ("in the present case, I have no criterion of correctness", PI 258). Then no private
    rule. Core `Sufficient`. -/
theorem private_language_argument {R : Type} (rule private_ check : R -> Prop)
    (needs_check : Sufficient rule check)
    (diary : forall r, private_ r -> Not (check r)) :
    forall r, private_ r -> Not (rule r) :=
  fun r hp hr => diary r hp (needs_check r hr)

/-- A0085 (VALID) The same with PI 202. `distinction`: for a rule there can be an occasion on
    which it seems to one that one follows it and one does not ("to think one is following a
    rule is not to follow a rule"); `whatever_seems`: in the private case "whatever is going
    to seem correct to me is correct" (PI 258). Then no private rule: "otherwise, thinking
    one was following a rule would be the same thing as following it" (PI 202). -/
theorem pi202_no_private_rule {R S : Type} (rule private_ : R -> Prop)
    (seems follows : R -> S -> Prop)
    (distinction : forall r, rule r -> exists s, seems r s /\ Not (follows r s))
    (whatever_seems : forall r, private_ r -> forall s, seems r s -> follows r s) :
    forall r, private_ r -> Not (rule r) := by
  intro r hp hr
  cases distinction r hr with
  | intro s hs => exact hs.2 (whatever_seems r hp s hs.1)

end Classics.Wittgenstein

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Wittgenstein.private_language_argument
#print axioms Classics.Wittgenstein.pi202_no_private_rule
