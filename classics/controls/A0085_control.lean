/-
  NEGATIVE CONTROL for A0085 (was K58) - The private language argument (PI 243-315), Orthodox reading

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): private_language_argument without "needs_check" (cartesian_model, A0086) and without "diary" (private_check_model, A0086); pi202_no_private_rule without "distinction" and without "whatever_seems"; same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

theorem private_language_argument_twin {R : Type} (rule private_ check : R -> Prop)
    (needs_check : Sufficient rule check)
    (diary : forall r, private_ r -> Not (check r)) :
    forall r, private_ r -> Not (rule r) := by
  first | assumption | trivial | grind | solve_by_elim [private_language_argument] | (apply private_language_argument <;> assumption)

theorem pi202_no_private_rule_twin {R S : Type} (rule private_ : R -> Prop)
    (seems follows : R -> S -> Prop)
    (distinction : forall r, rule r -> exists s, seems r s /\ Not (follows r s))
    (whatever_seems : forall r, private_ r -> forall s, seems r s -> follows r s) :
    forall r, private_ r -> Not (rule r) := by
  first | assumption | trivial | grind | solve_by_elim [pi202_no_private_rule] | (apply pi202_no_private_rule <;> assumption)

-- CONTROL A0085.1 private_language_argument: drop premise "needs_check" (cartesian_model, A0086, is a model)
theorem needs_check_control {R : Type} (rule private_ check : R -> Prop)
    (diary : forall r, private_ r -> Not (check r)) :
    forall r, private_ r -> Not (rule r) := by
  first | assumption | trivial | grind | solve_by_elim [private_language_argument] | (apply private_language_argument <;> assumption)

-- CONTROL A0085.2 private_language_argument: drop premise "diary" (private_check_model, A0086, is a model)
theorem diary_control {R : Type} (rule private_ check : R -> Prop)
    (needs_check : Sufficient rule check) :
    forall r, private_ r -> Not (rule r) := by
  first | assumption | trivial | grind | solve_by_elim [private_language_argument] | (apply private_language_argument <;> assumption)

-- CONTROL A0085.3 pi202_no_private_rule: drop premise "distinction" (cartesian_model, A0086)
theorem distinction_control {R S : Type} (rule private_ : R -> Prop)
    (seems follows : R -> S -> Prop)
    (whatever_seems : forall r, private_ r -> forall s, seems r s -> follows r s) :
    forall r, private_ r -> Not (rule r) := by
  first | assumption | trivial | grind | solve_by_elim [pi202_no_private_rule] | (apply pi202_no_private_rule <;> assumption)

-- CONTROL A0085.4 pi202_no_private_rule: drop premise "whatever_seems" (a gap in the private case too)
theorem whatever_seems_control {R S : Type} (rule private_ : R -> Prop)
    (seems follows : R -> S -> Prop)
    (distinction : forall r, rule r -> exists s, seems r s /\ Not (follows r s)) :
    forall r, private_ r -> Not (rule r) := by
  first | assumption | trivial | grind | solve_by_elim [pi202_no_private_rule] | (apply pi202_no_private_rule <;> assumption)

end Classics.Wittgenstein
