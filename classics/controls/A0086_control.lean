/-
  NEGATIVE CONTROL for A0086 (was K59) - The Cartesian reply to the private language argument

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): in the Cartesian model, "a rule needs an independent check" and the PI 202 distinction; in the private-check model, the diary premise; same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

theorem cartesian_model_twin :
    let rule := fun (_ : Unit) => True
    let private_ := fun (_ : Unit) => True
    let check := fun (_ : Unit) => False
    let seems := fun (_ _ : Unit) => True
    let follows := fun (_ _ : Unit) => True
    (forall r, private_ r -> Not (check r)) /\
    (forall r, private_ r -> forall s, seems r s -> follows r s) /\
    private_ () /\ rule () := by
  first | assumption | trivial | grind | solve_by_elim [cartesian_model] | (apply cartesian_model <;> assumption)

theorem private_check_model_twin :
    let rule := fun (_ : Unit) => True
    let private_ := fun (_ : Unit) => True
    let check := fun (_ : Unit) => True
    Sufficient rule check /\ private_ () /\ rule () := by
  first | assumption | trivial | grind | solve_by_elim [private_check_model] | (apply private_check_model <;> assumption)

-- CONTROL A0086.1 "a rule needs an independent check", in the model of cartesian_model
theorem needs_check_in_cartesian_model_control :
    let rule := fun (_ : Unit) => True
    let check := fun (_ : Unit) => False
    Sufficient rule check := by
  first | assumption | trivial | grind | solve_by_elim [cartesian_model] | (apply cartesian_model <;> assumption)

-- CONTROL A0086.2 the PI 202 distinction, in the model of cartesian_model
theorem distinction_in_cartesian_model_control :
    let rule := fun (_ : Unit) => True
    let seems := fun (_ _ : Unit) => True
    let follows := fun (_ _ : Unit) => True
    forall r, rule r -> exists s, seems r s /\ Not (follows r s) := by
  first | assumption | trivial | grind | solve_by_elim [cartesian_model] | (apply cartesian_model <;> assumption)

-- CONTROL A0086.3 the diary premise, in the model of private_check_model
theorem diary_in_private_check_model_control :
    let private_ := fun (_ : Unit) => True
    let check := fun (_ : Unit) => True
    forall r, private_ r -> Not (check r) := by
  first | assumption | trivial | grind | solve_by_elim [private_check_model] | (apply private_check_model <;> assumption)

end Classics.Wittgenstein
