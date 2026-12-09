/-
  NEGATIVE CONTROL for A0037 (was K10) - Constant's objection: the murderer at the door, and Kant's reply (1797)

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the inconsistency with one premise removed (never_lie; protect; truth_betrays),
  each has a model in the file (Constant; Kant 1797; Kant 8:427), same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Classics.Kant

/-! ### A0037 - Constant's objection: the murderer at the door

  Constant (1797, quoted by Kant, AA 8:425): taken unconditionally, the duty to tell the
  truth would make society impossible; a German philosopher holds that lying to a murderer
  who asks whether our friend has taken refuge in our house would be a crime. The case:
  the answer cannot be avoided (Kant restricts the question to statements "one cannot
  avoid", 8:426); `Answer` is the type of possible answers, `is_lie a` "answer a is a lie",
  `safe a` "after answer a the friend is safe". -/

/-- A0037 (INCONSISTENT) Three claims about the chosen answer `a` cannot hold together:
    "never lie" (perfect duty: `a` is not a lie), "protect the innocent" (after `a` the
    friend is safe), and the case premise "the truth betrays" (any answer that is not a lie
    leaves the friend unsafe). Each premise is decisive: dropping any one leaves a CONSISTENT
    set (the three models below). Neutral: the verdict names the trade-off, not a winner. -/
theorem murderer_case_inconsistent {Answer : Type} (is_lie safe : Answer -> Prop)
    (truth_betrays : forall a, Not (is_lie a) -> Not (safe a))
    (a : Answer) (never_lie : Not (is_lie a)) (protect : safe a) : False :=
  truth_betrays a never_lie protect

/-- Kant's reply (1797) KEEPS "never lie": truthfulness in unavoidable statements is "a formal
    duty of man to everyone, however great the disadvantage to him or to another" (8:426).
    Model (CONSISTENT): two answers, `true` the lie, `false` the truth; only the lie saves
    the friend; the truthful answer is chosen. "Never lie" and "the truth betrays" hold;
    "protect" does not: it is the premise this reply gives up as a duty that could override
    truthfulness. -/
theorem kant_1797_model :
    (forall a : Bool, Not (a = true) -> Not ((fun (b : Bool) => b = true) a)) /\
    Not (false = true) /\ Not ((fun (b : Bool) => b = true) false) :=
  And.intro (fun _ h => h) (And.intro Bool.noConfusion Bool.noConfusion)

/-- Constant DROPS "never lie" as unconditional: "to tell the truth is a duty, but only
    towards one who has a right to the truth", and no one has a right to a truth that harms
    others (8:425). Model (CONSISTENT): the lie is chosen; the restricted duty holds because
    the murderer has no right to the truth (`has_right` false); "protect" and "the truth
    betrays" hold; "never lie", unrestricted, fails. Singh (Sec. 4.2, Fig. 3), following
    Korsgaard, also derives "lying to the murderer is permissible", by another route: under
    the Formula of Universal Law with the maxim described as lying to a liar. -/
theorem constant_model :
    (forall a : Bool, Not (a = true) -> Not ((fun (b : Bool) => b = true) a)) /\
    (False -> Not (true = true)) /\ (fun (b : Bool) => b = true) true /\ true = true :=
  And.intro (fun _ h => h) (And.intro (fun h => False.elim h) (And.intro rfl rfl))

/-- Kant's second line (8:427): the case premise itself is uncertain; the friend may have gone
    out unnoticed, and a lie may send the murderer to meet him. Model (CONSISTENT): the truth
    is told and the friend is safe; "never lie" and "protect" hold; "the truth betrays"
    fails. This questions the case, not a duty. -/
theorem kant_uncertainty_model :
    Not (false = true) /\ (fun (_ : Bool) => True) false /\
    Not (forall a : Bool, Not (a = true) -> Not ((fun (_ : Bool) => True) a)) := by
  refine And.intro Bool.noConfusion (And.intro trivial ?_)
  intro h
  exact h false Bool.noConfusion trivial

theorem murderer_case_inconsistent_twin {Answer : Type} (is_lie safe : Answer -> Prop)
    (truth_betrays : forall a, Not (is_lie a) -> Not (safe a))
    (a : Answer) (never_lie : Not (is_lie a)) (protect : safe a) : False := by
  first | assumption | trivial | grind | solve_by_elim [murderer_case_inconsistent] | (apply murderer_case_inconsistent <;> assumption)

-- CONTROL A0037.1 murderer_case_inconsistent: drop "never_lie" (Constant's position, constant_model is a model)
theorem murderer_control_never_lie {Answer : Type} (is_lie safe : Answer -> Prop)
    (truth_betrays : forall a, Not (is_lie a) -> Not (safe a))
    (a : Answer) (protect : safe a) : False := by
  first | assumption | trivial | grind | solve_by_elim [murderer_case_inconsistent] | (apply murderer_case_inconsistent <;> assumption)

-- CONTROL A0037.2 murderer_case_inconsistent: drop "protect" (Kant's 1797 reply, kant_1797_model is a model)
theorem murderer_control_protect {Answer : Type} (is_lie safe : Answer -> Prop)
    (truth_betrays : forall a, Not (is_lie a) -> Not (safe a))
    (a : Answer) (never_lie : Not (is_lie a)) : False := by
  first | assumption | trivial | grind | solve_by_elim [murderer_case_inconsistent] | (apply murderer_case_inconsistent <;> assumption)

-- CONTROL A0037.3 murderer_case_inconsistent: drop "truth_betrays" (Kant 8:427, kant_uncertainty_model is a model)
theorem murderer_control_truth_betrays {Answer : Type} (is_lie safe : Answer -> Prop)
    (a : Answer) (never_lie : Not (is_lie a)) (protect : safe a) : False := by
  first | assumption | trivial | grind | solve_by_elim [murderer_case_inconsistent] | (apply murderer_case_inconsistent <;> assumption)

end Classics.Kant
