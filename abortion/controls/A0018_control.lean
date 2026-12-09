/-
  NEGATIVE CONTROL for A0018 (was C13) - Relativism: right and wrong = what the local law says

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Arbitrariness

/-- Q8 (CONSISTENT, model) Relativism escapes Q7 by letting wrongness depend on the
    country: theft wrong here, not wrong there. So "theft is wrong whatever the law
    says" needs the premise that morality does NOT change at a border; logic alone
    cannot force it. -/
structure Relativism (Country : Type) where
  here : Country
  there : Country
  TheftIsWrongIn : Country -> Prop
  LawForbidsTheft : Country -> Prop
  lawDefinesWrong : forall c, TheftIsWrongIn c <-> LawForbidsTheft c
  forbiddenHere : LawForbidsTheft here
  allowedThere : Not (LawForbidsTheft there)

def Q8_relativism_model : Relativism Bool where
  here := true
  there := false
  TheftIsWrongIn := fun c => c = true
  LawForbidsTheft := fun c => c = true
  lawDefinesWrong := fun _ => Iff.rfl
  forbiddenHere := rfl
  allowedThere := by intro h; cases h

-- CONTROL C13.1 Q8_relativism_model: add a premise the model violates (theftWrongThere)
structure RelativismPlus (Country : Type) extends Relativism Country where
  theftWrongThere : TheftIsWrongIn there

def Q8_relativism_model_control : RelativismPlus Bool :=
  { Q8_relativism_model with theftWrongThere := by first | assumption | trivial | simp }

end Phase2Arbitrariness
