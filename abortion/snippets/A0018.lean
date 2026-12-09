/-
  A0018 (was C13) - Relativism: right and wrong = what the local law says
  Verdict: CONSISTENT

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0018.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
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

-- Q8_relativism_model (MODEL). One line per field, what it means:
--   lawDefinesWrong [moral premise]: theft is wrong in a country exactly when its law forbids it
--   forbiddenHere [fact]: the law forbids theft here
--   allowedThere [fact]: the law does not forbid theft there
def Q8_relativism_model : Relativism Bool where
  here := true
  there := false
  TheftIsWrongIn := fun c => c = true
  LawForbidsTheft := fun c => c = true
  lawDefinesWrong := fun _ => Iff.rfl
  forbiddenHere := rfl
  allowedThere := by intro h; cases h

-- Q9_relativism_and_slavery (INCONSISTENT). One line per hypothesis, what it means:
--   relativism [moral premise]: where the law allows slavery, slavery is not wrong there
--   allowedThere [fact]: the law allowed slavery in some place
--   wrongEverywhere [moral premise]: slavery was wrong everywhere
/-- Q9 (INCONSISTENT) Relativism's price: slavery was legal in some places and times,
    so it was not wrong THERE; together with "slavery was wrong everywhere" it
    contradicts. Whoever grounds a "right" in what a law allows must accept that. -/
theorem Q9_relativism_and_slavery
    (Place : Type) (SlaveryWrongIn LawAllowsSlavery : Place -> Prop) (there : Place)
    (relativism : forall p, LawAllowsSlavery p -> Not (SlaveryWrongIn p))
    (allowedThere : LawAllowsSlavery there)
    (wrongEverywhere : forall p, SlaveryWrongIn p) :
    False :=
  relativism there allowedThere (wrongEverywhere there)

end Phase2Arbitrariness

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Arbitrariness.Q8_relativism_model
#print axioms Phase2Arbitrariness.Q9_relativism_and_slavery
