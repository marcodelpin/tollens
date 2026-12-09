/-
  A0022 (was L9) - "It's my choice" as an argument; "fetus as patient"
  Verdict: VALID critique

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0022.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Additional

variable {Act Being : Type}

-- CQ1_choice_does_not_make_permissible (INVALID): the theorem states that the inference does NOT hold for all
-- cases, by exhibiting a countermodel (premises true, conclusion false).
/-- CQ1 (INVALID) "It is my choice, so it is permissible" read as an inference:
    choosing an act does not make it permissible (countermodel); the question is what
    is chosen. This shows the inference invalid, not that anyone reasoned in a
    circle. -/
theorem CQ1_choice_does_not_make_permissible :
    Not (forall (Act : Type) (Chosen Permissible : Act -> Prop) (a : Act),
      Chosen a -> Permissible a) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial

-- WP1_status_depends_on_being_wanted (INCONSISTENT). One line per hypothesis, what it means:
--   sameAgeSameStatus [moral premise]: whether a being is a patient does not depend on whether it is wanted
--   wanted [fact]: medicine treats the wanted fetus as a patient (fetal surgery)
--   unwanted [moral premise]: the unwanted fetus of the same age is not a patient (removable)
/-- WP1 (INCONSISTENT) "The fetus as patient": medicine treats a WANTED fetus as a patient
    (fetal surgery) and an unwanted one of the same age as removable. With "whether a
    being is a patient does not depend on whether someone wants it", contradiction:
    same structure as Laws.CS1. -/
theorem WP1_status_depends_on_being_wanted
    (IsPatient : Being -> Prop) (wantedFetus unwantedFetus : Being)
    (sameAgeSameStatus : IsPatient wantedFetus <-> IsPatient unwantedFetus)
    (wanted : IsPatient wantedFetus) (unwanted : Not (IsPatient unwantedFetus)) :
    False :=
  unwanted (sameAgeSameStatus.mp wanted)

end Phase2Additional

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Additional.CQ1_choice_does_not_make_permissible
#print axioms Phase2Additional.WP1_status_depends_on_being_wanted
