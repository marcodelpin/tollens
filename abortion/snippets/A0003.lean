/-
  A0003 (was L3) - Absolute ban plus a rape exception as a permission
  Verdict: INCONSISTENT

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0003.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

-- C1_rape_exception_inconsistent (INCONSISTENT). One line per hypothesis, what it means:
--   P5 [moral premise]: killing an innocent person is never permissible
--   hP [moral premise]: the victim in the rape case is a person (personhood from conception)
--   hI [moral premise]: the victim is innocent
--   hK [fact]: the abortion kills
--   exception [moral premise]: the abortion after rape is permissible (the exception)
/-- C1 (against-side) Absolute ban on killing innocent persons + personhood from
    conception + an exception for pregnancy from rape: INCONSISTENT.
    A consistent repair exists: see `RapeExceptionPosition` below. -/
theorem C1_rape_exception_inconsistent
    (Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop) (rapeCase : Act)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (hP : Person (victim rapeCase)) (hI : Innocent (victim rapeCase)) (hK : Kills rapeCase)
    (exception : Permissible rapeCase) :
    False :=
  P5 rapeCase hK hP hI exception

end Arguments

structure RapeExceptionPosition (Being Act : Type) where
  victim : Act -> Being
  Kills : Act -> Prop
  Person : Being -> Prop
  Innocent : Being -> Prop
  ConsentedToRisk : Act -> Prop
  Permissible : Act -> Prop
  ordinaryCase : Act
  rapeCase : Act
  killingRule : forall a, Kills a -> Person (victim a) -> Innocent (victim a) ->
    ConsentedToRisk a -> Not (Permissible a)
  personFromConception : forall a, Person (victim a)
  innocent : forall a, Innocent (victim a)
  kills : forall a, Kills a
  rapeNotConsented : Not (ConsentedToRisk rapeCase)
  ordinaryConsented : ConsentedToRisk ordinaryCase
  rapeCasePermissible : Permissible rapeCase
  ordinaryCaseForbidden : Not (Permissible ordinaryCase)

-- repairedPositionModel (MODEL). One line per field, what it means:
--   killingRule [moral premise]: killing an innocent person is forbidden when the risk was consented to
--   personFromConception [moral premise]: every victim is a person
--   innocent [moral premise]: every victim is innocent
--   kills [fact]: every act kills
--   rapeNotConsented [fact]: in the rape case the risk was not consented to
--   ordinaryConsented [fact]: in the ordinary case the risk was consented to
--   rapeCasePermissible [moral premise]: the rape-case abortion is permissible
--   ordinaryCaseForbidden [moral premise]: the ordinary abortion is not permissible
/-- The model: two cases (false = ordinary, true = rape); all premises hold. -/
def repairedPositionModel : RapeExceptionPosition Unit Bool where
  victim := fun _ => ()
  Kills := fun _ => True
  Person := fun _ => True
  Innocent := fun _ => True
  ConsentedToRisk := fun a => a = false
  Permissible := fun a => a = true
  ordinaryCase := false
  rapeCase := true
  killingRule := by
    intro a _ _ _ h1 h2
    cases a with
    | false => cases h2
    | true => cases h1
  personFromConception := fun _ => trivial
  innocent := fun _ => trivial
  kills := fun _ => trivial
  rapeNotConsented := by intro h; cases h
  ordinaryConsented := rfl
  rapeCasePermissible := rfl
  ordinaryCaseForbidden := by intro h; cases h

end Abortion

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Abortion.C1_rape_exception_inconsistent
#print axioms Abortion.repairedPositionModel
