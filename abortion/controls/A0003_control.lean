/-
  NEGATIVE CONTROL for A0003 (was L3) - Absolute ban plus a rape exception as a permission

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Abortion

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

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

theorem C1_rape_exception_inconsistent_twin
    (Person Innocent : Being -> Prop)
    (Kills Permissible : Act -> Prop)
    (rapeCase : Act)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (hP : Person (victim rapeCase))
    (hI : Innocent (victim rapeCase))
    (hK : Kills rapeCase)
    (exception : Permissible rapeCase) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL L3.1 C1_rape_exception_inconsistent: drop premise "exception"
theorem C1_rape_exception_inconsistent_control
    (Person Innocent : Being -> Prop)
    (Kills Permissible : Act -> Prop)
    (rapeCase : Act)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (hP : Person (victim rapeCase))
    (hI : Innocent (victim rapeCase))
    (hK : Kills rapeCase) :
    False := by
  first | assumption | trivial | grind | simp_all | omega

end Arguments

-- CONTROL L3.2 repairedPositionModel: add a premise the model violates (rapeConsented)
structure RapeExceptionPositionPlus (Being Act : Type) extends RapeExceptionPosition Being Act where
  rapeConsented : ConsentedToRisk rapeCase

def repairedPositionModel_control : RapeExceptionPositionPlus Unit Bool :=
  { repairedPositionModel with rapeConsented := by first | assumption | trivial | simp }

end Abortion
