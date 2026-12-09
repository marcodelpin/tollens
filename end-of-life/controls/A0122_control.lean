/-
  NEGATIVE CONTROL for A0122 - assisted suicide

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL its
  premises and the same generic proof. They must compile: they show the proof method is not
  the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace EndOfLife

section General

variable {Being Act : Type}

theorem EL4_assistance_forbidden_twin (victim : Act -> Being) (suicide assistance : Act)
    (Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop)
    (Assists : Act -> Act -> Prop)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (selfKilling : Kills suicide) (hP : Person (victim suicide)) (hI : Innocent (victim suicide))
    (complicity : forall a b, Assists a b -> Not (Permissible b) -> Not (Permissible a))
    (assists : Assists assistance suicide) :
    Not (Permissible assistance) := by
  exact complicity assistance suicide assists (P5 suicide (by assumption) hP hI)

theorem EL4_assistance_permitted_twin (suicide assistance : Act)
    (SelfRegardingChoice Requested Permissible : Act -> Prop) (Assists : Act -> Act -> Prop)
    (autonomy : forall b, SelfRegardingChoice b -> Permissible b)
    (assistPermitted : forall a b, Assists a b -> Requested a -> Permissible b -> Permissible a)
    (choice : SelfRegardingChoice suicide)
    (assists : Assists assistance suicide) (requested : Requested assistance) :
    Permissible assistance := by
  exact assistPermitted assistance suicide assists requested (autonomy suicide (by assumption))

-- CONTROL A0122.1 EL4_assistance_forbidden: drop premise selfKilling (the suicide is a killing)
theorem EL4_assistance_forbidden_control (victim : Act -> Being) (suicide assistance : Act)
    (Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop)
    (Assists : Act -> Act -> Prop)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (hP : Person (victim suicide)) (hI : Innocent (victim suicide))
    (complicity : forall a b, Assists a b -> Not (Permissible b) -> Not (Permissible a))
    (assists : Assists assistance suicide) :
    Not (Permissible assistance) := by
  exact complicity assistance suicide assists (P5 suicide (by assumption) hP hI)

-- CONTROL A0122.2 EL4_assistance_permitted: drop premise choice (the suicide is a self-regarding choice)
theorem EL4_assistance_permitted_control (suicide assistance : Act)
    (SelfRegardingChoice Requested Permissible : Act -> Prop) (Assists : Act -> Act -> Prop)
    (autonomy : forall b, SelfRegardingChoice b -> Permissible b)
    (assistPermitted : forall a b, Assists a b -> Requested a -> Permissible b -> Permissible a)
    (assists : Assists assistance suicide) (requested : Requested assistance) :
    Permissible assistance := by
  exact assistPermitted assistance suicide assists requested (autonomy suicide (by assumption))

end General

end EndOfLife
