/-
  A0122 - assisted suicide
  Verdict: VALID (P5 applied to the suicide and complicity forbid the assistance); VALID (autonomy and a permission to assist permit it); INCONSISTENT (P5 applied to the suicide with autonomy)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/Abortion.lean and Proofs/EndOfLife/EndOfLife.lean of the
  repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean end-of-life/snippets/A0122.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

-- C1_rape_exception_inconsistent (INCONSISTENT), abortion domain. One line per hypothesis:
--   P5 [moral premise]: killing an innocent person is never permissible
--   hP [moral premise]: the one killed is a person
--   hI [moral premise]: the one killed is innocent
--   hK [fact]: the act kills
--   exception [moral premise]: the act is permissible
/-- C1 Absolute ban + an exception it does not allow: INCONSISTENT. -/
theorem C1_rape_exception_inconsistent
    (Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop) (rapeCase : Act)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (hP : Person (victim rapeCase)) (hI : Innocent (victim rapeCase)) (hK : Kills rapeCase)
    (exception : Permissible rapeCase) :
    False :=
  P5 rapeCase hK hP hI exception

end Arguments

end Abortion

namespace EndOfLife

section General

variable {Being Act : Type}

-- EL4_assistance_forbidden (VALID). One line per hypothesis, what it means:
--   P5 [moral premise]: killing an innocent person is never permissible (premise P5 of A1)
--   selfKilling [interpretive premise]: the suicide is a killing (`Kills suicide`; the statement has no agent function, so that the victim is the agent is the page's reading)
--   hP [moral premise]: the one who dies is a person
--   hI [moral premise]: the one who dies is innocent
--   complicity [moral premise]: to assist an impermissible act is impermissible
--   assists [fact]: the act assists the suicide
/-- A0122 (VALID) P5 over self-killing and complicity forbid the assistance. -/
theorem EL4_assistance_forbidden (victim : Act -> Being) (suicide assistance : Act)
    (Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop)
    (Assists : Act -> Act -> Prop)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (selfKilling : Kills suicide) (hP : Person (victim suicide)) (hI : Innocent (victim suicide))
    (complicity : forall a b, Assists a b -> Not (Permissible b) -> Not (Permissible a))
    (assists : Assists assistance suicide) :
    Not (Permissible assistance) :=
  complicity assistance suicide assists (P5 suicide selfKilling hP hI)

-- EL4_assistance_permitted (VALID). One line per hypothesis, what it means:
--   autonomy [moral premise]: a competent person's self-regarding choice is permissible (SEP "Voluntary Euthanasia", F0155)
--   assistPermitted [moral premise]: to assist a permissible act at the request of the one who does it is permissible
--   choice [fact]: the suicide is the competent person's self-regarding choice
--   assists [fact]: the act assists the suicide
--   requested [fact]: the assistance is requested by the one who does the act
/-- A0122 (VALID) Autonomy and a permission to assist permit the assistance. -/
theorem EL4_assistance_permitted (suicide assistance : Act)
    (SelfRegardingChoice Requested Permissible : Act -> Prop) (Assists : Act -> Act -> Prop)
    (autonomy : forall b, SelfRegardingChoice b -> Permissible b)
    (assistPermitted : forall a b, Assists a b -> Requested a -> Permissible b -> Permissible a)
    (choice : SelfRegardingChoice suicide)
    (assists : Assists assistance suicide) (requested : Requested assistance) :
    Permissible assistance :=
  assistPermitted assistance suicide assists requested (autonomy suicide choice)

-- EL4_self_killing_ban_vs_autonomy_inconsistent (INCONSISTENT). One line per hypothesis:
--   P5 [moral premise]: killing an innocent person is never permissible
--   selfKilling [interpretive premise]: the suicide is a killing (that its victim is the agent is the page's reading)
--   hP [moral premise]: the one who dies is a person
--   hI [moral premise]: the one who dies is innocent
--   autonomy [moral premise]: a competent person's self-regarding choice is permissible
--   choice [fact]: the suicide is such a choice
/-- A0122 (INCONSISTENT) P5 over self-killing + autonomy, by `C1_rape_exception_inconsistent`. -/
theorem EL4_self_killing_ban_vs_autonomy_inconsistent (victim : Act -> Being) (suicide : Act)
    (Person Innocent : Being -> Prop) (Kills SelfRegardingChoice Permissible : Act -> Prop)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (selfKilling : Kills suicide) (hP : Person (victim suicide)) (hI : Innocent (victim suicide))
    (autonomy : forall b, SelfRegardingChoice b -> Permissible b)
    (choice : SelfRegardingChoice suicide) :
    False :=
  Abortion.C1_rape_exception_inconsistent victim Person Innocent Kills Permissible suicide P5 hP hI
    selfKilling (autonomy suicide choice)

end General

end EndOfLife

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Abortion.C1_rape_exception_inconsistent
#print axioms EndOfLife.EL4_assistance_forbidden
#print axioms EndOfLife.EL4_assistance_permitted
#print axioms EndOfLife.EL4_self_killing_ban_vs_autonomy_inconsistent
