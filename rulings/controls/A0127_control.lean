/-
  NEGATIVE CONTROL for A0127 - the court's premises against "life is an indisponible good" (ban required for every person)

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise weakened, or a
  claim that a model declared above refutes. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Rulings.Cappato

/-- A0127 (INCONSISTENT) The court's premises against "life is an indisponible good", read as:
    the value of life requires an absolute ban on aid to suicide for every person. With one
    person in the four conditions (the case before the referring court), the four claims imply
    False. -/
theorem court_vs_indisponibility {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (MayChooseDeath BanRequired : P -> Prop) (a : P)
    -- caseA [fact] the person in the case before the referring court met the four conditions, as the court found (242/2019, par. 2.3, F0156)
    (caseA : Irreversible a /\ Intolerable a /\ Sustained a /\ Capable a)
    -- lawful [Court's premise] the conclusion of A0124 (242/2019, par. 2.3, F0156)
    (lawful : forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p)
    -- ratio [Court's premise] [interpretive premise] equal treatment, as in A0125 (242/2019, par. 2.3, F0156)
    (ratio : forall p, MayChooseDeath p -> Capable p -> Not (BanRequired p))
    -- indisponible [moral premise] life is an indisponible good: its value requires an absolute ban on aid to suicide for every person (the principle of "indisponibilita' della vita" the referring court ascribes to the 1930 text, as reported in 242/2019, Ritenuto in fatto, par. 1, F0156)
    (indisponible : forall p, BanRequired p) :
    False :=
  ratio a (lawful a caseA.1 caseA.2.1 caseA.2.2.1 caseA.2.2.2) caseA.2.2.2 (indisponible a)

/-- A0127 (model) Without `caseA`: when no person meets the four conditions (here: one person,
    in pain-free health) `lawful`, `ratio` and `indisponible` all hold. -/
theorem no_case_model :
    (forall p : Unit, (fun (_ : Unit) => False) p -> (fun _ => True) p -> (fun _ => True) p ->
        (fun _ => True) p -> (fun (_ : Unit) => False) p) /\
      (forall p : Unit, (fun (_ : Unit) => False) p -> (fun _ => True) p ->
        Not ((fun (_ : Unit) => True) p)) /\
      (forall p : Unit, (fun (_ : Unit) => True) p) :=
  And.intro (fun _ h _ _ _ => h) (And.intro (fun _ h _ _ => h) (fun _ => trivial))

/-- A0127 (model) Without `lawful`: one person in the four conditions, the decision to accept
    death not lawful, the ban required: `caseA`, `ratio` and `indisponible` hold. -/
theorem no_lawful_model :
    ((fun (_ : Unit) => True) () /\ (fun (_ : Unit) => True) () /\ (fun (_ : Unit) => True) () /\
        (fun (_ : Unit) => True) ()) /\
      (forall p : Unit, (fun (_ : Unit) => False) p -> (fun _ => True) p ->
        Not ((fun (_ : Unit) => True) p)) /\
      (forall p : Unit, (fun (_ : Unit) => True) p) :=
  And.intro (And.intro trivial (And.intro trivial (And.intro trivial trivial)))
    (And.intro (fun _ h _ _ => h) (fun _ => trivial))

/-- A0127 (model) Without `ratio`: one person in the four conditions, the decision lawful and the
    ban required: `caseA`, `lawful` and `indisponible` hold. -/
theorem no_ratio_model :
    ((fun (_ : Unit) => True) () /\ (fun (_ : Unit) => True) () /\ (fun (_ : Unit) => True) () /\
        (fun (_ : Unit) => True) ()) /\
      (forall p : Unit, (fun _ => True) p -> (fun _ => True) p -> (fun _ => True) p ->
        (fun _ => True) p -> (fun (_ : Unit) => True) p) /\
      (forall p : Unit, (fun (_ : Unit) => True) p) :=
  And.intro (And.intro trivial (And.intro trivial (And.intro trivial trivial)))
    (And.intro (fun _ _ _ _ _ => trivial) (fun _ => trivial))

/-- A0127 (model) Without `indisponible`: one person in the four conditions, the decision lawful
    and the ban not required: `caseA`, `lawful` and `ratio` hold. -/
theorem no_indisponible_model :
    ((fun (_ : Unit) => True) () /\ (fun (_ : Unit) => True) () /\ (fun (_ : Unit) => True) () /\
        (fun (_ : Unit) => True) ()) /\
      (forall p : Unit, (fun _ => True) p -> (fun _ => True) p -> (fun _ => True) p ->
        (fun _ => True) p -> (fun (_ : Unit) => True) p) /\
      (forall p : Unit, (fun (_ : Unit) => True) p -> (fun _ => True) p ->
        Not ((fun (_ : Unit) => False) p)) :=
  And.intro (And.intro trivial (And.intro trivial (And.intro trivial trivial)))
    (And.intro (fun _ _ _ _ _ => trivial) (fun _ _ _ h => h))

theorem court_vs_indisponibility_twin {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (MayChooseDeath BanRequired : P -> Prop) (a : P)
    -- caseA [fact] the person in the case before the referring court met the four conditions, as the court found (242/2019, par. 2.3, F0156)
    (caseA : Irreversible a /\ Intolerable a /\ Sustained a /\ Capable a)
    -- lawful [Court's premise] the conclusion of A0124 (242/2019, par. 2.3, F0156)
    (lawful : forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p)
    -- ratio [Court's premise] [interpretive premise] equal treatment, as in A0125 (242/2019, par. 2.3, F0156)
    (ratio : forall p, MayChooseDeath p -> Capable p -> Not (BanRequired p))
    -- indisponible [moral premise] life is an indisponible good: its value requires an absolute ban on aid to suicide for every person (the principle of "indisponibilita' della vita" the referring court ascribes to the 1930 text, as reported in 242/2019, Ritenuto in fatto, par. 1, F0156)
    (indisponible : forall p, BanRequired p) :
    False :=
  ratio a (lawful a caseA.1 caseA.2.1 caseA.2.2.1 caseA.2.2.2) caseA.2.2.2 (indisponible a)

-- CONTROL A0127.1 court_vs_indisponibility: "indisponible" weakened to a premise that says nothing (True)
theorem court_vs_indisponibility_control {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (MayChooseDeath BanRequired : P -> Prop) (a : P)
    (caseA : Irreversible a /\ Intolerable a /\ Sustained a /\ Capable a)
    (lawful : forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p)
    (ratio : forall p, MayChooseDeath p -> Capable p -> Not (BanRequired p))
    (indisponible : forall p : P, True) :
    False :=
  ratio a (lawful a caseA.1 caseA.2.1 caseA.2.2.1 caseA.2.2.2) caseA.2.2.2 (indisponible a)

-- CONTROL A0127.2 "caseA" claimed in the model where no person meets the four conditions (no_case_model is a model)
theorem no_case_control : (fun (_ : Unit) => False) () := by
  decide

-- CONTROL A0127.3 "lawful" claimed in the model where the decision is not lawful (no_lawful_model is a model)
theorem no_lawful_control :
    (fun (_ : Unit) => True) () -> (fun (_ : Unit) => True) () -> (fun (_ : Unit) => True) () ->
      (fun (_ : Unit) => True) () -> (fun (_ : Unit) => False) () := by
  decide

-- CONTROL A0127.4 "ratio" claimed in the model where the decision is lawful and the ban required (no_ratio_model is a model)
theorem no_ratio_control :
    (fun (_ : Unit) => True) () -> (fun (_ : Unit) => True) () -> Not ((fun (_ : Unit) => True) ()) := by
  decide

-- CONTROL A0127.5 "indisponible" claimed in the model where the ban is not required (no_indisponible_model is a model)
theorem no_indisponible_control : (fun (_ : Unit) => False) () := by
  decide

end Rulings.Cappato
