/-
  A0127 - the court's premises against "life is an indisponible good" (ban required for every person)
  Verdict: INCONSISTENT (the four claims together); CONSISTENT (any three of them: one model each)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Rulings/Cappato.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE, nor that it is a faithful reading of the ruling: every premise is
  declared, its comment says what it means and where it is taken from (F0156 sentenza
  n. 242/2019, F0157 ordinanza n. 207/2018, F0158 art. 580 c.p., F0159 law n. 219/2017).
  Check: `lean rulings/snippets/A0127.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Rulings.Cappato

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Rulings.Cappato.court_vs_indisponibility
#print axioms Rulings.Cappato.no_case_model
#print axioms Rulings.Cappato.no_lawful_model
#print axioms Rulings.Cappato.no_ratio_model
#print axioms Rulings.Cappato.no_indisponible_model
