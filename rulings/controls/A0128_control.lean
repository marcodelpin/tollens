/-
  NEGATIVE CONTROL for A0128 - a strong reading of indisponibility against the step from law n. 219/2017

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise weakened, or a
  claim that a model declared above refutes. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Rulings.Cappato

/-- A0128 (INCONSISTENT) A stronger reading of indisponibility: no person may lawfully take the
    decision to accept death. It conflicts with the step from law n. 219/2017 (A0124) and the
    case, without the equal-treatment premise of the court. -/
theorem strong_indisponibility_vs_law219 {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (MayChooseDeath : P -> Prop) (a : P)
    -- caseA [fact] the person in the case before the referring court met the four conditions, as the court found (242/2019, par. 2.3, F0156)
    (caseA : Irreversible a /\ Intolerable a /\ Sustained a /\ Capable a)
    -- lawful [Court's premise] the conclusion of A0124 (242/2019, par. 2.3, F0156)
    (lawful : forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p)
    -- strongIndisponible [moral premise] RECONSTRUCTED: strong reading of "life is an indisponible good": no person may lawfully take the decision to accept death, by any means (242/2019, Ritenuto in fatto, par. 1, F0156)
    (strongIndisponible : forall p, Not (MayChooseDeath p)) :
    False :=
  strongIndisponible a (lawful a caseA.1 caseA.2.1 caseA.2.2.1 caseA.2.2.2)

theorem strong_indisponibility_vs_law219_twin {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (MayChooseDeath : P -> Prop) (a : P)
    -- caseA [fact] the person in the case before the referring court met the four conditions, as the court found (242/2019, par. 2.3, F0156)
    (caseA : Irreversible a /\ Intolerable a /\ Sustained a /\ Capable a)
    -- lawful [Court's premise] the conclusion of A0124 (242/2019, par. 2.3, F0156)
    (lawful : forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p)
    -- strongIndisponible [moral premise] RECONSTRUCTED: strong reading of "life is an indisponible good": no person may lawfully take the decision to accept death, by any means (242/2019, Ritenuto in fatto, par. 1, F0156)
    (strongIndisponible : forall p, Not (MayChooseDeath p)) :
    False :=
  strongIndisponible a (lawful a caseA.1 caseA.2.1 caseA.2.2.1 caseA.2.2.2)

-- CONTROL A0128.1 strong_indisponibility_vs_law219: "strongIndisponible" weakened to persons not capable of deciding
theorem strong_indisponibility_vs_law219_control {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (MayChooseDeath : P -> Prop) (a : P)
    (caseA : Irreversible a /\ Intolerable a /\ Sustained a /\ Capable a)
    (lawful : forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p)
    (strongIndisponible : forall p, Not (Capable p) -> Not (MayChooseDeath p)) :
    False :=
  strongIndisponible a (lawful a caseA.1 caseA.2.1 caseA.2.2.1 caseA.2.2.2)

end Rulings.Cappato
