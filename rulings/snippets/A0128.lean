/-
  A0128 - a strong reading of indisponibility against the step from law n. 219/2017
  Verdict: INCONSISTENT

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Rulings/Cappato.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE, nor that it is a faithful reading of the ruling: every premise is
  declared, its comment says what it means and where it is taken from (F0156 sentenza
  n. 242/2019, F0157 ordinanza n. 207/2018, F0158 art. 580 c.p., F0159 law n. 219/2017).
  Check: `lean rulings/snippets/A0128.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Rulings.Cappato

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Rulings.Cappato.strong_indisponibility_vs_law219
