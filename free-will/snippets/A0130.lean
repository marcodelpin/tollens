/-
  A0130 - the consequence argument: rules Alpha and Beta
  Verdict: VALID (for any N obeying Alpha and Beta)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/FreeWill/Consequence.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean free-will/snippets/A0130.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace FreeWill.Consequence

/-- A0130 (VALID) The consequence argument in its modal form (van Inwagen 1983, the third
    argument): for any operator N obeying rule Alpha and rule Beta, if no one has a choice about the
    remote past P0 and about the laws L, and P0 and L together necessarily entail P (determinism),
    then no one has a choice about P. -/
theorem FW1_consequence_argument {W : Type} (N : (W -> Prop) -> Prop)
    -- [inference rule, van Inwagen 1983 F0160] Alpha: from "necessarily p" infer N p
    (alpha : forall p : W -> Prop, (forall w, p w) -> N p)
    -- [inference rule, van Inwagen 1983 F0160] Beta: from N p and N (p -> q) infer N q
    (beta : forall p q : W -> Prop, N p -> N (fun w => p w -> q w) -> N q)
    (P0 L P : W -> Prop)
    -- [premise, van Inwagen 1983 F0160] no one has, or ever had, any choice about the remote past
    (fixedPast : N P0)
    -- [premise, van Inwagen 1983 F0160] no one has, or ever had, any choice about the laws of nature
    (fixedLaws : N L)
    -- [thesis of determinism, van Inwagen 1983 F0160] necessarily, the remote past and the laws entail P
    (determinism : forall w, P0 w -> L w -> P w) :
    N P :=
  beta L P fixedLaws
    (beta P0 (fun w => L w -> P w) fixedPast (alpha (fun w => P0 w -> L w -> P w) determinism))

end FreeWill.Consequence

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms FreeWill.Consequence.FW1_consequence_argument
