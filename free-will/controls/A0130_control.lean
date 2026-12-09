/-
  NEGATIVE CONTROL for A0130 - the consequence argument: rules Alpha and Beta

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the positive form of a countermodel. Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

namespace FreeWill.Consequence

theorem FW1_consequence_argument_twin {W : Type} (N : (W -> Prop) -> Prop)
    (alpha : forall p : W -> Prop, (forall w, p w) -> N p)
    (beta : forall p q : W -> Prop, N p -> N (fun w => p w -> q w) -> N q)
    (P0 L P : W -> Prop)
    (fixedPast : N P0)
    (fixedLaws : N L)
    (determinism : forall w, P0 w -> L w -> P w) :
    N P :=
  beta L P fixedLaws
    (beta P0 (fun w => L w -> P w) fixedPast (alpha (fun w => P0 w -> L w -> P w) determinism))

theorem FW1_no_beta_twin {W : Type} (N : (W -> Prop) -> Prop)
    (alpha : forall p : W -> Prop, (forall w, p w) -> N p)
    (beta : forall p q : W -> Prop, N p -> N (fun w => p w -> q w) -> N q)
    (P0 L P : W -> Prop)
    (fixedPast : N P0)
    (fixedLaws : N L)
    (determinism : forall w, P0 w -> L w -> P w) :
    N P := by
  have beta : forall p q : W -> Prop, N p -> N (fun w => p w -> q w) -> N q := by assumption
  exact beta L P fixedLaws
    (beta P0 (fun w => L w -> P w) fixedPast (alpha (fun w => P0 w -> L w -> P w) determinism))

-- CONTROL A0130.1 FW1_consequence_argument: the fixity of the laws (N L) replaced by a second copy of N P0
theorem FW1_consequence_argument_control {W : Type} (N : (W -> Prop) -> Prop)
    (alpha : forall p : W -> Prop, (forall w, p w) -> N p)
    (beta : forall p q : W -> Prop, N p -> N (fun w => p w -> q w) -> N q)
    (P0 L P : W -> Prop)
    (fixedPast : N P0)
    (fixedLaws : N P0)
    (determinism : forall w, P0 w -> L w -> P w) :
    N P :=
  beta L P fixedLaws
    (beta P0 (fun w => L w -> P w) fixedPast (alpha (fun w => P0 w -> L w -> P w) determinism))

-- CONTROL A0130.2 FW1_no_beta: rule Beta removed; the coin model FW2_argument_countermodel of A0131 satisfies every other premise and falsifies the conclusion
theorem FW1_no_beta_control {W : Type} (N : (W -> Prop) -> Prop)
    (alpha : forall p : W -> Prop, (forall w, p w) -> N p)
    (P0 L P : W -> Prop)
    (fixedPast : N P0)
    (fixedLaws : N L)
    (determinism : forall w, P0 w -> L w -> P w) :
    N P := by
  have beta : forall p q : W -> Prop, N p -> N (fun w => p w -> q w) -> N q := by assumption
  exact beta L P fixedLaws
    (beta P0 (fun w => L w -> P w) fixedPast (alpha (fun w => P0 w -> L w -> P w) determinism))

end FreeWill.Consequence
