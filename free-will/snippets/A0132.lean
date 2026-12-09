/-
  A0132 - Beta holds when every act settles its outcome
  Verdict: VALID (Beta with one outcome per act; Beta for a normal box)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/FreeWill/Consequence.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean free-will/snippets/A0132.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace FreeWill.Choice

/-- [definition] A choice model: the actual world and, for each act open to the agent, the worlds
    that may result from doing it (a relation between acts and worlds). -/
structure Model (W Act : Type) where
  actual : W
  out : Act -> W -> Prop

/-- [definition] N p in a choice model: p is actually true, and no open act guarantees that p is
    false (every act has a possible outcome where p holds). -/
def N {W Act : Type} (M : Model W Act) (p : W -> Prop) : Prop :=
  p M.actual /\ forall a, Exists fun v => M.out a v /\ p v

end FreeWill.Choice

namespace FreeWill.Deterministic

open FreeWill.Choice

/-- A0132 (VALID) A reply on the incompatibilist side: rule Beta is valid in every choice model in
    which each act has at most one possible outcome. The countermodel of A0131 needs an act with
    two possible outcomes (a toss). -/
theorem FW3_beta_valid_one_outcome {W Act : Type} (M : Model W Act)
    -- [premise of the reading] each act has at most one possible outcome
    (unique : forall a v u, M.out a v -> M.out a u -> v = u)
    (p q : W -> Prop) (hp : N M p) (hpq : N M (fun w => p w -> q w)) :
    N M q := by
  refine And.intro (hpq.1 hp.1) ?_
  intro a
  match hp.2 a, hpq.2 a with
  | Exists.intro v hv, Exists.intro u hu =>
    have e : v = u := unique a v u hv.1 hu.1
    subst e
    exact Exists.intro v (And.intro hv.1 (hu.2 hv.2))

/-- [definition] A separate reading of N, a normal box over one accessibility relation R (Kripke
    semantics): p holds at every world R-accessible from w. Unlike the choice N, it does not ask
    that p hold at w unless w is R-accessible from itself. -/
def Box {W : Type} (R : W -> W -> Prop) (w : W) (p : W -> Prop) : Prop :=
  forall v, R w v -> p v

/-- A0132 (VALID) With N read as a normal box over any accessibility relation, Beta is valid (it
    is the K axiom). -/
theorem FW3_beta_valid_box {W : Type} (R : W -> W -> Prop) (w : W)
    (p q : W -> Prop) (hp : Box R w p) (hpq : Box R w (fun v => p v -> q v)) :
    Box R w q :=
  fun v r => hpq v r (hp v r)

end FreeWill.Deterministic

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms FreeWill.Deterministic.FW3_beta_valid_one_outcome
#print axioms FreeWill.Deterministic.FW3_beta_valid_box
