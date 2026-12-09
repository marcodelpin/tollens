/-
  NEGATIVE CONTROL for A0132 - Beta holds when every act settles its outcome

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the positive form of a countermodel. Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

namespace FreeWill.Deterministic

open FreeWill.Choice

theorem FW3_beta_valid_one_outcome_twin {W Act : Type} (M : Model W Act)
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

-- CONTROL A0132.1 FW3_beta_valid_one_outcome: "at most one outcome per act" removed; the two witnesses need not be the same world (the coin model FW2_beta_countermodel of A0131 is a countermodel)
theorem FW3_beta_valid_one_outcome_control {W Act : Type} (M : Model W Act)
    (p q : W -> Prop) (hp : N M p) (hpq : N M (fun w => p w -> q w)) :
    N M q := by
  refine And.intro (hpq.1 hp.1) ?_
  intro a
  match hp.2 a, hpq.2 a with
  | Exists.intro v hv, Exists.intro u hu =>
    exact Exists.intro u (And.intro hu.1 (hu.2 hv.2))

-- CONTROL A0132.2 FW3_beta_valid_box: the box of "p -> q" replaced by the box of "q -> p"
theorem FW3_beta_valid_box_control {W : Type} (R : W -> W -> Prop) (w : W)
    (p q : W -> Prop) (hp : Box R w p) (hpq : Box R w (fun v => q v -> p v)) :
    Box R w q :=
  fun v r => hpq v r (hp v r)

end FreeWill.Deterministic
