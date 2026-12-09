/-
  NEGATIVE CONTROL for A0133 - the repair: rule Beta 2 and the joint fixity of past and laws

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

namespace FreeWill.McKayJohnson

open FreeWill.Choice

/-- A0131 (VALID) Alpha and Beta together give agglomeration (McKay and Johnson 1996): from N p and
    N q infer N (p and q), for any operator N obeying the two rules. -/
theorem FW2_alpha_beta_agglomeration {W : Type} (N : (W -> Prop) -> Prop)
    -- [inference rule, van Inwagen 1983 F0160] Alpha
    (alpha : forall p : W -> Prop, (forall w, p w) -> N p)
    -- [inference rule, van Inwagen 1983 F0160] Beta
    (beta : forall p q : W -> Prop, N p -> N (fun w => p w -> q w) -> N q)
    (p q : W -> Prop) (hp : N p) (hq : N q) :
    N (fun w => p w /\ q w) :=
  beta q (fun w => p w /\ q w) hq
    (beta p (fun w => q w -> p w /\ q w) hp
      (alpha (fun w => p w -> q w -> p w /\ q w) (fun _ a b => And.intro a b)))

/-- A0131 (VALID) Rule Alpha is valid in every choice model in which each act has at least one
    possible outcome. -/
theorem FW2_alpha_valid {W Act : Type} (M : Model W Act)
    -- [definition] every open act has at least one possible outcome
    (serial : forall a, Exists fun v => M.out a v)
    (p : W -> Prop) (nec : forall w, p w) :
    N M p :=
  And.intro (nec M.actual) (fun a =>
    match serial a with
    | Exists.intro v hv => Exists.intro v (And.intro hv (nec v)))

/-- [definition] The worlds of the coin example: the coin is not tossed (actual), lands heads,
    lands tails. -/
inductive Coin where
  | untossed
  | heads
  | tails

/-- [definition] The acts open to the agent: refrain from tossing, toss. -/
inductive Act where
  | refrain
  | toss

/-- [definition] Possible outcomes: refraining leaves the coin untossed; tossing may give heads or
    tails, and no act of the agent settles which. -/
def coinOut : Act -> Coin -> Prop
  | Act.refrain, Coin.untossed => True
  | Act.toss, Coin.heads => True
  | Act.toss, Coin.tails => True
  | _, _ => False

/-- [definition] The coin model of McKay and Johnson 1996: the coin is actually not tossed. -/
def coinModel : Model Coin Act := Model.mk Coin.untossed coinOut

/-- [definition] "the coin does not land heads" -/
def notHeads : Coin -> Prop
  | Coin.heads => False
  | _ => True

/-- [definition] "the coin does not land tails" -/
def notTails : Coin -> Prop
  | Coin.tails => False
  | _ => True

/-- A0131 (INVALID) The countermodel of McKay and Johnson 1996 to agglomeration: the agent does not
    toss the coin; no one has a choice about "not heads" (tossing might give tails) nor about "not
    tails", but the agent has a choice about "not heads and not tails" (tossing guarantees that it
    fails). Rule Alpha holds in the model. -/
theorem FW2_agglomeration_countermodel :
    (forall a, Exists fun v => coinOut a v) /\
    N coinModel notHeads /\ N coinModel notTails /\
    Not (N coinModel (fun w => notHeads w /\ notTails w)) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro a
    cases a
    . exact Exists.intro Coin.untossed trivial
    . exact Exists.intro Coin.heads trivial
  . refine And.intro trivial ?_
    intro a
    cases a
    . exact Exists.intro Coin.untossed (And.intro trivial trivial)
    . exact Exists.intro Coin.tails (And.intro trivial trivial)
  . refine And.intro trivial ?_
    intro a
    cases a
    . exact Exists.intro Coin.untossed (And.intro trivial trivial)
    . exact Exists.intro Coin.heads (And.intro trivial trivial)
  . intro h
    match h.2 Act.toss with
    | Exists.intro v hv =>
      cases v
      . exact hv.1
      . exact hv.2.1
      . exact hv.2.2

/-- A0131 (INVALID) Rule Beta itself fails in the coin model: N (not heads) and
    N (not heads -> not heads and not tails) hold, N (not heads and not tails) does not. -/
theorem FW2_beta_countermodel :
    N coinModel notHeads /\
    N coinModel (fun w => notHeads w -> notHeads w /\ notTails w) /\
    Not (N coinModel (fun w => notHeads w /\ notTails w)) := by
  refine And.intro FW2_agglomeration_countermodel.2.1
    (And.intro ?_ FW2_agglomeration_countermodel.2.2.2)
  refine And.intro (fun _ => And.intro trivial trivial) ?_
  intro a
  cases a
  . exact Exists.intro Coin.untossed (And.intro trivial (fun _ => And.intro trivial trivial))
  . exact Exists.intro Coin.heads (And.intro trivial (fun h => False.elim h))

/-- A0131 (INVALID) The consequence argument without rule Beta: in the coin model Alpha holds, no
    one has a choice about P0 (not heads) and about L (not tails), P0 and L entail P (not heads and
    not tails), and yet the agent has a choice about P. -/
theorem FW2_argument_countermodel :
    (forall p : Coin -> Prop, (forall w, p w) -> N coinModel p) /\
    N coinModel notHeads /\ N coinModel notTails /\
    (forall w, notHeads w -> notTails w -> notHeads w /\ notTails w) /\
    Not (N coinModel (fun w => notHeads w /\ notTails w)) :=
  And.intro (fun p nec => FW2_alpha_valid coinModel FW2_agglomeration_countermodel.1 p nec)
    (And.intro FW2_agglomeration_countermodel.2.1
      (And.intro FW2_agglomeration_countermodel.2.2.1
        (And.intro (fun _ a b => And.intro a b) FW2_agglomeration_countermodel.2.2.2)))

end FreeWill.McKayJohnson

namespace FreeWill.Beta2

open FreeWill.Choice FreeWill.McKayJohnson

/-- A0133 (VALID) Rule Beta 2 (Finch and Warfield 1998): from N p and "necessarily, p -> q" infer
    N q. It is valid in every choice model, chancy acts included. -/
theorem FW4_beta2_valid {W Act : Type} (M : Model W Act)
    (p q : W -> Prop) (hp : N M p) (entails : forall w, p w -> q w) :
    N M q :=
  And.intro (entails M.actual hp.1) (fun a =>
    match hp.2 a with
    | Exists.intro v hv => Exists.intro v (And.intro hv.1 (entails v hv.2)))

/-- A0133 (VALID) The repaired consequence argument: for any operator N obeying Beta 2, if no one
    has a choice about the conjunction of the remote past and the laws, and they entail P, no one
    has a choice about P. -/
theorem FW4_repaired_argument {W : Type} (N : (W -> Prop) -> Prop)
    -- [inference rule, Finch and Warfield 1998 F0162] Beta 2: from N p and "necessarily p -> q" infer N q
    (beta2 : forall p q : W -> Prop, N p -> (forall w, p w -> q w) -> N q)
    (P0 L P : W -> Prop)
    -- [premise, Finch and Warfield 1998 F0162] no one has a choice about "the remote past and the laws" taken together
    (fixedPastAndLaws : N (fun w => P0 w /\ L w))
    -- [thesis of determinism, van Inwagen 1983 F0160] necessarily, the remote past and the laws entail P
    (determinism : forall w, P0 w -> L w -> P w) :
    N P :=
  beta2 (fun w => P0 w /\ L w) P fixedPastAndLaws (fun w h => determinism w h.1 h.2)

/-- A0133 (INVALID) The repair needs the JOINT premise: in the coin model of A0131 Beta 2 holds, no
    one has a choice about P0 (not heads) nor about L (not tails) taken one at a time, P0 and L
    entail P (not heads and not tails), and the agent has a choice about P. -/
theorem FW4_separate_fixity_countermodel :
    (forall p q : Coin -> Prop, N coinModel p -> (forall w, p w -> q w) -> N coinModel q) /\
    N coinModel notHeads /\ N coinModel notTails /\
    (forall w, notHeads w -> notTails w -> notHeads w /\ notTails w) /\
    Not (N coinModel (fun w => notHeads w /\ notTails w)) :=
  And.intro (fun p q hp e => FW4_beta2_valid coinModel p q hp e)
    (And.intro FW2_agglomeration_countermodel.2.1
      (And.intro FW2_agglomeration_countermodel.2.2.1
        (And.intro (fun _ a b => And.intro a b) FW2_agglomeration_countermodel.2.2.2)))

end FreeWill.Beta2

namespace FreeWill.Beta2

open FreeWill.Choice FreeWill.McKayJohnson

theorem FW4_beta2_valid_twin {W Act : Type} (M : Model W Act)
    (p q : W -> Prop) (hp : N M p) (entails : forall w, p w -> q w) :
    N M q :=
  And.intro (entails M.actual hp.1) (fun a =>
    match hp.2 a with
    | Exists.intro v hv => Exists.intro v (And.intro hv.1 (entails v hv.2)))

theorem FW4_repaired_argument_twin {W : Type} (N : (W -> Prop) -> Prop)
    (beta2 : forall p q : W -> Prop, N p -> (forall w, p w -> q w) -> N q)
    (P0 L P : W -> Prop)
    (fixedPastAndLaws : N (fun w => P0 w /\ L w))
    (fixedPast : N P0)
    (fixedLaws : N L)
    (determinism : forall w, P0 w -> L w -> P w) :
    N P := by
  have fixedPastAndLaws : N (fun w => P0 w /\ L w) := by assumption
  exact beta2 (fun w => P0 w /\ L w) P fixedPastAndLaws (fun w h => determinism w h.1 h.2)

-- CONTROL A0133.1 FW4_repaired_argument: the joint premise N (P0 and L) replaced by N P0 and N L taken one at a time; FW4_separate_fixity_countermodel satisfies them and falsifies the conclusion
theorem FW4_repaired_argument_control {W : Type} (N : (W -> Prop) -> Prop)
    (beta2 : forall p q : W -> Prop, N p -> (forall w, p w -> q w) -> N q)
    (P0 L P : W -> Prop)
    (fixedPast : N P0)
    (fixedLaws : N L)
    (determinism : forall w, P0 w -> L w -> P w) :
    N P := by
  have fixedPastAndLaws : N (fun w => P0 w /\ L w) := by assumption
  exact beta2 (fun w => P0 w /\ L w) P fixedPastAndLaws (fun w h => determinism w h.1 h.2)

-- CONTROL A0133.2 FW4_beta2_valid: the entailment p -> q reversed to q -> p
theorem FW4_beta2_valid_control {W Act : Type} (M : Model W Act)
    (p q : W -> Prop) (hp : N M p) (entails : forall w, q w -> p w) :
    N M q :=
  And.intro (entails M.actual hp.1) (fun a =>
    match hp.2 a with
    | Exists.intro v hv => Exists.intro v (And.intro hv.1 (entails v hv.2)))

end FreeWill.Beta2
