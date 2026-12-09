/-
  Free will - van Inwagen's consequence argument and compatibilist replies.

  The "third argument" of van Inwagen 1983 (An Essay on Free Will) with the operator N ("p, and no
  one has, or ever had, any choice about whether p") and the rules Alpha and Beta; the finding of
  McKay and Johnson 1996 that rule Beta is invalid; the repair with rule Beta 2 (Finch and Warfield
  1998); and two compatibilist replies: Lewis 1981 (local miracle, weak and strong ability) and the
  conditional analysis of ability (Moore 1912, Ayer 1954) with Lehrer's objection (1968). As
  everywhere in this repository, a verdict says what FOLLOWS from which premises, never which side
  is right.

  Semantics. Worlds are a type `W`; a proposition is a predicate on worlds. The abstract argument
  (A0130) takes N as an arbitrary operator and Alpha and Beta as premises about it. The choice
  semantics of A0131-A0133 is Kripke-style: a relation `out a v` between the acts `a` open to the
  agent and the worlds `v` that may result from doing `a`; N p holds when p is actually true and
  no open act guarantees that p is false (every act has an outcome where p holds). With one
  outcome per act N p is p at the actual world and at every act's outcome; it is a normal box over
  the outcomes only when the actual world is among them. A0132 proves Beta for the two readings
  separately (unique outcomes; a normal box).

  Each block below (one per id) is self-contained: the snippet `free-will/snippets/<id>.lean` is
  the block copied unchanged, with the shared definitions it uses.
-/

/-! ## A0130 - the consequence argument (the third argument, rules Alpha and Beta) -/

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

/-! ## Shared definitions: the choice semantics of N -/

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

/-! ## A0131 - rule Beta is invalid (McKay and Johnson 1996) -/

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

/-! ## A0132 - Beta holds when every act settles its outcome (the Kripke reading) -/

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

/-! ## A0133 - the repair: rule Beta 2 and the joint fixity of past and laws -/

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

/-! ## A0134 - Lewis: local miracle, weak and strong ability -/

namespace FreeWill.Lewis

/-- [definition] The worlds of Lewis's example: the actual world (the agent does not raise a hand)
    and the closest world where the agent raises it, reached by a small divergence miracle just
    before the act: the remote past is the same, the actual laws are broken there. -/
inductive World where
  | actual
  | divergent

/-- [definition] The acts open to the agent. -/
inductive Act where
  | refrain
  | raise

/-- [definition] The closest world where the act is done. -/
def closest : Act -> World
  | Act.refrain => World.actual
  | Act.raise => World.divergent

/-- [definition] The remote past: the same in both worlds. -/
def past : World -> Prop := fun _ => True

/-- [definition] The actual laws of nature: they hold at the actual world, the miracle breaks them
    at the divergent world. -/
def laws : World -> Prop
  | World.actual => True
  | World.divergent => False

/-- [definition] "The agent does not raise a hand". -/
def noRaise : World -> Prop
  | World.actual => True
  | World.divergent => False

/-- [definition] Lewis's strong sense: the act itself is, or causes, a law-breaking event. The
    miracle comes before the act and is not caused by it, so no act breaks a law. -/
def breaksLaw : Act -> Prop := fun _ => False

/-- A0134 (CONSISTENT) Lewis's reply (1981), local miracle: in this model determinism holds (the
    remote past and the laws entail that the agent does not raise a hand), the remote past is fixed
    in the weak sense (every act's closest world keeps it), no act breaks a law (fixity of the laws
    in the strong sense), and yet the agent is able, in the weak sense, to act so that P would be
    false. The laws are NOT fixed in the weak sense. -/
theorem FW5_local_miracle_model :
    (forall w, past w -> laws w -> noRaise w) /\
    (forall a, past (closest a)) /\
    (forall a, Not (breaksLaw a)) /\
    Not (forall a, laws (closest a)) /\
    (Exists fun a => Not (noRaise (closest a))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . intro w _ hl
    cases w
    . exact trivial
    . exact hl
  . intro _
    exact trivial
  . intro _ h
    exact h
  . intro h
    exact h Act.raise
  . exact Exists.intro Act.raise (fun h => h)

/-- A0134 (VALID) The incompatibilist's answer: with the bridge premise "if the closest world where
    an act is done breaks a law, the act is or causes a law-breaking", the fixity of the laws in the
    strong sense gives it in the weak sense, and with the fixed past and determinism no act would
    make P false. -/
theorem FW5_bridge_restores {World Act : Type} (closest : Act -> World)
    (past laws P : World -> Prop) (breaksLaw : Act -> Prop)
    -- [premise, van Inwagen 1983 F0160] the remote past is fixed: every act's closest world keeps it
    (fixedPast : forall a, past (closest a))
    -- [premise, Lewis 1981 F0163] no act is, or causes, a law-breaking event (strong sense)
    (noBreak : forall a, Not (breaksLaw a))
    -- [incompatibilist premise, Lewis 1981 F0163] bridge: if an act's closest world breaks a law, the act breaks one
    (bridge : forall a, Not (laws (closest a)) -> breaksLaw a)
    -- [thesis of determinism, van Inwagen 1983 F0160] the remote past and the laws entail P
    (determinism : forall w, past w -> laws w -> P w) :
    forall a, P (closest a) := by
  intro a
  refine determinism (closest a) (fixedPast a) ?_
  exact Classical.byContradiction (fun h => noBreak a (bridge a h))

end FreeWill.Lewis

/-! ## A0135 - the conditional analysis of ability and Lehrer's objection -/

namespace FreeWill.Conditional

/-- A0135 (CONSISTENT) The conditional analysis (Moore 1912, Ayer 1954): "could have done otherwise"
    read as "would have done otherwise if they had chosen otherwise". In this model the agent's
    actual choice and act are fixed (the actual world is the only one with the actual past and laws),
    the agent does not raise a hand, and in the closest world where the agent chooses to raise it the
    agent raises it: able, on the analysis, while determinism holds. -/
theorem FW6_conditional_model :
    let past : Bool -> Prop := fun w => w = false
    let raises : Bool -> Prop := fun w => w = true
    let choosesRaise : Bool -> Prop := fun w => w = true
    let closestChoice : Bool := true
    (forall w, past w -> Not (raises w)) /\ Not (raises false) /\
      choosesRaise closestChoice /\ raises closestChoice := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro w hp hr
    exact Bool.noConfusion (hp.symm.trans hr)
  . exact Bool.noConfusion
  . exact rfl
  . exact rfl

/-- A0135 (INCONSISTENT) Lehrer's objection (1968): the analysis (able to raise exactly when the
    conditional holds), the conditional (had the agent chosen to raise, the agent would have), the
    premise that one is able to do only what one is able to choose, and an agent who cannot choose
    to raise (Lehrer's example: a pathological aversion) cannot all hold. -/
theorem FW6_lehrer_objection (able ableToChoose conditional : Prop)
    -- [definition, Moore 1912 F0164] the conditional analysis: able to raise exactly when the conditional holds
    (analysis : able <-> conditional)
    -- [fact of the case, Lehrer 1968 F0166] had the agent chosen to raise, the agent would have raised
    (holds : conditional)
    -- [premise, Lehrer 1968 F0166] one is able to do only what one is able to choose
    (needsChoice : able -> ableToChoose)
    -- [fact of the case, Lehrer 1968 F0166] the agent is not able to choose to raise
    (cannotChoose : Not ableToChoose) :
    False :=
  cannotChoose (needsChoice (analysis.mpr holds))

/-- A0135 (CONSISTENT) The compatibilist's side of Lehrer's case: without the premise "one is
    able to do only what one is able to choose", the analysis, the conditional and "the agent cannot
    choose to raise" hold together (the analysis then counts the agent as able). -/
theorem FW6_analysis_model :
    let able := True
    let ableToChoose := False
    let conditional := True
    (able <-> conditional) /\ conditional /\ Not ableToChoose /\ able :=
  And.intro (Iff.intro (fun h => h) (fun h => h)) (And.intro trivial (And.intro (fun h => h) trivial))

end FreeWill.Conditional
