/-
  NEGATIVE CONTROL for A0134 - Lewis: local miracle, weak and strong ability

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the positive form of a countermodel. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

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

namespace FreeWill.Lewis

theorem FW5_bridge_restores_twin {World Act : Type} (closest : Act -> World)
    (past laws P : World -> Prop) (breaksLaw : Act -> Prop)
    (fixedPast : forall a, past (closest a))
    (noBreak : forall a, Not (breaksLaw a))
    (bridge : forall a, Not (laws (closest a)) -> breaksLaw a)
    (determinism : forall w, past w -> laws w -> P w) :
    forall a, P (closest a) := by
  have bridge : forall a, Not (laws (closest a)) -> breaksLaw a := by assumption
  intro a
  refine determinism (closest a) (fixedPast a) ?_
  exact Classical.byContradiction (fun h => noBreak a (bridge a h))

-- CONTROL A0134.1 FW5_local_miracle_model: the positive form, "every act's closest world keeps the laws", claimed against the model FW5_local_miracle_model
theorem FW5_laws_fixed_weak_control : forall a, laws (closest a) := by
  intro a
  cases a
  . exact trivial
  . exact trivial

-- CONTROL A0134.2 FW5_bridge_restores: the bridge premise removed; FW5_local_miracle_model satisfies every other premise and falsifies the conclusion
theorem FW5_bridge_restores_control {World Act : Type} (closest : Act -> World)
    (past laws P : World -> Prop) (breaksLaw : Act -> Prop)
    (fixedPast : forall a, past (closest a))
    (noBreak : forall a, Not (breaksLaw a))
    (determinism : forall w, past w -> laws w -> P w) :
    forall a, P (closest a) := by
  have bridge : forall a, Not (laws (closest a)) -> breaksLaw a := by assumption
  intro a
  refine determinism (closest a) (fixedPast a) ?_
  exact Classical.byContradiction (fun h => noBreak a (bridge a h))

end FreeWill.Lewis
