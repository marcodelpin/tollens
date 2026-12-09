/-
  NEGATIVE CONTROL for A0055 (was K28) - Kant, first paralogism (B410-411): a thinking being is a substance

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the paralogism with the two senses and no bridge; paralogism_equivocation_invalid is a countermodel, same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Equivocation

/-- INVALID without a bridge: x is S1, every S2 is Q, so x is Q. Countermodel: one thing,
    S1 but not S2, and not Q. -/
theorem equivocation_invalid :
    Not (forall (B : Type) (Sense1 Sense2 Q : B -> Prop) (x : B),
      Sense1 x -> (forall y, Sense2 y -> Q y) -> Q x) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) (fun _ => False) () trivial (fun _ hp => hp)

/-- VALID with the bridge "whatever is S1 is S2". -/
theorem bridge_valid {B : Type} (Sense1 Sense2 Q : B -> Prop)
    (bridge : forall y, Sense1 y -> Sense2 y) (x : B) (h1 : Sense1 x)
    (principle : forall y, Sense2 y -> Q y) : Q x :=
  principle x (bridge x h1)

end Core.Equivocation

namespace Classics.Cogito

/-! ### A0055 - Kant, first paralogism (substantiality), B410-411

  Kant's syllogism: "That which cannot be cogitated otherwise than as subject, does not exist
  otherwise than as subject, and is therefore substance. A thinking being, considered merely
  as such, cannot be cogitated otherwise than as subject. Therefore it exists also as such,
  that is, as substance." Kant's diagnosis: "Sophisma figurae dictionis", "Thought is taken
  in the two premisses in two totally different senses". In Lean the two senses are two
  predicates (Proofs/Core/Equivocation.lean): `RealSubject x`, x cannot be thought otherwise
  than as subject "as it may be given in intuition" (the major), and `LogicalSubject x`, x
  is the subject "relatively to thought and the unity of consciousness" (the minor). -/

/-- A0055 (VALID, one sense) If "subject" means the same in both premises, the syllogism is
    valid (Barbara). Premises: `major` (whatever can only be thought as subject is a
    substance), `minor` (a thinking being can only be thought as subject). -/
theorem paralogism_univocal_valid {B : Type} (Subject Substance Thinking : B -> Prop)
    (major : forall x, Subject x -> Substance x)
    (minor : forall x, Thinking x -> Subject x) :
    forall x, Thinking x -> Substance x :=
  fun x hx => major x (minor x hx)

/-- A0055 (INVALID, two senses) The major speaks of real subjects, the minor of the logical
    subject of thought. Countermodel: one thinking being, the logical subject of its
    thoughts, not a real subject, not a substance. Both premises hold, the conclusion fails.
    Kant: the conclusion can only be "I can, in cogitating my existence, employ my Ego only
    as the subject of the judgement", an "identical proposition". -/
theorem paralogism_equivocation_invalid :
    (forall x : Unit, (fun _ => False) x -> (fun _ => False) x) /\
    (forall x : Unit, (fun _ => True) x -> (fun _ => True) x) /\
    Not (forall x : Unit, (fun _ => True) x -> (fun _ => False) x) := by
  refine And.intro (fun _ h => h) (And.intro (fun _ h => h) ?_)
  intro h
  exact h () trivial

/-- A0055 (INVALID, the form) The FORM of the paralogism with two senses is invalid: if it were
    valid, the general equivocation form of Proofs/Core/Equivocation.lean would be valid too
    (take the thinking being's predicate as the first sense), and `equivocation_invalid`
    refutes it. The same core theorem is used for the equivocation on "human being" (N5). -/
theorem paralogism_form_invalid :
    Not (forall (B : Type) (RealSubject LogicalSubject Substance Thinking : B -> Prop),
      (forall x, RealSubject x -> Substance x) ->
      (forall x, Thinking x -> LogicalSubject x) ->
      forall x, Thinking x -> Substance x) := by
  intro h
  exact Core.Equivocation.equivocation_invalid
    (fun B Sense1 Sense2 Q x h1 principle =>
      h B Sense2 Sense1 Q Sense1 principle (fun _ hy => hy) x h1)

/-- A0055 (VALID with the bridge) With the bridge "whatever is a logical subject of thought is
    a real subject" the paralogism becomes valid; the bridge is then the premise that
    carries the weight, and it is what Kant denies (B411-412: the concept of a thing that
    exists only as subject "possesses no objective reality" without a permanent intuition).
    Proof: Proofs/Core/Equivocation.lean, `bridge_valid`. -/
theorem paralogism_bridge_valid {B : Type} (RealSubject LogicalSubject Substance Thinking : B -> Prop)
    (major : forall x, RealSubject x -> Substance x)
    (minor : forall x, Thinking x -> LogicalSubject x)
    (bridge : forall x, LogicalSubject x -> RealSubject x) :
    forall x, Thinking x -> Substance x :=
  fun x hx =>
    Core.Equivocation.bridge_valid LogicalSubject RealSubject Substance bridge x (minor x hx) major

theorem paralogism_univocal_valid_twin {B : Type} (Subject Substance Thinking : B -> Prop)
    (major : forall x, Subject x -> Substance x)
    (minor : forall x, Thinking x -> Subject x) :
    forall x, Thinking x -> Substance x := by
  first | assumption | trivial | grind | solve_by_elim [paralogism_univocal_valid] | (apply paralogism_univocal_valid <;> assumption)

theorem paralogism_bridge_valid_twin {B : Type}
    (RealSubject LogicalSubject Substance Thinking : B -> Prop)
    (major : forall x, RealSubject x -> Substance x)
    (minor : forall x, Thinking x -> LogicalSubject x)
    (bridge : forall x, LogicalSubject x -> RealSubject x) :
    forall x, Thinking x -> Substance x := by
  first | assumption | trivial | grind | solve_by_elim [paralogism_bridge_valid] | (apply paralogism_bridge_valid <;> assumption)

-- CONTROL A0055.1 paralogism_bridge_valid: drop premise "bridge", two senses of "subject" (paralogism_equivocation_invalid is a countermodel)
theorem paralogism_control {B : Type}
    (RealSubject LogicalSubject Substance Thinking : B -> Prop)
    (major : forall x, RealSubject x -> Substance x)
    (minor : forall x, Thinking x -> LogicalSubject x) :
    forall x, Thinking x -> Substance x := by
  first | assumption | trivial | grind | solve_by_elim [paralogism_bridge_valid] | (apply paralogism_bridge_valid <;> assumption)

end Classics.Cogito
