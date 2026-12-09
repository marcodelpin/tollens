/-
  Core - equivocation: two predicates sharing one word.

  An equivocation uses one word in two senses: "human being" as a biological organism and
  as a person with rights; "complete human being" and "human organism". In Lean the two
  senses are simply two different predicates, so the equivocation becomes visible: the
  premise speaks of one, the principle of the other, and nothing connects them.

  Without a BRIDGE premise ("whatever is S1 is S2") the argument is INVALID
  (`equivocation_invalid`); with it, it is VALID (`bridge_valid`), and the bridge is then
  the premise that carries the weight and must be argued for. Likewise, lacking one sense
  does not entail lacking the other (`senses_independent`).

  Used by: Abortion/Abortion.lean (A6), Abortion/NotYetHuman.lean (N5), Classics/Cogito.lean (A0055, Kant's first
  paralogism: "subject" in two senses), Abortion/Phase2UniversalRights.lean (U1: "human being" and the
  criterion of a universal rule) and Abortion/Phase2Equality.lean (EQ3: "human being" and "person"),
  both without a bridge.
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

/-- INVALID: lacking the second sense does not entail lacking the first. Countermodel: one
    thing, S1 but not S2. -/
theorem senses_independent :
    Not (forall (B : Type) (Sense1 Sense2 : B -> Prop) (x : B),
      Not (Sense2 x) -> Not (Sense1 x)) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () (fun hp => hp) trivial

end Core.Equivocation
