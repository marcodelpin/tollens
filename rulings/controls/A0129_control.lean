/-
  NEGATIVE CONTROL for A0129 - the scope of the exemption: aid without life-sustaining treatment, or without the verification, stays punishable

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise weakened, or a
  claim that a model declared above refutes. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Rulings.Cappato

/-- A0129 (VALID) The scope of the exemption: art. 580 c.p. as it reads after 242/2019 punishes
    aid unless the four conditions AND the verification by a public structure of the national
    health service (after the opinion of the ethics committee) both hold. So aid to a person
    not kept alive by life-sustaining treatment stays punishable, and so does aid without the
    verification. Read for a suicide that takes place; the other elements of the offence are
    left out. -/
theorem exemption_scope {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (Verified Aided Punishable : P -> Prop)
    -- amended [legal premise] art. 580 c.p. (F0158) as amended by 242/2019, par. 8 (F0156): aid to suicide is punishable unless the four conditions and the verification by a public health structure all hold
    (amended : forall p, Aided p ->
      Not ((Irreversible p /\ Intolerable p /\ Sustained p /\ Capable p) /\ Verified p) -> Punishable p) :
    (forall p, Aided p -> Not (Sustained p) -> Punishable p) /\
      (forall p, Aided p -> Not (Verified p) -> Punishable p) :=
  And.intro (fun p ha hs => amended p ha (fun h => hs h.1.2.2.1))
    (fun p ha hv => amended p ha (fun h => hv h.2))

theorem exemption_scope_twin {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (Verified Aided Punishable : P -> Prop)
    -- amended [legal premise] art. 580 c.p. (F0158) as amended by 242/2019, par. 8 (F0156): aid to suicide is punishable unless the four conditions and the verification by a public health structure all hold
    (amended : forall p, Aided p ->
      Not ((Irreversible p /\ Intolerable p /\ Sustained p /\ Capable p) /\ Verified p) -> Punishable p) :
    (forall p, Aided p -> Not (Sustained p) -> Punishable p) /\
      (forall p, Aided p -> Not (Verified p) -> Punishable p) :=
  And.intro (fun p ha hs => amended p ha (fun h => hs h.1.2.2.1))
    (fun p ha hv => amended p ha (fun h => hv h.2))

-- CONTROL A0129.1 exemption_scope: the verification by a public health structure dropped from "amended" (replaced by True)
theorem exemption_scope_control {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (Verified Aided Punishable : P -> Prop)
    (amended : forall p, Aided p ->
      Not ((Irreversible p /\ Intolerable p /\ Sustained p /\ Capable p) /\ True) -> Punishable p) :
    (forall p, Aided p -> Not (Sustained p) -> Punishable p) /\
      (forall p, Aided p -> Not (Verified p) -> Punishable p) :=
  And.intro (fun p ha hs => amended p ha (fun h => hs h.1.2.2.1))
    (fun p ha hv => amended p ha (fun h => hv h.2))

end Rulings.Cappato
