/-
  NEGATIVE CONTROL for A0129 - the scope of the exemption after publication: aid without life-sustaining treatment, or without the verification, stays punishable

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise weakened, or a
  claim that a model declared above refutes. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Rulings.Cappato

/-- A0129 (VALID) The scope of the exemption, for aid given after the publication of 242/2019:
    art. 580 c.p. as it reads after that ruling (par. 8 and operative part) leaves aid unpunished
    only when the four conditions hold, the decision was formed autonomously and freely, the aid
    was given in the manner provided by artt. 1 and 2 of law n. 219/2017, and a public structure
    of the national health service verified the conditions and the manner of execution (after
    the opinion of the ethics committee). So aid given after publication to a person not kept
    alive by life-sustaining treatment stays punishable, and so does aid given after publication
    without the verification. For earlier facts the ruling accepts safeguards substantially
    equivalent to these (par. 7); they are not formalized. Read for a suicide that takes place;
    the other elements of the offence are left out, and so are later decisions on art. 580. -/
theorem exemption_scope {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (FreelyFormed ByLaw219 Verified After Aided Punishable : P -> Prop)
    -- amended [legal premise] art. 580 c.p. (F0158) as amended by 242/2019, par. 8 and operative part (F0156), for aid given after the publication of the ruling (After p): aid to suicide is punishable unless the four conditions, a decision formed autonomously and freely (FreelyFormed p), the manner of artt. 1 and 2 of law n. 219/2017 (ByLaw219 p) and the verification by a public health structure (Verified p) all hold
    (amended : forall p, After p -> Aided p ->
      Not (((Irreversible p /\ Intolerable p /\ Sustained p /\ Capable p) /\ FreelyFormed p /\ ByLaw219 p) /\
        Verified p) -> Punishable p) :
    (forall p, After p -> Aided p -> Not (Sustained p) -> Punishable p) /\
      (forall p, After p -> Aided p -> Not (Verified p) -> Punishable p) :=
  And.intro (fun p ht ha hs => amended p ht ha (fun h => hs h.1.1.2.2.1))
    (fun p ht ha hv => amended p ht ha (fun h => hv h.2))

theorem exemption_scope_twin {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (FreelyFormed ByLaw219 Verified After Aided Punishable : P -> Prop)
    -- amended [legal premise] art. 580 c.p. (F0158) as amended by 242/2019, par. 8 and operative part (F0156), for aid given after the publication of the ruling (After p): aid to suicide is punishable unless the four conditions, a decision formed autonomously and freely (FreelyFormed p), the manner of artt. 1 and 2 of law n. 219/2017 (ByLaw219 p) and the verification by a public health structure (Verified p) all hold
    (amended : forall p, After p -> Aided p ->
      Not (((Irreversible p /\ Intolerable p /\ Sustained p /\ Capable p) /\ FreelyFormed p /\ ByLaw219 p) /\
        Verified p) -> Punishable p) :
    (forall p, After p -> Aided p -> Not (Sustained p) -> Punishable p) /\
      (forall p, After p -> Aided p -> Not (Verified p) -> Punishable p) :=
  And.intro (fun p ht ha hs => amended p ht ha (fun h => hs h.1.1.2.2.1))
    (fun p ht ha hv => amended p ht ha (fun h => hv h.2))

-- CONTROL A0129.1 exemption_scope: the verification by a public health structure dropped from "amended" (replaced by True)
theorem exemption_scope_control {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (FreelyFormed ByLaw219 Verified After Aided Punishable : P -> Prop)
    (amended : forall p, After p -> Aided p ->
      Not (((Irreversible p /\ Intolerable p /\ Sustained p /\ Capable p) /\ FreelyFormed p /\ ByLaw219 p) /\
        True) -> Punishable p) :
    (forall p, After p -> Aided p -> Not (Sustained p) -> Punishable p) /\
      (forall p, After p -> Aided p -> Not (Verified p) -> Punishable p) :=
  And.intro (fun p ht ha hs => amended p ht ha (fun h => hs h.1.1.2.2.1))
    (fun p ht ha hv => amended p ht ha (fun h => hv h.2))


end Rulings.Cappato
