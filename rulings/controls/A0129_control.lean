/-
  NEGATIVE CONTROL for A0129 - the scope of the exemption after publication: aid without life-sustaining treatment, or without the verification, stays punishable

  Part 1 (before the first "-- CONTROL A0129.1 exemption_scope: the verification by a public health structure dropped from "amended" (replaced by True)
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
