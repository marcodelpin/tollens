/-
  A0129 - the scope of the exemption: aid without life-sustaining treatment, or without the verification, stays punishable
  Verdict: VALID

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Rulings/Cappato.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE, nor that it is a faithful reading of the ruling: every premise is
  declared, its comment says what it means and where it is taken from (F0156 sentenza
  n. 242/2019, F0157 ordinanza n. 207/2018, F0158 art. 580 c.p., F0159 law n. 219/2017).
  Check: `lean rulings/snippets/A0129.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Rulings.Cappato

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Rulings.Cappato.exemption_scope
