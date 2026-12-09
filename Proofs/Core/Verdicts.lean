/-
  Core - the verdict vocabulary.

  Every argument in this repository receives one of four verdicts. None of them is a new
  logical notion: each one is the SHAPE of a Lean statement, and this file gives the four
  shapes a name and proves the facts that make them mean what the pages say they mean.

  - VALID: a proof of "premises -> conclusion". The premises are the hypotheses of the
    theorem, each with its own name.
  - INVALID: a countermodel, i.e. one interpretation in which every premise holds and the
    conclusion fails. One countermodel refutes the argument FORM (`countermodel_refutes`).
  - INCONSISTENT: a proof of "claims -> False". At least one claim must be given up
    (`inconsistent_and`), and the claims entail anything at all (`inconsistent_entails`).
  - CONSISTENT: a model, i.e. one interpretation in which every claim holds. A model shows
    that no proof of False exists from those claims (`model_refutes_inconsistency`); it says
    nothing about whether the claims are TRUE.

  The argument files state their theorems directly in these shapes (a theorem with named
  premises, a conjunction "premises /\ Not conclusion" over a concrete model, a theorem
  ending in `False`, a structure built from a model); the definitions below are the names
  the pages use for them.
-/

namespace Core.Verdicts

/-- VALID: the conclusion follows from the premises. -/
def Entails (premises conclusion : Prop) : Prop := premises -> conclusion

/-- INVALID, witnessed: in this interpretation the premises hold and the conclusion fails. -/
def Countermodel (premises conclusion : Prop) : Prop := premises /\ Not conclusion

/-- INCONSISTENT: the claims, held together, imply False. -/
def Inconsistent (claims : Prop) : Prop := claims -> False

/-- CONSISTENT, witnessed: `i` is an interpretation in which the claims all hold. -/
def Model {I : Type} (claims : I -> Prop) (i : I) : Prop := claims i

/-- One countermodel refutes the form: if the premises hold and the conclusion fails in the
    interpretation `i`, it is false that the premises entail the conclusion in EVERY
    interpretation. This is why a single small model is enough for an INVALID verdict. -/
theorem countermodel_refutes {I : Type} (premises conclusion : I -> Prop) (i : I)
    (h : Countermodel (premises i) (conclusion i)) :
    Not (forall j, Entails (premises j) (conclusion j)) :=
  fun hall => h.2 (hall i h.1)

/-- An inconsistent set of claims entails any conclusion whatever ("ex falso"): this is why
    an INCONSISTENT position cannot be used to support anything in particular. -/
theorem inconsistent_entails {claims : Prop} (h : Inconsistent claims) (q : Prop) :
    Entails claims q :=
  fun hc => False.elim (h hc)

/-- Two claims are inconsistent together exactly when the first excludes the second: at
    least one of them must fall, and logic does not say which. -/
theorem inconsistent_and {p q : Prop} : Inconsistent (p /\ q) <-> (p -> Not q) :=
  Iff.intro (fun h hp hq => h (And.intro hp hq)) (fun h hpq => h hpq.1 hpq.2)

/-- A model refutes inconsistency: if the claims hold in the interpretation `i`, no proof
    can derive False from them in every interpretation. -/
theorem model_refutes_inconsistency {I : Type} (claims : I -> Prop) (i : I)
    (h : Model claims i) : Not (forall j, Inconsistent (claims j)) :=
  fun hall => hall i h

/-- Adding premises never breaks a proof (monotonicity): a VALID argument stays VALID with
    extra premises. It is the reason a verdict can be overturned only by REMOVING or
    REJECTING a premise, never by adding one. -/
theorem entails_weaken {p q r : Prop} (h : Entails p q) : Entails (p /\ r) q :=
  fun hpr => h hpr.1

end Core.Verdicts
