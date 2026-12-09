/-
  A0081 (was K54) - Turing in 1939: explosion, the bridge and the hidden contradiction
  Verdict: VALID: classical explosion, from p and not p any q, "the bridge stands" included; VALID: Lewis's derivation, disjunction introduction and disjunctive syllogism give explosion, so dropping the ex falso rule alone does not stop it (Turing, LFM 220); VALID: an explosive calculus with a hidden contradiction derives a falsehood about the bridge (LFM 211)
  Interpretive caveat: Wittgenstein rarely writes premise-conclusion arguments; this is a reconstruction the secondary literature itself gives (Berg Matthiasson 2020; Vanrie 2024, on the 1939 lecture notes), an interpretive choice, and other readings exist.
  Reading: a verdict says what follows from which premises; it does not say which premises to accept, or who is right.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Wittgenstein.lean of the repository (same statements, same proofs);
  the Core declarations they use are inlined from Proofs/Core/Verdicts.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0081.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Core.Verdicts

/-- VALID: the conclusion follows from the premises. -/
def Entails (premises conclusion : Prop) : Prop := premises -> conclusion

/-- INCONSISTENT: the claims, held together, imply False. -/
def Inconsistent (claims : Prop) : Prop := claims -> False

/-- An inconsistent set of claims entails any conclusion whatever ("ex falso"): this is why
    an INCONSISTENT position cannot be used to support anything in particular. -/
theorem inconsistent_entails {claims : Prop} (h : Inconsistent claims) (q : Prop) :
    Entails claims q :=
  fun hc => False.elim (h hc)

end Core.Verdicts

namespace Classics.Wittgenstein

/-! ### A0081 - Turing: the bridge and the hidden contradiction (1939)

  `S`: sentences of a calculus; `D s`: s is derivable in it; `neg`: negation; `or_`:
  disjunction; `holds s`: s is true of the world the calculus is applied to (the bridge). -/

/-- A0081 (VALID) Classical explosion: from p and not p, any q, "the bridge stands" included
    (Core `inconsistent_entails`). "From a contradiction everything would follow" (LFM 209,
    as Wittgenstein states the objection). -/
theorem turing_explosion (p bridge : Prop) (hp : p) (hnp : Not p) : bridge :=
  Core.Verdicts.inconsistent_entails (claims := p /\ Not p) (fun h => h.2 h.1) bridge
    (And.intro hp hnp)

/-- A0081 (VALID) Turing's objection that the ex falso rule cannot simply be dropped (LFM 220,
    as reported by Berg Matthiasson 2020): with disjunction introduction (`or_intro`) and
    disjunctive syllogism (`ds`), any q is derivable from p and not p. The derivation is C. I.
    Lewis's. -/
theorem lewis_explosion {S : Type} (D : S -> Prop) (neg : S -> S) (or_ : S -> S -> S)
    (or_intro : forall p q, D p -> D (or_ p q))
    (ds : forall p q, D (or_ p q) -> D (neg p) -> D q) :
    forall p q, D p -> D (neg p) -> D q :=
  fun p q hp hnp => ds p q (or_intro p q hp) hnp

/-- A0081 (VALID) The bridge (LFM 211: "The real harm will not come in unless there is an
    application, in which case a bridge may fall down"). `explosive`: the calculus derives
    anything from a sentence and its negation; `hidden`: it derives some c and not c, whether
    or not anyone has noticed; `wrong`: some sentence about the bridge is false. Then the
    calculus derives a falsehood: whoever builds on everything derivable builds on it. -/
theorem hidden_contradiction_unsound {S : Type} (D holds : S -> Prop) (neg : S -> S)
    (explosive : forall p q, D p -> D (neg p) -> D q)
    (c : S) (hidden : D c /\ D (neg c))
    (wrong : S) (wrong_false : Not (holds wrong)) :
    exists q, D q /\ Not (holds q) :=
  Exists.intro wrong (And.intro (explosive c wrong hidden.1 hidden.2) wrong_false)

end Classics.Wittgenstein

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Wittgenstein.turing_explosion
#print axioms Classics.Wittgenstein.lewis_explosion
#print axioms Classics.Wittgenstein.hidden_contradiction_unsound
