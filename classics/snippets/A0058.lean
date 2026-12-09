/-
  A0058 (was K31) - Contradiction: explosion in classical logic, no explosion in Priest's LP
  Verdict: VALID: in classical logic p and not p entail any q (explosion); CONSISTENT: in LP (three values, t and b designated) p = b, q = f makes p and not p designated and q not (the countermodel published in SEP, Paraconsistent Logic, Sec. 3.6); VALID: without the value b explosion holds again
  Interpretive caveat: most of Hegel is not written as premise-conclusion arguments; this is one reconstruction from the secondary literature, an interpretive choice, and other readings exist. Reading Hegel as a dialetheist is Priest's interpretation; Wandschneider, Inoue and Duesing deny that his contradictions are logical ones.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Hegel.lean of the repository (same statements, same proofs);
  the shared definitions they use are inlined from Proofs/Core/Verdicts.lean and Proofs/Core/Paraconsistent.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0058.lean` (or paste the file in https://live.lean-lang.org).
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

namespace Core.Paraconsistent

/-- The three values of LP. -/
inductive LP where
  | t
  | b
  | f

/-- LP negation: swaps true and false, fixes "both". -/
def LP.neg : LP -> LP
  | LP.t => LP.f
  | LP.b => LP.b
  | LP.f => LP.t

/-- LP conjunction: the lesser value in the order f < b < t. -/
def LP.conj : LP -> LP -> LP
  | LP.t, y => y
  | LP.b, LP.t => LP.b
  | LP.b, LP.b => LP.b
  | LP.b, LP.f => LP.f
  | LP.f, _ => LP.f

/-- Designated values: true only, or both. -/
def LP.designated : LP -> Prop
  | LP.t => True
  | LP.b => True
  | LP.f => False

end Core.Paraconsistent

namespace Classics.Hegel

open Core.Paraconsistent

/-! ### A0058 - Contradiction: explosion in classical logic, none in LP

  Hegel: "Alle Dinge sind an sich selbst widersprechend"; motion is "der daseyende
  Widerspruch selbst". Popper's objection (as reported by the SEP): a true contradiction
  entails every claim, so a theory that admits one rules out nothing. Priest's reply: that
  inference presupposes that nothing is both true and false. LP below: three values, `t`
  (true only), `b` (both true and false), `f` (false only); `t` and `b` are designated (the
  values valid inferences preserve); negation swaps `t` and `f` and fixes `b`. The semantics is
  in Proofs/Core/Paraconsistent.lean (shared with A0081-A0082). -/

/-- A0058 (VALID) Explosion in classical logic (Lean's own): from p and not p, any q. It is
    `inconsistent_entails` of Proofs/Core/Verdicts.lean. -/
theorem explosion_classical (p q : Prop) (hp : p) (hnp : Not p) : q :=
  Core.Verdicts.inconsistent_entails (claims := p /\ Not p) (fun h => h.2 h.1) q (And.intro hp hnp)

/-- In two-valued semantics no sentence and its negation are both true. -/
theorem bivalent_no_contradiction (v : Bool) : Not (v = true /\ (!v) = true) := by
  cases v with
  | false => intro h; exact Bool.noConfusion h.1
  | true => intro h; exact Bool.noConfusion h.2

/-- A0058 (CONSISTENT, the LP countermodel to explosion) Valuation p := b, q := f: p and not p are
    both designated, q is not. A contradiction holds without everything holding. This is the
    countermodel published in SEP "Paraconsistent Logic" (Sec. 3.6): "we assign b to p and f
    to q". -/
theorem lp_contradiction_without_explosion :
    LP.designated LP.b /\ LP.designated (LP.neg LP.b) /\ Not (LP.designated LP.f) :=
  And.intro trivial (And.intro trivial (fun h => h))

/-- A0058 The conjunction "p and not p" itself is designated when p is b. -/
theorem lp_contradiction_designated : LP.designated (LP.conj LP.b (LP.neg LP.b)) :=
  trivial

/-- A0058 (VALID with the premise "no gluts") If p takes only the classical values t or f, then
    p and not p are never both designated: explosion holds vacuously. The premise `no_glut`
    is decisive (`lp_contradiction_without_explosion` drops it): this is Priest's point that
    Popper's argument presupposes the law of non-contradiction. -/
theorem lp_explodes_without_gluts (p : LP) (q : Prop) (no_glut : Not (p = LP.b))
    (hp : LP.designated p) (hnp : LP.designated (LP.neg p)) : q := by
  cases p with
  | t => exact False.elim hnp
  | b => exact False.elim (no_glut rfl)
  | f => exact False.elim hp

end Classics.Hegel

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Hegel.explosion_classical
#print axioms Classics.Hegel.bivalent_no_contradiction
#print axioms Classics.Hegel.lp_contradiction_without_explosion
#print axioms Classics.Hegel.lp_contradiction_designated
#print axioms Classics.Hegel.lp_explodes_without_gluts
