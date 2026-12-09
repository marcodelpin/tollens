/-
  Core - the paraconsistent logic LP (Priest's "logic of paradox").

  Three values: `t` (true only), `b` (both true and false), `f` (false only). The designated
  values, those that valid inferences must preserve, are `t` and `b`. Negation swaps `t` and
  `f` and fixes `b`; conjunction takes the lesser and disjunction the greater value in the
  order f < b < t (SEP "Paraconsistent Logic", Sec. 3.6). An inference is LP-valid when every
  valuation that designates the premises designates the conclusion. Restricted to `t` and `f`
  the tables are the classical ones.

  Two facts about LP do the work in the classic arguments that use it:

  - explosion fails: with p := b and q := f, "p" and "not p" are designated and q is not
    (`glut_without_explosion`). This is the countermodel to Popper's objection to Hegel (A0058)
    and the model of Wittgenstein's "don't draw any conclusions from a contradiction" (A0082);
  - disjunction introduction is LP-valid (`disj_intro`) but disjunctive syllogism is not
    (`disjunctive_syllogism_fails`, the same valuation). So the derivation of an arbitrary q
    from p and not p through "p or q" (C. I. Lewis's, the route of Turing's objection, A0081)
    needs the one rule LP gives up.

  Nothing here says whether any sentence is both true and false: that is a premise of the
  argument that uses LP.
-/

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

/-- LP disjunction: the greater value in the order f < b < t. -/
def LP.disj : LP -> LP -> LP
  | LP.t, _ => LP.t
  | LP.b, LP.t => LP.t
  | LP.b, LP.b => LP.b
  | LP.b, LP.f => LP.b
  | LP.f, y => y

/-- Designated values: true only, or both. -/
def LP.designated : LP -> Prop
  | LP.t => True
  | LP.b => True
  | LP.f => False

/-- Explosion fails in LP: with p := b and q := f, p and not p are designated, q is not. -/
theorem glut_without_explosion :
    LP.designated LP.b /\ LP.designated (LP.neg LP.b) /\ Not (LP.designated LP.f) :=
  And.intro trivial (And.intro trivial (fun h => h))

/-- Disjunction introduction is LP-valid: if p is designated, so is "p or q". -/
theorem disj_intro (p q : LP) (hp : LP.designated p) : LP.designated (LP.disj p q) := by
  cases p with
  | t => exact trivial
  | b => cases q with
    | t => exact trivial
    | b => exact trivial
    | f => exact trivial
  | f => exact False.elim hp

/-- Disjunctive syllogism is not LP-valid: with p := b and q := f, "p or q" and "not p" are
    designated and q is not. -/
theorem disjunctive_syllogism_fails :
    LP.designated (LP.disj LP.b LP.f) /\ LP.designated (LP.neg LP.b) /\
    Not (LP.designated LP.f) :=
  And.intro trivial (And.intro trivial (fun h => h))

/-- Without gluts LP behaves classically: if p is not b, then p and not p are never both
    designated. -/
theorem no_glut_no_contradiction (p : LP) (no_glut : Not (p = LP.b))
    (hp : LP.designated p) (hnp : LP.designated (LP.neg p)) : False := by
  cases p with
  | t => exact hnp
  | b => exact no_glut rfl
  | f => exact hp

end Core.Paraconsistent
