/-
  A0082 (was K55) - Wittgenstein in 1939: "don't draw any conclusions from a contradiction"
  Verdict: CONSISTENT: in LP a sentence and its negation are designated and the false bridge sentence is not, so the explosive premise of A0081 fails; CONSISTENT: in LP disjunction introduction holds and disjunctive syllogism fails, so Lewis's route (A0081) is blocked; VALID: where a sentence is not both true and false LP behaves classically
  Interpretive caveat: Wittgenstein rarely writes premise-conclusion arguments; this is a reconstruction the secondary literature itself gives (Berg Matthiasson 2020; Vanrie 2024, on the 1939 lecture notes), an interpretive choice, and other readings exist.
  Reading: a verdict says what follows from which premises; it does not say which premises to accept, or who is right.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Wittgenstein.lean of the repository (same statements, same proofs);
  the Core declarations they use are inlined from Proofs/Core/Paraconsistent.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0082.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

namespace Classics.Wittgenstein

open Core.Paraconsistent

/-! ### A0082 - Wittgenstein: "don't draw any conclusions from a contradiction"

  The calculus read in LP (Core): `D s` is "s is designated". A sentence about the
  contradiction gets the value `b`; the false sentence about the bridge gets `f`. -/

/-- A0082 (CONSISTENT) "Well then, don't draw any conclusions from a contradiction; make that a
    rule" (LFM 209). In LP a sentence and its negation are designated and the false bridge
    sentence is not: the explosive premise of A0081 fails (Core `glut_without_explosion`). -/
theorem contradiction_without_triviality :
    LP.designated LP.b /\ LP.designated (LP.neg LP.b) /\ Not (LP.designated LP.f) /\
    Not (forall p q : LP, LP.designated p -> LP.designated (LP.neg p) -> LP.designated q) :=
  And.intro glut_without_explosion.1 (And.intro glut_without_explosion.2.1
    (And.intro glut_without_explosion.2.2
      (fun h => glut_without_explosion.2.2
        (h LP.b LP.f glut_without_explosion.1 glut_without_explosion.2.1))))

/-- A0082 (CONSISTENT) Lewis's route is blocked in LP: disjunction introduction holds and
    disjunctive syllogism fails (Core `disj_intro`, `disjunctive_syllogism_fails`). The
    "standard response" to Turing's first objection, "the possibility of paraconsistent logics
    that are well-behaved in this respect" (Berg Matthiasson 2020). -/
theorem lewis_route_blocked :
    (forall p q : LP, LP.designated p -> LP.designated (LP.disj p q)) /\
    Not (forall p q : LP, LP.designated (LP.disj p q) -> LP.designated (LP.neg p) ->
      LP.designated q) :=
  And.intro disj_intro
    (fun h => disjunctive_syllogism_fails.2.2
      (h LP.b LP.f disjunctive_syllogism_fails.1 disjunctive_syllogism_fails.2.1))

/-- A0082 (VALID) Where there is no contradiction, nothing changes: a sentence that is not `b`
    is never designated together with its negation (Core `no_glut_no_contradiction`). -/
theorem classical_where_consistent (p : LP) (no_glut : Not (p = LP.b))
    (hp : LP.designated p) (hnp : LP.designated (LP.neg p)) : False :=
  no_glut_no_contradiction p no_glut hp hnp

end Classics.Wittgenstein

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Wittgenstein.contradiction_without_triviality
#print axioms Classics.Wittgenstein.lewis_route_blocked
#print axioms Classics.Wittgenstein.classical_where_consistent
