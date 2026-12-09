/-
  NEGATIVE CONTROL for A0081 (was K54) - Turing in 1939: explosion, the bridge and the hidden contradiction

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): turing_explosion without "hnp"; lewis_explosion without "ds" (LP is a countermodel, A0082); hidden_contradiction_unsound without "explosive" (A0082) and without "hidden"; same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

theorem turing_explosion_twin (p bridge : Prop) (hp : p) (hnp : Not p) : bridge := by
  first | assumption | trivial | grind | solve_by_elim [turing_explosion] | (apply turing_explosion <;> assumption)

theorem lewis_explosion_twin {S : Type} (D : S -> Prop) (neg : S -> S) (or_ : S -> S -> S)
    (or_intro : forall p q, D p -> D (or_ p q))
    (ds : forall p q, D (or_ p q) -> D (neg p) -> D q) :
    forall p q, D p -> D (neg p) -> D q := by
  first | assumption | trivial | grind | solve_by_elim [lewis_explosion] | (apply lewis_explosion <;> assumption)

theorem hidden_contradiction_unsound_twin {S : Type} (D holds : S -> Prop) (neg : S -> S)
    (explosive : forall p q, D p -> D (neg p) -> D q)
    (c : S) (hidden : D c /\ D (neg c))
    (wrong : S) (wrong_false : Not (holds wrong)) :
    exists q, D q /\ Not (holds q) := by
  first | assumption | trivial | grind | solve_by_elim [hidden_contradiction_unsound] | (apply hidden_contradiction_unsound <;> assumption)

-- CONTROL A0081.1 turing_explosion: drop premise "hnp" (no contradiction)
theorem hnp_control (p bridge : Prop) (hp : p) : bridge := by
  first | assumption | trivial | grind | solve_by_elim [turing_explosion] | (apply turing_explosion <;> assumption)

-- CONTROL A0081.2 lewis_explosion: drop premise "ds" (LP: lewis_route_blocked, A0082)
theorem ds_control {S : Type} (D : S -> Prop) (neg : S -> S) (or_ : S -> S -> S)
    (or_intro : forall p q, D p -> D (or_ p q)) :
    forall p q, D p -> D (neg p) -> D q := by
  first | assumption | trivial | grind | solve_by_elim [lewis_explosion] | (apply lewis_explosion <;> assumption)

-- CONTROL A0081.3 hidden_contradiction_unsound: drop premise "explosive" (LP: contradiction_without_triviality, A0082)
theorem explosive_control {S : Type} (D holds : S -> Prop) (neg : S -> S)
    (c : S) (hidden : D c /\ D (neg c))
    (wrong : S) (wrong_false : Not (holds wrong)) :
    exists q, D q /\ Not (holds q) := by
  first | assumption | trivial | grind | solve_by_elim [hidden_contradiction_unsound] | (apply hidden_contradiction_unsound <;> assumption)

-- CONTROL A0081.4 hidden_contradiction_unsound: drop premise "hidden" (a consistent calculus)
theorem hidden_control {S : Type} (D holds : S -> Prop) (neg : S -> S)
    (explosive : forall p q, D p -> D (neg p) -> D q)
    (wrong : S) (wrong_false : Not (holds wrong)) :
    exists q, D q /\ Not (holds q) := by
  first | assumption | trivial | grind | solve_by_elim [hidden_contradiction_unsound] | (apply hidden_contradiction_unsound <;> assumption)

end Classics.Wittgenstein
