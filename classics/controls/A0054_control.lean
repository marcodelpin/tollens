/-
  NEGATIVE CONTROL for A0054 (was K27) - Lichtenberg, "es denkt": from "thinking occurs" to "there is a thinker"

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): "there is a thinker" from "thinking occurs" alone; one subject of all thoughts from "every thought has a thinker"; each has a countermodel in the file, same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.QuantifierShift

/-- Invalid direction: "every x has some y" does not give "some y for every x".
    Countermodel: two things, each related only to itself. -/
theorem shift_invalid :
    Not (forall (Q : Bool -> Bool -> Prop),
      (forall a, exists b, Q a b) -> exists b, forall a, Q a b) := by
  intro h
  cases h (fun a b => a = b) (fun a => Exists.intro a rfl) with
  | intro b hb =>
    have ht : true = b := hb true
    have hf : false = b := hb false
    rw [<- hf] at ht
    exact Bool.noConfusion ht

end Core.QuantifierShift

namespace Classics.Cogito

/-! ### A0054 - Lichtenberg: "es denkt", thinking occurs

  Two types: `T`, the thoughts; `S`, the subjects. `thinks s t`: subject s thinks thought t.
  "Thinking occurs" (es denkt) is "there is a thought"; "there is a thinker" is "some subject
  thinks some thought". -/

/-- A0054 (INVALID) From "thinking occurs" to "there is a thinker". Countermodel: one thought
    and NO subject at all (the empty type of subjects). Lichtenberg: "Es denkt, sollte man
    sagen, so wie man sagt: es blitzt" (one should say "it thinks", as one says "it
    lightens"). -/
theorem lichtenberg_invalid :
    (exists _ : Unit, True) /\
    Not (exists (s : Empty) (t : Unit), (fun (_ : Empty) (_ : Unit) => True) s t) := by
  refine And.intro (Exists.intro () trivial) ?_
  intro h
  cases h with
  | intro s _ => exact Empty.elim s

/-- A0054 (VALID with the premise) With `every_thought_has_thinker` (every thought is thought
    by some subject), "thinking occurs" gives "there is a thinker". The premise is decisive:
    `lichtenberg_invalid` is a countermodel without it. -/
theorem lichtenberg_valid_with_thinker {T S : Type} (thinks : S -> T -> Prop)
    (every_thought_has_thinker : forall t, exists s, thinks s t)
    (occurs : exists _ : T, True) :
    exists (s : S) (t : T), thinks s t := by
  cases occurs with
  | intro t _ =>
    cases every_thought_has_thinker t with
    | intro s hs => exact Exists.intro s (Exists.intro t hs)

/-- A0054 (INVALID, quantifier shift) Even with `every_thought_has_thinker`, it does not follow
    that ONE subject thinks every thought (the "I" of "I think" as the single subject of all
    thoughts): "every thought has a thinker" is "forall t, exists s", the single subject is
    "exists s, forall t". Lichtenberg's note does not speak of this step; Russell does (The
    Problems of Philosophy, 1912, ch. 2): that a brown colour is being seen "of course involves
    something (or somebody) which (or who) sees the brown colour; but it does not of itself
    involve that more or less permanent person whom we call 'I'". The step is the quantifier
    shift of Proofs/Core/QuantifierShift.lean, with two thoughts, each thought by a different
    subject. -/
theorem lichtenberg_no_single_subject :
    Not (forall (thinks : Bool -> Bool -> Prop),
      (forall t, exists s, thinks s t) -> exists s, forall t, thinks s t) := by
  intro h
  exact Core.QuantifierShift.shift_invalid (fun Q hQ => h (fun s t => Q t s) hQ)

theorem lichtenberg_valid_with_thinker_twin {T S : Type} (thinks : S -> T -> Prop)
    (every_thought_has_thinker : forall t, exists s, thinks s t)
    (occurs : exists _ : T, True) :
    exists (s : S) (t : T), thinks s t := by
  first | assumption | trivial | grind | solve_by_elim [lichtenberg_valid_with_thinker] | (apply lichtenberg_valid_with_thinker <;> assumption)

-- CONTROL A0054.1 lichtenberg_valid_with_thinker: drop premise "every_thought_has_thinker" (lichtenberg_invalid is a countermodel)
theorem lichtenberg_control {T S : Type} (thinks : S -> T -> Prop)
    (occurs : exists _ : T, True) :
    exists (s : S) (t : T), thinks s t := by
  first | assumption | trivial | grind | solve_by_elim [lichtenberg_valid_with_thinker] | (apply lichtenberg_valid_with_thinker <;> assumption)

-- CONTROL A0054.2 one subject of all thoughts from "every thought has a thinker" (lichtenberg_no_single_subject is a countermodel)
theorem lichtenberg_single_subject_control {T S : Type} (thinks : S -> T -> Prop)
    (every_thought_has_thinker : forall t, exists s, thinks s t)
    (occurs : exists _ : T, True) :
    exists s, forall t, thinks s t := by
  first | assumption | trivial | grind | solve_by_elim [lichtenberg_valid_with_thinker] | (apply lichtenberg_valid_with_thinker <;> assumption)

end Classics.Cogito
