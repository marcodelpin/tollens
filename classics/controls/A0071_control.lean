/-
  NEGATIVE CONTROL for A0071 (was K44) - Russell's replies to Copleston: the universe is just there; necessity belongs to propositions

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the totality's reason in the model of russell_just_there, the positive forms of the two invalid steps, and russell_reading_inconsistent without "logical_space" (copleston_factual_necessity is a model); same generic proof.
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

namespace Classics.Contingency

/-- x is contingent: there is a possible world at which it does not exist. -/
def Contingent {D W : Type} (Ex : D -> W -> Prop) (x : D) : Prop := exists w, Not (Ex x w)

/-- A0070 (VALID) Copleston, the totality reading (p. 134; SEP Sec. 5.1, premises 1-7):
    `something_contingent` (premise 1: "we know that there are at least some beings in the
    world which do not contain in themselves the reason for their existence"); `psr_whole`
    (premise 2 applied to the totality: "this reason, the totality of objects, must have a
    reason external to itself"; if there are contingent beings, one being is the reason of all
    of them); `no_self_reason` (premise 3: a contingent being does not contain in itself the
    reason for its existence). Conclusion: a being that is not contingent, "which cannot
    not-exist", is the reason of every contingent being. The reason of the whole, if
    contingent, would be among the things it explains, and so its own reason. -/
theorem copleston_valid {D W : Type} (Ex : D -> W -> Prop) (reason : D -> D -> Prop)
    (something_contingent : exists x, Contingent Ex x)
    (psr_whole : (exists x, Contingent Ex x) -> exists r, forall x, Contingent Ex x -> reason r x)
    (no_self_reason : forall x, Contingent Ex x -> Not (reason x x)) :
    exists r, Not (Contingent Ex r) /\ forall x, Contingent Ex x -> reason r x := by
  cases psr_whole something_contingent with
  | intro r hr => exact Exists.intro r (And.intro (fun hc => no_self_reason r hc (hr r hc)) hr)

/-! ### A0071 - Russell's replies

  Same vocabulary as A0070 (`Contingent`, `reason`). -/

/-- A0071 (a) (CONSISTENT) "the universe is just there, and that's all" (p. 140); "the concept
    of cause is not applicable to the total" (p. 140). Model: beings and worlds are the natural
    numbers, n exists at every world except n (so every being is contingent), the reason of n
    is n + 1. Then: something contingent exists, every contingent being has a reason in another
    (`psr_parts`, a choice of the model: Russell grants only that to ask what explains a
    particular object is "quite all right if you mean by explaining it, simply finding a cause
    for it", p. 139, and says of the scientist "He does not assume that everything has a
    cause", p. 142), no contingent being is its own reason; and no being is the reason of all of
    them (`psr_whole` fails), and no being is non-contingent. The reply rejects `psr_whole`. -/
theorem russell_just_there :
    let Ex := fun (x w : Nat) => Not (x = w)
    let reason := fun (y x : Nat) => y = x + 1
    (exists x, Contingent Ex x) /\
    (forall x, Contingent Ex x -> exists y, reason y x) /\
    (forall x, Contingent Ex x -> Not (reason x x)) /\
    Not (exists r, forall x, Contingent Ex x -> reason r x) /\
    (forall x, Contingent Ex x) := by
  have hc : forall x : Nat, exists w, Not (Not (x = w)) := fun x => Exists.intro x (fun h => h rfl)
  refine And.intro (Exists.intro 0 (hc 0)) (And.intro (fun x _ => Exists.intro (x + 1) rfl)
    (And.intro (fun x _ h => Nat.succ_ne_self x h.symm) (And.intro ?_ hc)))
  intro h
  cases h with
  | intro r hr =>
    have h0 : r = 0 + 1 := hr 0 (hc 0)
    have h1 : r = 1 + 1 := hr 1 (hc 1)
    rw [h0] at h1
    exact absurd h1 (by decide)

/-- A0071 (a) (INVALID) "Every man who exists has a mother, and it seems to me your argument is
    that therefore the human race must have a mother, but obviously the human race hasn't a
    mother - that's a different logical sphere" (p. 140). From "each has a mother (a reason)"
    to "one mother (one reason) of all": the quantifier shift of Core, invalid by a
    countermodel with two individuals each the mother of itself only. SEP, Sec. 5.2, calls
    Russell's charge the fallacy of composition (A0035, Hume's twenty particles). Copleston
    denies that he argues this way (p. 140): `psr_whole` is his premise, not a consequence of
    `psr_parts`. -/
theorem russell_mother_invalid :
    Not (forall (mother : Bool -> Bool -> Prop),
      (forall x, exists y, mother y x) -> exists y, forall x, mother y x) :=
  fun h => Core.QuantifierShift.shift_invalid (fun Q hQ => h (fun y x => Q x y) hQ)

/-- A0071 (a) (INVALID) Copleston's rejoinder (p. 140): the series "can't be necessary since
    each member is contingent, and we've agreed that the total is no reality apart from its
    members". With the totality existing at a world when some member exists there, from "each
    member fails to exist at some world" it does not follow that "at some world no member
    exists": countermodel, two beings and two worlds, each being exists exactly at its own
    world. It is the step of the Tertia via (A0034, `tertia_step_invalid`), and the objection of
    Rowe 1975 to Clarke's similar argument (SEP, Sec. 5.2). -/
theorem copleston_whole_contingent_invalid :
    (forall x : Bool, Contingent (fun (x w : Bool) => x = w) x) /\
    Not (exists w : Bool, forall x : Bool, Not (x = w)) := by
  refine And.intro (fun x => Exists.intro (!x) (by cases x <;> decide)) ?_
  intro h
  cases h with
  | intro w hw => exact hw w rfl

/-- A0071 (b) (VALID) Russell (pp. 134-135): "The word 'necessary' I should maintain, can only
    be applied significantly to propositions. And, in fact, only to such as are analytic";
    "I could only admit a necessary being if there were a being whose existence it is
    self-contradictory to deny". With necessity as logical necessity, the worlds are all the
    logically possible combinations of existing things (`logical_space`: for every
    combination S there is a world at which exactly the things in S exist); then the empty
    combination is a world, and every being is contingent. -/
theorem russell_no_necessary_being {D W : Type} (Ex : D -> W -> Prop)
    (logical_space : forall S : D -> Prop, exists w, forall x, Ex x w <-> S x) :
    forall x, Contingent Ex x := by
  intro x
  cases logical_space (fun _ => False) with
  | intro w hw => exact Exists.intro w (fun h => (hw x).1 h)

/-- A0071 (b) (INCONSISTENT) Copleston's premises (A0070, totality reading) with Russell's space
    of logically possible worlds imply False: `copleston_valid` gives a non-contingent being,
    `russell_no_necessary_being` makes every being contingent. At least one premise must go:
    Russell keeps the existence of contingent beings and denies `psr_whole` ("I see no reason
    whatsoever to suppose that the total has any cause whatsoever", p. 139); Copleston
    denies `logical_space` (`copleston_factual_necessity`). -/
theorem russell_reading_inconsistent {D W : Type} (Ex : D -> W -> Prop) (reason : D -> D -> Prop)
    (something_contingent : exists x, Contingent Ex x)
    (psr_whole : (exists x, Contingent Ex x) -> exists r, forall x, Contingent Ex x -> reason r x)
    (no_self_reason : forall x, Contingent Ex x -> Not (reason x x))
    (logical_space : forall S : D -> Prop, exists w, forall x, Ex x w <-> S x) : False := by
  cases copleston_valid Ex reason something_contingent psr_whole no_self_reason with
  | intro r hr => exact hr.1 (russell_no_necessary_being Ex logical_space r)

/-- A0071 (b) (CONSISTENT) Copleston's reading: "To say that a necessary being is a being that
    must exist and cannot not-exist has for me a definite meaning" (p. 137); the SEP (Sec.
    5.5) reports that the argument "need not invoke absolute or logical necessity but rather
    factual necessity". Model: two beings, `true` (the necessary being) and `false`; two
    worlds; `true` exists at both, `false` only at world `true`; the reason of every being is
    `true`. All three premises of `copleston_valid` hold, and `logical_space` fails (no world
    lacks `true`). -/
theorem copleston_factual_necessity :
    let Ex := fun (x w : Bool) => x = true \/ w = true
    let reason := fun (y _ : Bool) => y = true
    (exists x, Contingent Ex x) /\
    ((exists x, Contingent Ex x) -> exists r, forall x, Contingent Ex x -> reason r x) /\
    (forall x, Contingent Ex x -> Not (reason x x)) /\
    Not (forall S : Bool -> Prop, exists w, forall x, Ex x w <-> S x) := by
  have hcf : exists w : Bool, Not (false = true \/ w = true) :=
    Exists.intro false (fun h => h.elim Bool.noConfusion Bool.noConfusion)
  refine And.intro (Exists.intro false hcf) (And.intro (fun _ => Exists.intro true (fun _ _ => rfl))
    (And.intro ?_ ?_))
  case refine_1 =>
    intro x hx
    cases x
    case false => exact Bool.noConfusion
    case true =>
      cases hx with
      | intro w hw => exact absurd (Or.inl rfl) hw
  case refine_2 =>
    intro h
    cases h (fun _ => False) with
    | intro w hw => exact (hw true).1 (Or.inl rfl)

theorem russell_no_necessary_being_twin {D W : Type} (Ex : D -> W -> Prop)
    (logical_space : forall S : D -> Prop, exists w, forall x, Ex x w <-> S x) :
    forall x, Contingent Ex x := by
  first | assumption | trivial | grind | solve_by_elim [russell_no_necessary_being] | (apply russell_no_necessary_being <;> assumption)

theorem russell_reading_inconsistent_twin {D W : Type} (Ex : D -> W -> Prop) (reason : D -> D -> Prop)
    (something_contingent : exists x, Contingent Ex x)
    (psr_whole : (exists x, Contingent Ex x) -> exists r, forall x, Contingent Ex x -> reason r x)
    (no_self_reason : forall x, Contingent Ex x -> Not (reason x x))
    (logical_space : forall S : D -> Prop, exists w, forall x, Ex x w <-> S x) : False := by
  first | assumption | trivial | grind | solve_by_elim [russell_reading_inconsistent] | (apply russell_reading_inconsistent <;> assumption)

-- CONTROL A0071.1 the totality has a reason in the model of russell_just_there
theorem just_there_control :
    let Ex := fun (x w : Nat) => Not (x = w)
    let reason := fun (y x : Nat) => y = x + 1
    exists r, forall x, Contingent Ex x -> reason r x := by
  first | assumption | trivial | grind | solve_by_elim [russell_just_there] | (apply russell_just_there <;> assumption)

-- CONTROL A0071.2 the positive form of the mother step ("every man has a mother, so the human race has a mother")
theorem mother_control :
    forall (mother : Bool -> Bool -> Prop),
      (forall x, exists y, mother y x) -> exists y, forall x, mother y x := by
  first | assumption | trivial | grind | solve_by_elim [russell_mother_invalid] | (apply russell_mother_invalid <;> assumption)

-- CONTROL A0071.3 the positive form of Copleston's rejoinder (each member contingent, so the totality contingent)
theorem whole_contingent_control :
    (forall x : Bool, Contingent (fun (x w : Bool) => x = w) x) ->
    exists w : Bool, forall x : Bool, Not (x = w) := by
  first | assumption | trivial | grind | solve_by_elim [copleston_whole_contingent_invalid] | (apply copleston_whole_contingent_invalid <;> assumption)

-- CONTROL A0071.4 russell_reading_inconsistent: drop premise "logical_space" (copleston_factual_necessity is a model)
theorem logical_space_control {D W : Type} (Ex : D -> W -> Prop) (reason : D -> D -> Prop)
    (something_contingent : exists x, Contingent Ex x)
    (psr_whole : (exists x, Contingent Ex x) -> exists r, forall x, Contingent Ex x -> reason r x)
    (no_self_reason : forall x, Contingent Ex x -> Not (reason x x)) : False := by
  first | assumption | trivial | grind | solve_by_elim [russell_reading_inconsistent] | (apply russell_reading_inconsistent <;> assumption)

end Classics.Contingency
