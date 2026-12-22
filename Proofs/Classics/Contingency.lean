import Proofs.Core.Regress
import Proofs.Core.QuantifierShift

/-
  Classic arguments - the argument from contingency in the BBC debate of 1948 between
  F. C. Copleston and Bertrand Russell.

  A0070: Copleston's argument ("based on Leibniz's argument from 'Contingency'"): some beings do
  not contain in themselves the reason for their existence; the world is the totality of such
  objects, "There isn't any world distinct from the objects which form it"; so "the totality
  of objects, must have a reason external to itself"; that reason is either its own reason or
  not, and "if we proceed to infinity in that sense, then there's no explanation of existence
  at all"; so "a being which contains within itself the reason for its own existence, that is
  to say, which cannot not-exist" (Russell and Copleston 1948, in Russell, Why I Am Not a
  Christian, 1957, p. 134). Two readings, both VALID: the totality reading, with the
  principle of sufficient reason applied to the totality of contingent beings and "no
  contingent being is its own reason" (SEP "Cosmological Argument", Sec. 5.1, premises 2-3);
  and the chain reading, with the principle for every being and no infinite regress (Core).
  A0071: Russell's replies. (a) "I should say that the universe is just there, and that's all"
  (p. 140): every part has a reason in another and the totality has none, a CONSISTENT model:
  it rejects the principle for the totality. "Every man who exists has a mother ... therefore
  the human race must have a mother" (p. 140): INVALID, the quantifier shift of Core; SEP Sec.
  5.2 calls it the fallacy of composition (as A0035, Hume). Copleston's rejoinder "it can't be
  necessary since each member is contingent" (p. 140) is the step of the Tertia via (A0034), also
  INVALID without a further premise. (b) "The word 'necessary' ... can only be applied
  significantly to propositions. And, in fact, only to such as are analytic" (pp. 134-135):
  if every combination of existing things is logically possible, no being is necessary
  (VALID), and Copleston's premises with that space of worlds are INCONSISTENT; with
  necessity as factual (a restricted space of worlds) they have a model.

  Neutral reading: a verdict says what follows from which premises. It does not say whether
  the universe has a reason, which notion of necessity is right, or who won the debate.

  Prior formalization (calibration): Lean 4, M. Brantner, "formal-logos", theorem
  `necessaryCause` of TruthCore/Results/Causality/ContingentTotalityCause/Solution.lean: if
  every actual contingent concretum is a part of a whole and an actual cause of the whole lies
  outside its parts, that cause is necessary; "no whole-level cause is inferred from
  member-level causal laws". `copleston_valid` is the same verdict from an independent and
  coarser encoding (a reason relation, no mereology). No formalization of Russell's replies
  was found.
-/

namespace Classics.Contingency

/-! ### A0070 - Copleston's argument from contingency

  `D`: beings, `W`: possible worlds, `Ex x w`: x exists at w. A being is CONTINGENT if there is
  a world at which it does not exist; "cannot not-exist" is the negation of contingency.
  `reason y x`: y is the reason (sufficient reason, "an explanation adequate for the existence
  of some particular being", p. 138) of the existence of x. -/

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

/-- A0070 (VALID) Copleston, the chain reading (p. 134): "this being is either itself the reason
    for its own existence, or it is not. If it is, well and good. If it is not, then we must
    proceed farther. But if we proceed to infinity in that sense, then there's no explanation
    of existence at all". `something_exists`; `psr_each` (every being has a reason, in itself
    or in another); `no_regress` (no infinite regress of reasons by another, Core
    well-foundedness). Conclusion: some being is its own reason. -/
theorem copleston_regress_valid {D : Type} (reason : D -> D -> Prop)
    (something_exists : exists _ : D, True)
    (psr_each : forall x, exists y, reason y x)
    (no_regress : WellFounded (fun y x => reason y x /\ Not (y = x))) :
    exists x, reason x x := by
  cases Core.Regress.wf_min no_regress (fun _ => True) something_exists with
  | intro m hm =>
    cases psr_each m with
    | intro y hy =>
      have hym : y = m := Classical.byContradiction (fun hne => hm.2 y (And.intro hy hne) trivial)
      rw [hym] at hy
      exact Exists.intro m hy

/-- A0070 (INVALID) Without `no_regress` the chain reading fails: countermodel, the natural
    numbers, the reason of n is n + 1. Something exists and every being has a reason, but no
    being is its own reason: "an infinite series of contingent beings" (p. 139), which
    Copleston holds irrelevant and which here is decisive. The same chain as Hume's (A0035). -/
theorem regress_without_end :
    (exists _ : Nat, True) /\ (forall x : Nat, exists y, y = x + 1) /\
    Not (exists x : Nat, x = x + 1) := by
  refine And.intro (Exists.intro 0 trivial) (And.intro (fun x => Exists.intro (x + 1) rfl) ?_)
  intro h
  cases h with
  | intro x hx => exact Nat.succ_ne_self x hx.symm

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

end Classics.Contingency
