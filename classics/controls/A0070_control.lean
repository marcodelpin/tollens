/-
  NEGATIVE CONTROL for A0070 (was K43) - Copleston's argument from contingency (BBC debate with Russell, 1948)

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): copleston_valid without "psr_whole" (russell_just_there, A0071, is a model) and copleston_regress_valid without "no_regress" (regress_without_end is a countermodel); same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Regress

/-- A well-founded relation has a minimal element in every non-empty collection. -/
theorem wf_min {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) (S : A -> Prop)
    (h : exists a, S a) : exists m, S m /\ forall y, R y m -> Not (S y) := by
  apply Classical.byContradiction
  intro hno
  have none : forall x, Not (S x) := fun x =>
    WellFounded.induction (C := fun x => Not (S x)) wf x
      (fun z ih hz => hno (Exists.intro z (And.intro hz (fun y hy hSy => ih y hy hSy))))
  cases h with
  | intro a ha => exact none a ha

end Core.Regress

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

theorem copleston_valid_twin {D W : Type} (Ex : D -> W -> Prop) (reason : D -> D -> Prop)
    (something_contingent : exists x, Contingent Ex x)
    (psr_whole : (exists x, Contingent Ex x) -> exists r, forall x, Contingent Ex x -> reason r x)
    (no_self_reason : forall x, Contingent Ex x -> Not (reason x x)) :
    exists r, Not (Contingent Ex r) /\ forall x, Contingent Ex x -> reason r x := by
  first | assumption | trivial | grind | solve_by_elim [copleston_valid] | (apply copleston_valid <;> assumption)

theorem copleston_regress_valid_twin {D : Type} (reason : D -> D -> Prop)
    (something_exists : exists _ : D, True)
    (psr_each : forall x, exists y, reason y x)
    (no_regress : WellFounded (fun y x => reason y x /\ Not (y = x))) :
    exists x, reason x x := by
  first | assumption | trivial | grind | solve_by_elim [copleston_regress_valid] | (apply copleston_regress_valid <;> assumption)

-- CONTROL A0070.1 copleston_valid: drop premise "psr_whole" (russell_just_there, A0071, is a model)
theorem psr_whole_control {D W : Type} (Ex : D -> W -> Prop) (reason : D -> D -> Prop)
    (something_contingent : exists x, Contingent Ex x)
    (no_self_reason : forall x, Contingent Ex x -> Not (reason x x)) :
    exists r, Not (Contingent Ex r) /\ forall x, Contingent Ex x -> reason r x := by
  first | assumption | trivial | grind | solve_by_elim [copleston_valid] | (apply copleston_valid <;> assumption)

-- CONTROL A0070.2 copleston_regress_valid: drop premise "no_regress" (regress_without_end is a countermodel)
theorem no_regress_control {D : Type} (reason : D -> D -> Prop)
    (something_exists : exists _ : D, True)
    (psr_each : forall x, exists y, reason y x) :
    exists x, reason x x := by
  first | assumption | trivial | grind | solve_by_elim [copleston_regress_valid] | (apply copleston_regress_valid <;> assumption)

end Classics.Contingency
