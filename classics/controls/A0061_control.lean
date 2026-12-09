/-
  NEGATIVE CONTROL for A0061 (was K34) - Perspectivism ("no facts, only interpretations", WP 481) and self-refutation

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): False from the strong thesis without the claim to truth, and from the weaker thesis true from one perspective; strong_without_truth_claim and weak_perspectivism_consistent are models, same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.SelfApplication

/-- A thesis in its own scope that claims the status it denies to its scope: False. `norm`:
    no member of `scope` has `status`; `in_scope`: the thesis is a member; `has_status`:
    the thesis has the status. -/
theorem self_application {C : Type} (scope status : C -> Prop) (self : C)
    (norm : forall c, scope c -> Not (status c))
    (in_scope : scope self) (has_status : status self) : False :=
  norm self in_scope has_status

end Core.SelfApplication

namespace Classics.Nietzsche

/-! ### A0061 - Perspectivism and self-refutation

  WP 481: "facts are precisely what is lacking, all that exists consists of
  interpretations". The objection (Clark 1990, p. 3): "If it is supposed to be true that
  there is no truth, then there is apparently a truth after all". `C`: claims; `interp c`:
  c is an interpretation; `true_ c`: c is true (without qualification); `thesis`: the claim
  of perspectivism itself, which is one of the claims. -/

/-- A0061 (INCONSISTENT) The strong reading: every claim is an interpretation, no interpretation is
    true, and the thesis itself is claimed to be true. Applied to itself, the thesis is an
    interpretation, hence not true (Core `self_application`, the same pattern as A0079). -/
theorem strong_perspectivism_inconsistent {C : Type} (interp true_ : C -> Prop) (thesis : C)
    (every_claim_interp : forall c, interp c)
    (no_interp_true : forall c, interp c -> Not (true_ c))
    (claims_truth : true_ thesis) : False :=
  Core.SelfApplication.self_application interp true_ thesis no_interp_true
    (every_claim_interp thesis) claims_truth

/-- `claims_truth` is decisive. Model: one claim, the thesis; it is an interpretation and not
    true. Without the claim to truth the strong thesis is consistent, at the price Clark
    names: "if it is not supposed to be true, it seems that we have no reason to take it
    seriously" (not formalized). Beyond Good and Evil 22: "Granted that this also is only
    interpretation ... well, so much the better." -/
theorem strong_without_truth_claim :
    (forall c : Unit, (fun (_ : Unit) => True) c) /\
    (forall c : Unit, (fun (_ : Unit) => True) c -> Not ((fun (_ : Unit) => False) c)) :=
  And.intro (fun _ => trivial) (fun _ _ h => h)

/-- A0061 (CONSISTENT) The weaker reading: no claim is true independently of a perspective. `Q`:
    perspectives; `holds q c`: c is true from perspective q. Thesis: for every claim, some
    perspective from which it does not hold. Model: two perspectives, one claim (the thesis
    itself); it holds from `true`, not from `false`. The thesis holds of every claim,
    including itself, and is true from a perspective: no self-refutation. Clark (1990, p.
    158): "Perspectivism is, of course, a perspectival truth, but this does not imply that
    any competing claim is also true." -/
theorem weak_perspectivism_consistent :
    (forall c : Unit, exists q : Bool, Not ((fun (q : Bool) (_ : Unit) => q = true) q c)) /\
    (exists q : Bool, (fun (q : Bool) (_ : Unit) => q = true) q ()) :=
  And.intro (fun _ => Exists.intro false Bool.noConfusion) (Exists.intro true rfl)

/-- A0061 (INCONSISTENT) The weaker thesis cannot be claimed true from EVERY perspective: applied to
    itself, some perspective rejects it. The line between the two readings is exactly the
    claim to perspective-independent truth. -/
theorem weak_claimed_absolutely_inconsistent {C Q : Type} (holds : Q -> C -> Prop) (thesis : C)
    (no_claim_absolute : forall c, exists q, Not (holds q c))
    (thesis_absolute : forall q, holds q thesis) : False := by
  cases no_claim_absolute thesis with
  | intro q hq => exact hq (thesis_absolute q)

theorem strong_perspectivism_inconsistent_twin {C : Type} (interp true_ : C -> Prop) (thesis : C)
    (every_claim_interp : forall c, interp c)
    (no_interp_true : forall c, interp c -> Not (true_ c))
    (claims_truth : true_ thesis) : False := by
  first | assumption | trivial | grind | solve_by_elim [strong_perspectivism_inconsistent] | (apply strong_perspectivism_inconsistent <;> assumption)

-- CONTROL A0061.1 strong_perspectivism_inconsistent: drop premise "claims_truth" (strong_without_truth_claim is a model)
theorem strong_control {C : Type} (interp true_ : C -> Prop) (thesis : C)
    (every_claim_interp : forall c, interp c)
    (no_interp_true : forall c, interp c -> Not (true_ c)) : False := by
  first | assumption | trivial | grind | solve_by_elim [strong_perspectivism_inconsistent] | (apply strong_perspectivism_inconsistent <;> assumption)

-- CONTROL A0061.2 the weaker thesis, applied to itself and true from one perspective (weak_perspectivism_consistent is a model)
theorem weak_control {C Q : Type} (holds : Q -> C -> Prop) (thesis : C)
    (no_claim_absolute : forall c, exists q, Not (holds q c))
    (thesis_somewhere : exists q, holds q thesis) : False := by
  first | assumption | trivial | grind | solve_by_elim [strong_perspectivism_inconsistent] | (apply strong_perspectivism_inconsistent <;> assumption)

end Classics.Nietzsche
