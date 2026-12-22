/-
  A0138 - the objection of arbitrariness to the kind-based view
  Verdict: VALID (status moves with the species norm); INCONSISTENT (with status depending on the being itself)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/AnimalEthics/MarginalCases.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its comment says what it means.
  Check: `lean animal-ethics/snippets/A0138.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace AnimalEthics.KindObjection

/-- A0138 (VALID) The objection of arbitrariness (Feinberg 1980, Sumner 1981, McMahan 2002, as
    reported in F0168 sec. 5.4, with McMahan's "Superchimps"): under the kind-based rule, a being
    whose own degree of P does not change, and which stays a member of the same species, gains
    the status when the NORM of its species, below t before (`norm1`), reaches t after other
    members of the species are enhanced (`norm2`), its own degree staying below t. Denying the status before the change uses the
    exhaustiveness premise of A0137 (`onlyRoutes1`). -/
theorem kind_view_status_moves_with_norm {Being : Type} (Status1 Status2 : Being -> Prop)
    (deg norm1 norm2 : Being -> Nat) (t : Nat) (c : Being)
    -- [moral premise] RECONSTRUCTED: before the change of the species norm, the kind-based routes are the only routes (A0137)
    (onlyRoutes1 : forall y, Status1 y -> t <= deg y \/ t <= norm1 y)
    -- [Cohen's premise] after the change, status if the own degree or the species norm reaches t (F0168 sec. 5.4)
    (routes2 : forall y, t <= deg y \/ t <= norm2 y -> Status2 y)
    -- [fact, stipulated] the being's own degree of P is below t, and the same in both situations (McMahan's example, as reported in F0168 sec. 5.4)
    (lowDegree : deg c < t)
    -- [fact, stipulated] the species norm is below t before the change (McMahan's example, as reported in F0168 sec. 5.4)
    (before : norm1 c < t)
    -- [fact, stipulated] and reaches t after it (McMahan's example, as reported in F0168 sec. 5.4)
    (after : t <= norm2 c) :
    Not (Status1 c) /\ Status2 c := by
  refine And.intro (fun h => ?_) (routes2 c (by omega))
  have hr := onlyRoutes1 c h
  omega

/-- A0138 (INCONSISTENT) The objection as a premise set: the kind-based rule (with its
    exhaustiveness premise), the case of `kind_view_status_moves_with_norm`, and the premise that a
    being's status does not change when nothing about the being itself changes, cannot all hold. -/
theorem kind_view_vs_own_properties {Being : Type} (Status1 Status2 : Being -> Prop)
    (deg norm1 norm2 : Being -> Nat) (t : Nat) (c : Being)
    -- [moral premise] RECONSTRUCTED: before the change, the kind-based routes are the only routes (A0137)
    (onlyRoutes1 : forall y, Status1 y -> t <= deg y \/ t <= norm1 y)
    -- [Cohen's premise] after the change, status if the own degree or the species norm reaches t (F0168 sec. 5.4)
    (routes2 : forall y, t <= deg y \/ t <= norm2 y -> Status2 y)
    -- [fact, stipulated] the case: own degree below t, species norm below t before and at t after (McMahan's example, as reported in F0168 sec. 5.4)
    (lowDegree : deg c < t) (before : norm1 c < t) (after : t <= norm2 c)
    -- [moral premise] status depends on the being itself: it does not change when only others change
    (ownProperties : Status1 c <-> Status2 c) :
    False := by
  have moves := kind_view_status_moves_with_norm Status1 Status2 deg norm1 norm2 t c onlyRoutes1
    routes2 lowDegree before after
  exact moves.1 (Iff.mpr ownProperties moves.2)

end AnimalEthics.KindObjection

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms AnimalEthics.KindObjection.kind_view_status_moves_with_norm
#print axioms AnimalEthics.KindObjection.kind_view_vs_own_properties
