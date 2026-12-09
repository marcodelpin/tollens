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
    whose own degree of P does not change gains the status when only the norm of its species
    changes (`norm1` before, `norm2` after other members of the species are enhanced). -/
theorem kind_view_status_moves_with_norm {Being : Type} (Status1 Status2 : Being -> Prop)
    (deg norm1 norm2 : Being -> Nat) (t : Nat) (c : Being)
    -- [Cohen's premise] the kind-based rule, before the change of the species norm
    (rule1 : forall y, Status1 y <-> t <= deg y \/ t <= norm1 y)
    -- [Cohen's premise] the same rule, after the change
    (rule2 : forall y, Status2 y <-> t <= deg y \/ t <= norm2 y)
    -- [fact, stipulated] the being's own degree of P is below t, and the same in both situations
    (lowDegree : deg c < t)
    -- [fact, stipulated] the species norm is below t before the change
    (before : norm1 c < t)
    -- [fact, stipulated] and reaches t after it (McMahan's example, as reported in F0168 sec. 5.4)
    (after : t <= norm2 c) :
    Not (Status1 c) /\ Status2 c := by
  rw [rule1 c, rule2 c]
  omega

/-- A0138 (INCONSISTENT) The objection as a premise set: the kind-based rule, the case of
    `kind_view_status_moves_with_norm`, and the premise that a being's status does not change when
    nothing about the being itself changes, cannot all hold. -/
theorem kind_view_vs_own_properties {Being : Type} (Status1 Status2 : Being -> Prop)
    (deg norm1 norm2 : Being -> Nat) (t : Nat) (c : Being)
    -- [Cohen's premise] the kind-based rule, before and after the change of the species norm
    (rule1 : forall y, Status1 y <-> t <= deg y \/ t <= norm1 y)
    (rule2 : forall y, Status2 y <-> t <= deg y \/ t <= norm2 y)
    -- [fact, stipulated] the case: own degree below t, species norm below t before and at t after
    (lowDegree : deg c < t) (before : norm1 c < t) (after : t <= norm2 c)
    -- [moral premise] status depends on the being itself: it does not change when only others change
    (ownProperties : Status1 c <-> Status2 c) :
    False := by
  have moves := kind_view_status_moves_with_norm Status1 Status2 deg norm1 norm2 t c rule1 rule2
    lowDegree before after
  exact moves.1 (Iff.mpr ownProperties moves.2)

end AnimalEthics.KindObjection

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms AnimalEthics.KindObjection.kind_view_status_moves_with_norm
#print axioms AnimalEthics.KindObjection.kind_view_vs_own_properties
