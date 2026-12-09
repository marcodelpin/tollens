/-
  NEGATIVE CONTROL for A0138 - the objection of arbitrariness to the kind-based view

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorem, with ALL its premises and the same proof. They must compile: they show
  the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the conclusion claimed for the beings of a countermodel. Each one MUST FAIL to compile.
  Run: `bash verify.sh`.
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

namespace AnimalEthics.KindObjection

/-- Twin: the statement with all its premises and the proof of the control below. -/
theorem kind_view_status_moves_with_norm_twin {Being : Type} (Status1 Status2 : Being -> Prop)
    (deg norm1 norm2 : Being -> Nat) (t : Nat) (c : Being)
    (rule1 : forall y, Status1 y <-> t <= deg y \/ t <= norm1 y)
    (rule2 : forall y, Status2 y <-> t <= deg y \/ t <= norm2 y)
    (lowDegree : deg c < t) (before : norm1 c < t) (after : t <= norm2 c) :
    Not (Status1 c) /\ Status2 c := by
  rw [rule1 c, rule2 c]
  omega

-- CONTROL A0138.1 kind_view_status_moves_with_norm without the premise that the species norm reaches t after the change
theorem kind_view_status_moves_with_norm_control {Being : Type} (Status1 Status2 : Being -> Prop)
    (deg norm1 norm2 : Being -> Nat) (t : Nat) (c : Being)
    (rule1 : forall y, Status1 y <-> t <= deg y \/ t <= norm1 y)
    (rule2 : forall y, Status2 y <-> t <= deg y \/ t <= norm2 y)
    (lowDegree : deg c < t) (before : norm1 c < t) :
    Not (Status1 c) /\ Status2 c := by
  rw [rule1 c, rule2 c]
  omega

end AnimalEthics.KindObjection
