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

namespace AnimalEthics.KindObjection

/-- Twin: the statement with all its premises and the proof of the control below. -/
theorem kind_view_status_moves_with_norm_twin {Being : Type} (Status1 Status2 : Being -> Prop)
    (deg norm1 norm2 : Being -> Nat) (t : Nat) (c : Being)
    (onlyRoutes1 : forall y, Status1 y -> t <= deg y \/ t <= norm1 y)
    (routes2 : forall y, t <= deg y \/ t <= norm2 y -> Status2 y)
    (lowDegree : deg c < t) (before : norm1 c < t) (after : t <= norm2 c) :
    Not (Status1 c) /\ Status2 c := by
  refine And.intro (fun h => ?_) (routes2 c (by omega))
  have hr := onlyRoutes1 c h
  omega

-- CONTROL A0138.1 kind_view_status_moves_with_norm without the premise that the species norm reaches t after the change
theorem kind_view_status_moves_with_norm_control {Being : Type} (Status1 Status2 : Being -> Prop)
    (deg norm1 norm2 : Being -> Nat) (t : Nat) (c : Being)
    (onlyRoutes1 : forall y, Status1 y -> t <= deg y \/ t <= norm1 y)
    (routes2 : forall y, t <= deg y \/ t <= norm2 y -> Status2 y)
    (lowDegree : deg c < t) (before : norm1 c < t) :
    Not (Status1 c) /\ Status2 c := by
  refine And.intro (fun h => ?_) (routes2 c (by omega))
  have hr := onlyRoutes1 c h
  omega

end AnimalEthics.KindObjection
