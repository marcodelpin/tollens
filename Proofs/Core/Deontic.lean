import Proofs.Core.Modal

/-
  Core - obligation, permission, prohibition.

  Two readings occur in the repository, and this file states both.

  1. Acts and a primitive predicate. The abortion files take `Permissible : Act -> Prop` as
     a primitive and write "forbidden" as `Not (Permissible a)`; Kant's file takes
     `prohibited` as a primitive predicate of maxims, and the Formula of Universal Law is a
     PREMISE about it. Nothing about these predicates is built in: every moral principle is
     a named premise. `Forbidden` below is only the name of that reading.

  2. Standard deontic logic, on possible worlds (Core/Modal.lean). `ideal w v` reads "v is
     a world in which everything required at w is done". Obligatory = true in every ideal
     world, permitted = true in some ideal world, forbidden = obligatory not. With the
     frame condition D (`SerialFrame`: from every world some ideal world exists, "what is
     required can be done") two obligations that cannot both be met are inconsistent
     (`conflict_inconsistent`); without it they are not (`conflict_consistent_without_d`).
     This is the logical form of the conflict of duties in A0037 (the murderer at the door).
-/

namespace Core.Deontic

open Core.Modal (MProp Box Dia SerialFrame)

/-- Act reading: an act is forbidden when it is not permissible. -/
def Forbidden {A : Type} (Permissible : A -> Prop) (a : A) : Prop := Not (Permissible a)

/-- World reading: p is obligatory at w when p holds in every ideal world. -/
def Ob {W : Type} (ideal : W -> W -> Prop) (p : MProp W) : MProp W := Box ideal p

/-- World reading: p is permitted at w when p holds in some ideal world. -/
def Pm {W : Type} (ideal : W -> W -> Prop) (p : MProp W) : MProp W := Dia ideal p

/-- World reading: p is forbidden at w when not-p is obligatory. -/
def Fb {W : Type} (ideal : W -> W -> Prop) (p : MProp W) : MProp W :=
  Ob ideal (fun v => Not (p v))

/-- Permitted iff not forbidden (the duality of the two readings). -/
theorem pm_iff_not_fb {W : Type} (ideal : W -> W -> Prop) (p : MProp W) (w : W) :
    Pm ideal p w <-> Not (Fb ideal p w) := by
  apply Iff.intro
  case mp =>
    intro hp hf
    cases hp with
    | intro v hv => exact hf v hv.1 hv.2
  case mpr =>
    intro hn
    apply Classical.byContradiction
    intro hnp
    exact hn (fun v hv hpv => hnp (Exists.intro v (And.intro hv hpv)))

/-- Axiom D, deontic form: with a serial ideal relation, what is obligatory is permitted. -/
theorem ob_implies_pm {W : Type} (ideal : W -> W -> Prop) (serial : SerialFrame ideal)
    (p : MProp W) (w : W) (h : Ob ideal p w) : Pm ideal p w := by
  cases serial w with
  | intro v hv => exact Exists.intro v (And.intro hv (h v hv))

/-- A conflict of obligations is INCONSISTENT under D: if p and q are both obligatory and
    no world satisfies both, the claims imply False. -/
theorem conflict_inconsistent {W : Type} (ideal : W -> W -> Prop) (serial : SerialFrame ideal)
    (p q : MProp W) (w : W) (hp : Ob ideal p w) (hq : Ob ideal q w)
    (incompatible : forall v, p v -> q v -> False) : False := by
  cases serial w with
  | intro v hv => exact incompatible v (hp v hv) (hq v hv)

/-- Without D the same conflict is CONSISTENT: at a world with no ideal alternative every
    proposition is obligatory, p and not-p included. Frame: one world, nothing ideal. -/
theorem conflict_consistent_without_d :
    Ob (fun (_ _ : Unit) => False) (fun _ => True) () /\
    Ob (fun (_ _ : Unit) => False) (fun _ => Not True) () :=
  And.intro (fun _ h => False.elim h) (fun _ h => False.elim h)

end Core.Deontic
