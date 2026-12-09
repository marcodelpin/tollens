/-
  NEGATIVE CONTROL for A0029 (was K2) - Goedel's ontological argument, Goedel's original definition of essence

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed (A5;
  G3_needs_A5 shows the rest has a model) or with Scott's essence in place of Goedel's
  (consistent: G2 in A0028), same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Modal

/-- A modal proposition: true or false at each possible world. -/
abbrev MProp (W : Type) := W -> Prop

/-- A property of individuals: which individuals have it, at each world. -/
abbrev Property (W U : Type) := U -> W -> Prop

/-- Necessity: `p` holds at every world accessible from the current one. -/
def Box {W : Type} (R : W -> W -> Prop) (p : MProp W) : MProp W := fun w => forall v, R w v -> p v

/-- Possibility: `p` holds at some world accessible from the current one. -/
def Dia {W : Type} (R : W -> W -> Prop) (p : MProp W) : MProp W := fun w => exists v, R w v /\ p v

/-- Validity: true at every world. -/
def Valid {W : Type} (p : MProp W) : Prop := forall w, p w

end Core.Modal

namespace Classics.Goedel

open Core.Modal (MProp Property Box Dia Valid)

/-! ### A shallow embedding of higher-order modal logic

  Worlds `W`, an accessibility relation `R`, individuals `U` (one CONSTANT domain shared by
  every world: possibilist quantifiers, as in the cited papers). A modal proposition is a
  `W -> Prop` (true or false at each world); a property is a `U -> W -> Prop`. Quantifiers
  over individuals and over properties are Lean's own `forall` / `exists`, evaluated at a
  world. The frame condition is NOT built in: each theorem that needs it takes it as an
  explicit hypothesis (`symm`, logic KB). `MProp`, `Property`, `Box`, `Dia` and `Valid` are
  the shared definitions of Proofs/Core/Modal.lean. -/

variable {W U : Type}

/-- The negation of a property. -/
def PNeg (phi : Property W U) : Property W U := fun x w => Not (phi x w)

/-- D1 A God-like being possesses all positive properties: G(x) iff forall phi [P(phi) -> phi(x)]. -/
def GodLike (P : Property W U -> MProp W) : Property W U :=
  fun x w => forall phi, P phi w -> phi x w

/-! ### Goedel's original definition of essence (IJCAI 2016) -/

/-- D2' (Goedel 1970) Essence WITHOUT the conjunct "phi(x)":
    phi ess x iff forall psi (psi(x) -> Box forall y (phi(y) -> psi(y))). -/
def EssGoedel (R : W -> W -> Prop) (phi : Property W U) (x : U) : MProp W :=
  fun w => forall psi : Property W U, psi x w -> Box R (fun v => forall y, phi y v -> psi y v) w

/-- D3 with Goedel's essence: NE(x) iff forall phi [phi ess x -> Box exists y phi(y)]. -/
def NEGoedel (R : W -> W -> Prop) : Property W U :=
  fun x w => forall phi, EssGoedel R phi x w -> Box R (fun v => exists y, phi y v) w

/-- Empty Essence Lemma (IJCAI 2016, Sec. 4.1 step 1): under Goedel's definition the empty
    property is an essence of every individual, since it implies every property vacuously. -/
theorem empty_essence (R : W -> W -> Prop) (x : U) (w : W) :
    EssGoedel R (fun _ _ => False) x w :=
  fun _ _ _ _ _ hy => False.elim hy

/-- T1 from A1a and A2 only (A1a: a positive property's negation is not positive). -/
theorem T1_from_A1a {R : W -> W -> Prop} {P : Property W U -> MProp W}
    (A1a : forall (phi : Property W U) w, P (PNeg phi) w -> Not (P phi w))
    (A2 : forall (phi psi : Property W U) w,
      P phi w -> Box R (fun v => forall x, phi x v -> psi x v) w -> P psi w)
    (phi : Property W U) (w : W) (h : P phi w) : Dia R (fun v => exists x, phi x v) w := by
  apply Classical.byContradiction
  intro hn
  have hbox : Box R (fun v => forall x, phi x v -> PNeg phi x v) w :=
    fun v hv x hx _ => hn (Exists.intro v (And.intro hv (Exists.intro x hx)))
  exact A1a phi w (A2 phi (PNeg phi) w h hbox) h

/-- G3 (INCONSISTENT, logic K: no frame condition) With Goedel's original essence, the
    ingredients A1a, A2 and A5 already imply False, given any world `w0`. Reproduces the
    published verdict: Benzmueller and Woltzenlogel Paleo, IJCAI 2016, Sec. 4 (inconsistency
    of Goedel's axioms, verified in HOML K, Fig. 5; first detected in ECAI 2014 finding 5).
    Steps (IJCAI 2016, Sec. 4.1): NE is positive (A5), so possibly exemplified (T1): at some
    accessible world u some x has NE; the empty property is an essence of x, so at u
    "necessarily something has the empty property" holds; but NE is possibly exemplified at u
    too, so u sees some world, and there some individual would have the empty property. -/
theorem G3_goedel_original_inconsistent {R : W -> W -> Prop} {P : Property W U -> MProp W}
    (A1a : forall (phi : Property W U) w, P (PNeg phi) w -> Not (P phi w))
    (A2 : forall (phi psi : Property W U) w,
      P phi w -> Box R (fun v => forall x, phi x v -> psi x v) w -> P psi w)
    (A5 : forall w, P (NEGoedel R) w)
    (w0 : W) : False := by
  cases T1_from_A1a A1a A2 (NEGoedel R) w0 (A5 w0) with
  | intro u hu =>
    cases hu.2 with
    | intro x hx =>
      have hempty := hx (fun _ _ => False) (empty_essence R x u)
      cases T1_from_A1a A1a A2 (NEGoedel R) u (A5 u) with
      | intro v hv =>
        cases hempty v hv.1 with
        | intro _ hy => exact hy

/-- G3 needs A5: A1a and A2 alone have a model (one world, one individual, a property
    positive iff the individual has it), so they imply nothing false. -/
theorem G3_needs_A5 :
    (forall (phi : Property Unit Unit) w,
      (fun (phi : Property Unit Unit) w => phi () w) (PNeg phi) w ->
      Not ((fun (phi : Property Unit Unit) w => phi () w) phi w)) /\
    (forall (phi psi : Property Unit Unit) w,
      phi () w -> Box (fun _ _ => True) (fun v => forall x, phi x v -> psi x v) w -> psi () w) :=
  And.intro (fun _ _ h => h) (fun _ _ w h hb => hb w trivial () h)

variable {R : W -> W -> Prop} {P : Property W U -> MProp W}

theorem G3_goedel_original_inconsistent_twin
    (A1a : forall (phi : Property W U) w, P (PNeg phi) w -> Not (P phi w))
    (A2 : forall (phi psi : Property W U) w,
      P phi w -> Box R (fun v => forall x, phi x v -> psi x v) w -> P psi w)
    (A5 : forall w, P (NEGoedel R) w)
    (w0 : W) : False := by
  first | assumption | trivial | grind | solve_by_elim [G3_goedel_original_inconsistent]

-- CONTROL A0029.1 G3_goedel_original_inconsistent: drop premise "A5"
theorem G3_goedel_original_inconsistent_control
    (A1a : forall (phi : Property W U) w, P (PNeg phi) w -> Not (P phi w))
    (A2 : forall (phi psi : Property W U) w,
      P phi w -> Box R (fun v => forall x, phi x v -> psi x v) w -> P psi w)
    (w0 : W) : False := by
  first | assumption | trivial | grind | solve_by_elim [G3_goedel_original_inconsistent]

-- CONTROL A0029.2 G3_goedel_original_inconsistent: Scott's essence (with "phi(x)") instead of Goedel's
def EssScott (R : W -> W -> Prop) (phi : Property W U) (x : U) : MProp W :=
  fun w => phi x w /\
    forall psi : Property W U, psi x w -> Box R (fun v => forall y, phi y v -> psi y v) w

def NEScott (R : W -> W -> Prop) : Property W U :=
  fun x w => forall phi, EssScott R phi x w -> Box R (fun v => exists y, phi y v) w

theorem G3_scott_essence_control
    (A1a : forall (phi : Property W U) w, P (PNeg phi) w -> Not (P phi w))
    (A2 : forall (phi psi : Property W U) w,
      P phi w -> Box R (fun v => forall x, phi x v -> psi x v) w -> P psi w)
    (A5 : forall w, P (NEScott R) w)
    (w0 : W) : False := by
  first | assumption | trivial | grind | solve_by_elim [G3_goedel_original_inconsistent]

end Classics.Goedel
