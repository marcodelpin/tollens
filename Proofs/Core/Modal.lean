/-
  Core - possible worlds: necessity, possibility, frame conditions.

  A shallow embedding of modal logic in Lean. Worlds `W` and an accessibility relation
  `R` ("from world w, world v is possible") are ordinary Lean types and relations; a modal
  proposition is a `W -> Prop`, true or false at each world. "Necessarily p" (`Box`) is "p
  at every accessible world", "possibly p" (`Dia`) is "p at some accessible world".

  Which modal logic one gets depends on the FRAME CONDITIONS imposed on `R`. None is built
  in: a theorem that needs one takes it as a named hypothesis. The usual ones:
    K   no condition
    KB  symmetric (if v is possible from w, w is possible from v)
    T   reflexive; S4 reflexive and transitive
    D   serial (from every world some world is possible)
    S5  reflexive, symmetric and transitive; equivalently, for what a single world can
        see, every world sees every world (`UniversalFrame`)
  With the universal frame, "necessarily p" is just "p at every world" (`Valid`), which is
  how "necessary existence" is read in the classic files (exists in every world, or at
  every time when the points are times, as in Aquinas's temporal gloss).

  Used by: Classics/GoedelOntological.lean (logic K and KB), Classics/Descartes.lean,
  Classics/Spinoza.lean and Classics/Aquinas.lean (necessity as truth at every world or
  time), Core/Deontic.lean, Classics/Foreknowledge.lean (the scope distinction, A0066-A0067).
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

/-- Frame condition T: every world is accessible from itself. -/
def ReflexiveFrame {W : Type} (R : W -> W -> Prop) : Prop := forall w, R w w

/-- Frame condition B: accessibility is symmetric (logic KB with no other condition). -/
def SymmetricFrame {W : Type} (R : W -> W -> Prop) : Prop := forall w v, R w v -> R v w

/-- Frame condition 4: accessibility is transitive. -/
def TransitiveFrame {W : Type} (R : W -> W -> Prop) : Prop :=
  forall u v w, R u v -> R v w -> R u w

/-- Frame condition D: from every world some world is accessible. -/
def SerialFrame {W : Type} (R : W -> W -> Prop) : Prop := forall w, exists v, R w v

/-- The universal frame: every world is accessible from every world (a model of S5). -/
def UniversalFrame {W : Type} (R : W -> W -> Prop) : Prop := forall w v, R w v

/-- Axiom K, valid in every frame: necessity distributes over implication. -/
theorem box_k {W : Type} (R : W -> W -> Prop) (p q : MProp W) (w : W)
    (himp : Box R (fun v => p v -> q v) w) (hp : Box R p w) : Box R q w :=
  fun v hv => himp v hv (hp v hv)

/-- Necessitation, valid in every frame: what is true at every world is necessary. -/
theorem necessitation {W : Type} (R : W -> W -> Prop) (p : MProp W) (h : Valid p) :
    Valid (Box R p) :=
  fun _ v _ => h v

/-- Possibility is the dual of necessity: possibly p iff not necessarily not p. -/
theorem dia_iff_not_box_not {W : Type} (R : W -> W -> Prop) (p : MProp W) (w : W) :
    Dia R p w <-> Not (Box R (fun v => Not (p v)) w) := by
  apply Iff.intro
  case mp =>
    intro hd hb
    cases hd with
    | intro v hv => exact hb v hv.1 hv.2
  case mpr =>
    intro hn
    apply Classical.byContradiction
    intro hnd
    exact hn (fun v hv hp => hnd (Exists.intro v (And.intro hv hp)))

/-- Axiom T, with a reflexive frame: what is necessary is true. -/
theorem axiom_t {W : Type} (R : W -> W -> Prop) (refl : ReflexiveFrame R) (p : MProp W)
    (w : W) (h : Box R p w) : p w :=
  h w (refl w)

/-- Axiom B, with a symmetric frame: what is true is necessarily possible. It is the step
    that turns "possibly necessarily p" into "p" in Goedel's argument. -/
theorem axiom_b {W : Type} (R : W -> W -> Prop) (symm : SymmetricFrame R) (p : MProp W)
    (w : W) (h : p w) : Box R (Dia R p) w :=
  fun v hv => Exists.intro w (And.intro (symm w v hv) h)

/-- Axiom 4, with a transitive frame: what is necessary is necessarily necessary. -/
theorem axiom_4 {W : Type} (R : W -> W -> Prop) (trans : TransitiveFrame R) (p : MProp W)
    (w : W) (h : Box R p w) : Box R (Box R p) w :=
  fun v hv u hu => h u (trans w v u hv hu)

/-- Axiom D, with a serial frame: what is necessary is possible. -/
theorem axiom_d {W : Type} (R : W -> W -> Prop) (serial : SerialFrame R) (p : MProp W)
    (w : W) (h : Box R p w) : Dia R p w := by
  cases serial w with
  | intro v hv => exact Exists.intro v (And.intro hv (h v hv))

/-- With the universal frame, necessity at any world is truth at every world. -/
theorem box_universal_iff_valid {W : Type} (R : W -> W -> Prop) (univ : UniversalFrame R)
    (p : MProp W) (w : W) : Box R p w <-> Valid p :=
  Iff.intro (fun h v => h v (univ w v)) (fun h v _ => h v)

/-- The universal frame satisfies the frame conditions of S5. -/
theorem universal_is_s5 {W : Type} (R : W -> W -> Prop) (univ : UniversalFrame R) :
    ReflexiveFrame R /\ SymmetricFrame R /\ TransitiveFrame R :=
  And.intro (fun w => univ w w)
    (And.intro (fun w v _ => univ v w) (fun u _ w _ _ => univ u w))

/-- Axiom B needs symmetry: in a two-world frame where both worlds see only `true` (not
    symmetric), a proposition true at `false` is not necessarily possible there. -/
theorem axiom_b_needs_symmetry :
    Not (forall (p : MProp Bool) (w : Bool),
      p w -> Box (fun (_ v : Bool) => v = true) (Dia (fun (_ v : Bool) => v = true) p) w) := by
  intro h
  cases h (fun w => w = false) false rfl true rfl with
  | intro v hv =>
    have hvt : v = true := hv.1
    have hvf : v = false := hv.2
    rw [hvt] at hvf
    exact Bool.noConfusion hvf

/-- The scope distinction, "necessity of the consequence" against "necessity of the consequent":
    "necessarily (if p then q)" and "p" do NOT give "necessarily q", even in S5. Countermodel:
    two worlds, each seeing both (the universal frame); p and q true only at `true`. At
    `true`, p holds and "if p then q" holds at every world, but q fails at `false`. Only
    "if p then necessarily q" (the necessity on the consequent) would give it. No axiom. -/
theorem consequence_not_consequent :
    Not (forall (p q : MProp Bool) (w : Bool),
      Box (fun (_ _ : Bool) => True) (fun v => p v -> q v) w -> p w ->
        Box (fun (_ _ : Bool) => True) q w) := by
  intro h
  have hq : false = true :=
    h (fun v => v = true) (fun v => v = true) true (fun _ _ hv => hv) rfl false trivial
  exact Bool.noConfusion hq

end Core.Modal
