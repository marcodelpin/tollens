import Proofs.Core.Modal

/-
  Classic arguments - Goedel's ontological argument.

  This file CALIBRATES the method: each main declaration reproduces a formal verdict already
  published in the literature, cited in its doc comment. Lean checks that each conclusion
  FOLLOWS from the declared axioms and definitions; it says nothing about whether the axioms
  are true.

  Sources (checked 2026-12-07):
  - C. Benzmueller, B. Woltzenlogel Paleo, "Automating Goedel's Ontological Proof of God's
    Existence with Higher-order Automated Theorem Provers", ECAI 2014, pp. 93-98,
    doi:10.3233/978-1-61499-419-0-93 (Fig. 1: Scott's version; Sec. 4: findings).
  - C. Benzmueller, B. Woltzenlogel Paleo, "The Inconsistency in Goedel's Ontological
    Argument: A Success Story for AI in Metaphysics", IJCAI 2016, pp. 936-942.
  - J. H. Sobel, "Goedel's ontological proof", in On Being and Saying, MIT Press 1987,
    pp. 241-261 (modal collapse; not obtained, a lending copy only). Its derivation is read in
    J. H. Sobel, Logic and Theism, Cambridge UP 2004, ch. IV sec. 6, which also transcribes
    Goedel's and Scott's notes (Appendices A and B).
  - K. Goedel, "Ontological proof" (1970), Collected Works III, Oxford UP 1995, p. 403, with
    R. M. Adams' introductory note and Appendix B (earlier notes).

  Main declarations: G1_necessary_existence (VALID, KB), G2_scott_model (CONSISTENT),
  G3_goedel_original_inconsistent (INCONSISTENT, K), G4_modal_collapse (VALID, KB),
  with G1_needs_symmetry (K is not enough) and G3_needs_A5.
-/

namespace Classics.Goedel

/-! ### A shallow embedding of higher-order modal logic

  Worlds `W`, an accessibility relation `R`, individuals `U` (one CONSTANT domain shared by
  every world: possibilist quantifiers, as in the cited papers). A modal proposition is a
  `W -> Prop` (true or false at each world); a property is a `U -> W -> Prop`. Quantifiers
  over individuals and over properties are Lean's own `forall` / `exists`, evaluated at a
  world. The frame condition is NOT built in: each theorem that needs it takes it as an
  explicit hypothesis (`symm`, logic KB). `MProp`, `Property`, `Box`, `Dia` and `Valid` are
  the shared definitions of Proofs/Core/Modal.lean. -/

open Core.Modal (MProp Property Box Dia Valid)

variable {W U : Type}

/-- The negation of a property. -/
def PNeg (phi : Property W U) : Property W U := fun x w => Not (phi x w)

/-- D1 A God-like being possesses all positive properties: G(x) iff forall phi [P(phi) -> phi(x)]. -/
def GodLike (P : Property W U -> MProp W) : Property W U :=
  fun x w => forall phi, P phi w -> phi x w

/-! ### Scott's variant (ECAI 2014, Fig. 1) -/

/-- D2 (Scott) An essence of an individual is a property possessed by it and necessarily
    implying any of its properties: phi ess x iff phi(x) /\ forall psi (psi(x) -> Box forall y (phi(y) -> psi(y))). -/
def Ess (R : W -> W -> Prop) (phi : Property W U) (x : U) : MProp W :=
  fun w => phi x w /\
    forall psi : Property W U, psi x w -> Box R (fun v => forall y, phi y v -> psi y v) w

/-- D3 Necessary existence of an individual is the necessary exemplification of all its
    essences: NE(x) iff forall phi [phi ess x -> Box exists y phi(y)]. -/
def NE (R : W -> W -> Prop) : Property W U :=
  fun x w => forall phi, Ess R phi x w -> Box R (fun v => exists y, phi y v) w

/-- Scott's axioms A1-A5 (ECAI 2014, Fig. 1), each required at every world (validity).
    `P` is "positive", a world-dependent predicate of properties. -/
structure ScottAxioms (R : W -> W -> Prop) (P : Property W U -> MProp W) : Prop where
  /-- A1 Either a property or its negation is positive, but not both. -/
  A1 : forall (phi : Property W U) w, P (PNeg phi) w <-> Not (P phi w)
  /-- A2 A property necessarily implied by a positive property is positive. -/
  A2 : forall (phi psi : Property W U) w,
    P phi w -> Box R (fun v => forall x, phi x v -> psi x v) w -> P psi w
  /-- A3 The property of being God-like is positive. -/
  A3 : forall w, P (GodLike P) w
  /-- A4 Positive properties are necessarily positive. -/
  A4 : forall (phi : Property W U) w, P phi w -> Box R (P phi) w
  /-- A5 Necessary existence is a positive property. -/
  A5 : forall w, P (NE R) w

variable {R : W -> W -> Prop} {P : Property W U -> MProp W}

/-- T1 (VALID, logic K) Positive properties are possibly exemplified. Uses A1 (one direction)
    and A2: if phi were necessarily unexemplified, phi would necessarily imply its own
    negation, so the negation would be positive too. -/
theorem T1_positive_possibly_exemplified (ax : ScottAxioms R P) (phi : Property W U) (w : W)
    (h : P phi w) : Dia R (fun v => exists x, phi x v) w := by
  apply Classical.byContradiction
  intro hn
  have hbox : Box R (fun v => forall x, phi x v -> PNeg phi x v) w :=
    fun v hv x hx _ => hn (Exists.intro v (And.intro hv (Exists.intro x hx)))
  exact (ax.A1 phi w).mp (ax.A2 phi (PNeg phi) w h hbox) h

/-- C (VALID, logic K) Possibly, God exists: T1 applied to A3. -/
theorem C_possibly_god_exists (ax : ScottAxioms R P) (w : W) :
    Dia R (fun v => exists x, GodLike P x v) w :=
  T1_positive_possibly_exemplified ax (GodLike P) w (ax.A3 w)

/-- T2 (VALID, logic K) Being God-like is an essence of any God-like being. Uses A1 (the
    other direction: a property that is not positive has a positive negation) and A4. -/
theorem T2_godlike_is_essence (ax : ScottAxioms R P) (x : U) (w : W)
    (hg : GodLike P x w) : Ess R (GodLike P) x w := by
  refine And.intro hg ?_
  intro psi hpsi
  have hP : P psi w := by
    apply Classical.byContradiction
    intro hn
    exact hg (PNeg psi) ((ax.A1 psi w).mpr hn) hpsi
  intro v hv y hy
  exact hy psi (ax.A4 psi w hP v hv)

/-- Wherever a God-like being exists, a God-like being exists necessarily (A5, D3, T2). -/
theorem god_exists_then_necessarily (ax : ScottAxioms R P) (u : W)
    (h : exists x, GodLike P x u) : Box R (fun v => exists x, GodLike P x v) u := by
  cases h with
  | intro x hx => exact hx (NE R) (ax.A5 u) (GodLike P) (T2_godlike_is_essence ax x u hx)

/-- G1 / T3 (VALID, logic KB) Necessarily, God exists: Box exists x G(x) holds at every world.
    Hypotheses: Scott's axioms `ax` and the frame condition `symm` (accessibility is symmetric,
    logic KB). Reproduces the published verdict: Benzmueller and Woltzenlogel Paleo, ECAI 2014,
    Sec. 4 finding 3 ("For proving the final theorem T3, logic KB is sufficient").
    Proof: at an accessible world v, C gives a world u seen from v where God exists; there God
    exists necessarily; by symmetry u sees v, so God exists at v. -/
theorem G1_necessary_existence (ax : ScottAxioms R P) (symm : forall w v, R w v -> R v w) :
    Valid (Box R (fun v => exists x, GodLike P x v)) := by
  intro w v _
  cases C_possibly_god_exists ax v with
  | intro u hu => exact god_exists_then_necessarily ax u hu.2 v (symm v u hu.1)

/-- G4 (VALID, logic KB) Modal collapse: every true proposition is necessarily true.
    Hypotheses: as G1. Reproduces the published verdict: Sobel 1987 (its derivation read in
    the later form, Sobel 2004, Logic and Theism, ch. IV sec. 6); also ECAI 2014 finding 6 and
    IJCAI 2016 Sec. 2.
    In plain words: under these axioms nothing is contingent; whatever is the case could not
    have been otherwise. Proof: God exists at the current world; the property "being such that
    p" is one of God's properties, so, God-likeness being an essence (T2), it necessarily
    follows God-likeness; God exists at every accessible world (G1), so p holds there. -/
theorem G4_modal_collapse (ax : ScottAxioms R P) (symm : forall w v, R w v -> R v w) :
    forall p : MProp W, Valid (fun w => p w -> Box R p w) := by
  intro p w hp
  have hex : exists x, GodLike P x w := by
    cases C_possibly_god_exists ax w with
    | intro u hu => exact G1_necessary_existence ax symm u w (symm w u hu.1)
  cases hex with
  | intro g hg =>
    intro v hv
    cases G1_necessary_existence ax symm w v hv with
    | intro y hy =>
      exact (T2_godlike_is_essence ax g w hg).2 (fun _ u => p u) hp v hv y hy

/-- A model of the axioms: worlds, individuals, accessibility, positivity, an actual world,
    the KB frame condition and Scott's axioms. -/
structure ScottModel where
  W : Type
  U : Type
  R : W -> W -> Prop
  P : Property W U -> MProp W
  world : W
  symm : forall w v, R w v -> R v w
  axioms : ScottAxioms R P

/-- G2 (CONSISTENT) Scott's axioms have a model: one world, one individual, every world
    accessible, a property positive iff the individual has it. Reproduces the published
    verdict: ECAI 2014 finding 1 ("The axioms and definitions from Fig. 1 are consistent",
    shown there with Nitpick). Note the model is the smallest possible: in it every truth is
    necessary, as G4 says it must be. -/
def G2_scott_model : ScottModel where
  W := Unit
  U := Unit
  R := fun _ _ => True
  P := fun phi w => phi () w
  world := ()
  symm := fun _ _ _ => trivial
  axioms := {
    A1 := fun _ _ => Iff.rfl
    A2 := fun _ _ w h hb => hb w trivial () h
    A3 := fun _ _ h => h
    A4 := fun _ w h v _ => by cases v; cases w; exact h
    A5 := fun w _ hess v _ => Exists.intro () (by cases v; cases w; exact hess.1) }

/-- The frame of the logic-K countermodel: two worlds, `false` sees itself and `true`,
    `true` sees only itself. Not symmetric. -/
def kR : Bool -> Bool -> Prop := fun a b => a = b \/ b = true

/-- Positivity in the K countermodel: judged at world `true`. -/
def kP : Property Bool Unit -> MProp Bool := fun phi _ => phi () true

/-- G1 needs the frame condition (logic K is not enough): in the K countermodel all of Scott's
    axioms hold, yet "necessarily God exists" fails at world `false`, and so does the modal
    collapse. Reproduces ECAI 2014 finding 3 ("for K a countermodel is reported"); this
    countermodel is ours, built by hand. -/
theorem G1_needs_symmetry :
    ScottAxioms kR kP /\
    Not (Valid (Box kR (fun v => exists x, GodLike kP x v))) /\
    Not (forall p : MProp Bool, Valid (fun w => p w -> Box kR p w)) := by
  have hnot : Not (exists x, GodLike kP x false) := fun h =>
    match h with
    | Exists.intro x hx => Bool.noConfusion (hx (fun _ w => w = true) rfl)
  refine And.intro ?model (And.intro ?noG1 ?noCollapse)
  case model =>
    exact {
      A1 := fun _ _ => Iff.rfl
      A2 := fun _ _ _ h hb => hb true (Or.inr rfl) () h
      A3 := fun _ _ h => h
      A4 := fun _ _ h _ _ => h
      A5 := fun _ _ hess v hv => by
        have hvt : v = true := by
          cases hv with
          | inl e => exact e.symm
          | inr e => exact e
        subst hvt
        exact Exists.intro () hess.1 }
  case noG1 =>
    intro h
    exact hnot (h false false (Or.inl rfl))
  case noCollapse =>
    intro h
    have hf : true = false := h (fun w => w = false) false rfl true (Or.inr rfl)
    exact Bool.noConfusion hf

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

end Classics.Goedel
