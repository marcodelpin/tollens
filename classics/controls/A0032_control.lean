/-
  NEGATIVE CONTROL for A0032 (was K5) - Gaunilo's perfect island: the same form over islands, and the reply that blocks it

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed (Premise 1 for the island form, no_maximum and E_atomic for the reply; each has a countermodel in the file),
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Descriptions

/-- Identity of the free logic: true only between denoting terms (O&Z 1991 p. 511). -/
def Is {U : Type} (null : U) (x y : U) : Prop := Not (x = null) /\ x = y

/-- Free existential quantifier: some individual other than the null one. -/
def FEx {U : Type} (null : U) (phi : U -> Prop) : Prop := exists x, Not (x = null) /\ phi x

/-- The logic of descriptions: negativity, atomic identity, Russell's description axiom
    (O&Z 1991 p. 513; Blumson Sec. 2-3). -/
structure FreeDescLogic {U : Type} (null : U) (atomic : (U -> Prop) -> Prop)
    (desc : (U -> Prop) -> U) : Prop where
  /-- Negativity: an atomic predicate is false of the null individual. -/
  negativity : forall psi, atomic psi -> Not (psi null)
  /-- Identity is atomic. -/
  identity_atomic : forall x, atomic (Is null x)
  /-- Description axiom, for atomic psi: psi(the phi) iff something is phi, it is the only
      phi, and it is psi. -/
  description : forall (phi psi : U -> Prop), atomic psi ->
    (psi (desc phi) <-> exists x, Not (x = null) /\ phi x /\
      (forall y, Not (y = null) -> phi y -> Is null x y) /\ psi x)

/-- Description Theorem 1 (O&Z 1991 p. 513): if x is the only phi, x is the phi. -/
theorem desc_thm1 {U : Type} {null : U} {atomic : (U -> Prop) -> Prop}
    {desc : (U -> Prop) -> U} (L : FreeDescLogic null atomic desc) (phi : U -> Prop) (x : U)
    (hx0 : Not (x = null)) (hx : phi x) (huniq : forall y, Not (y = null) -> phi y -> Is null x y) :
    Is null x (desc phi) :=
  (L.description phi (Is null x) (L.identity_atomic x)).mpr
    (Exists.intro x (And.intro hx0 (And.intro hx (And.intro huniq (And.intro hx0 rfl)))))

/-- Description Theorem 2 (O&Z 1991 p. 514; Blumson lemma_1): if something is the phi, the
    phi is phi. -/
theorem desc_thm2 {U : Type} {null : U} {atomic : (U -> Prop) -> Prop}
    {desc : (U -> Prop) -> U} (L : FreeDescLogic null atomic desc) (phi : U -> Prop) (a : U)
    (h : Is null a (desc phi)) : phi (desc phi) := by
  cases (L.description phi (Is null a) (L.identity_atomic a)).mp h with
  | intro x hx =>
    have hax : a = x := hx.2.2.2.2
    have had : a = desc phi := h.2
    rw [<- had, hax]
    exact hx.2.1

/-- Description Theorem 3 (O&Z 2011 p. 345; Blumson description_theorem_3): if an ATOMIC
    predicate is true of the phi, the phi denotes. It rests on negativity. -/
theorem desc_thm3 {U : Type} {null : U} {atomic : (U -> Prop) -> Prop}
    {desc : (U -> Prop) -> U} (L : FreeDescLogic null atomic desc) (psi phi : U -> Prop)
    (ha : atomic psi) (h : psi (desc phi)) : Not (desc phi = null) := by
  intro e
  rw [e] at h
  exact L.negativity psi ha h

end Core.Descriptions

namespace Core.Greater

open Core.Descriptions (Is FEx)

/-- phi1 of O&Z: x can be conceived and nothing greater than x can be conceived. -/
def NoneGreater {U : Type} (null : U) (C : U -> Prop) (G : U -> U -> Prop) : U -> Prop :=
  fun x => C x /\ Not (FEx null (fun y => G y x /\ C y))

/-- Connectedness of "greater than" (O&Z 1991, the meaning postulate for G; Blumson
    connectivity): of two distinct things, one is greater. -/
def Connected {U : Type} (null : U) (G : U -> U -> Prop) : Prop :=
  forall x, Not (x = null) -> forall y, Not (y = null) -> G x y \/ G y x \/ Is null x y

/-- No maximum: every conceivable thing has a greater conceivable thing (any conceivable
    island can be improved, e.g. one more palm tree; Plantinga, as reported by the Stanford
    Encyclopedia of Philosophy, "Ontological Arguments", Sec. 11; Rushby 2013, Sec. 4). -/
def NoMaximum {U : Type} (null : U) (C : U -> Prop) (G : U -> U -> Prop) : Prop :=
  forall x, Not (x = null) -> C x -> exists y, Not (y = null) /\ G y x /\ C y

/-- Lemma 2 of O&Z 1991 (p. 518, as cited by Blumson): with connectedness, at most one thing
    satisfies NoneGreater. -/
theorem unique_none_greater {U : Type} {null : U} (C : U -> Prop) (G : U -> U -> Prop)
    (conn : Connected null G) (x : U) (hx0 : Not (x = null)) (hx : NoneGreater null C G x) :
    forall y, Not (y = null) -> NoneGreater null C G y -> Is null x y := by
  intro y hy0 hy
  cases conn x hx0 y hy0 with
  | inl hxy => exact False.elim (hy.2 (Exists.intro x (And.intro hx0 (And.intro hxy hx.1))))
  | inr h =>
    cases h with
    | inl hyx => exact False.elim (hx.2 (Exists.intro y (And.intro hy0 (And.intro hyx hy.1))))
    | inr e => exact e

end Core.Greater

namespace Classics.Anselm

open Core.Greater (NoneGreater Connected NoMaximum)

open Core.Descriptions (Is FEx FreeDescLogic)

/-! ### A negative free logic of definite descriptions

  Oppenheimer and Zalta (1991, pp. 511-514) read "that than which none greater can be
  conceived" as a definite description in a free logic: a description may fail to denote,
  and an atomic predication with a non-denoting term is false. As in Blumson's Isabelle
  embedding, every Lean term denotes, so a NULL individual `null` stands for "denotes
  nothing"; the free quantifiers range over the individuals other than `null`; `atomic` is a
  predicate of predicates, and it is a PREMISE, never built in, which predicates are atomic.
  The logic is a structure of three axioms (`FreeDescLogic`), taken as an explicit hypothesis.
  `Is`, `FEx`, `FreeDescLogic` and the three Description Theorems are the shared
  definitions of Proofs/Core/Descriptions.lean; the theorems keep their names here. -/

variable {U : Type}

variable {null : U} {atomic : (U -> Prop) -> Prop} {desc : (U -> Prop) -> U}

/-- Description Theorem 1 (O&Z 1991 p. 513): if x is the only phi, x is the phi. -/
theorem desc_thm1 (L : FreeDescLogic null atomic desc) (phi : U -> Prop) (x : U)
    (hx0 : Not (x = null)) (hx : phi x) (huniq : forall y, Not (y = null) -> phi y -> Is null x y) :
    Is null x (desc phi) :=
  Core.Descriptions.desc_thm1 L phi x hx0 hx huniq

/-- Description Theorem 2 (O&Z 1991 p. 514; Blumson lemma_1): if something is the phi, the
    phi is phi. -/
theorem desc_thm2 (L : FreeDescLogic null atomic desc) (phi : U -> Prop) (a : U)
    (h : Is null a (desc phi)) : phi (desc phi) :=
  Core.Descriptions.desc_thm2 L phi a h

/-- Description Theorem 3 (O&Z 2011 p. 345; Blumson description_theorem_3): if an ATOMIC
    predicate is true of the phi, the phi denotes. It rests on negativity. -/
theorem desc_thm3 (L : FreeDescLogic null atomic desc) (psi phi : U -> Prop)
    (ha : atomic psi) (h : psi (desc phi)) : Not (desc phi = null) :=
  Core.Descriptions.desc_thm3 L psi phi ha h

/-! ### A0031 - Anselm, Proslogion II -/

/-- Premise 1 (O&Z 1991): something conceivable is such that nothing greater can be
    conceived ("it exists in the understanding"). -/
def Premise1 (null : U) (C : U -> Prop) (G : U -> U -> Prop) : Prop :=
  FEx null (NoneGreater null C G)

/-- Premise 2 (O&Z 1991, 2011): if that than which none greater can be conceived does not
    exist in reality, something greater than it can be conceived. -/
def Premise2 (null : U) (desc : (U -> Prop) -> U) (C : U -> Prop) (G : U -> U -> Prop)
    (E : U -> Prop) : Prop :=
  Not (E (desc (NoneGreater null C G))) ->
    FEx null (fun y => G y (desc (NoneGreater null C G)) /\ C y)

/-- Lemma 2 (O&Z 1991 p. 518, as cited by Blumson): with connectedness, at most one thing
    satisfies phi1. -/
theorem lemma2 (C : U -> Prop) (G : U -> U -> Prop) (conn : Connected null G) (x : U)
    (hx0 : Not (x = null)) (hx : NoneGreater null C G x) :
    forall y, Not (y = null) -> NoneGreater null C G y -> Is null x y :=
  Core.Greater.unique_none_greater C G conn x hx0 hx

/-- A0031 (VALID) Anselm's argument in the Oppenheimer-Zalta 1991 reading: from the logic of
    descriptions, Premise 1, Premise 2 and connectedness, that than which none greater can
    be conceived exists in reality (E!g). Reproduces the published verdict: O&Z 1991
    (section "The Ontological Argument": valid); Blumson, AFP 2017, Sec. 4 (verified in
    Isabelle/HOL with the same premises). Proof: Premise 1 and Lemma 2 give a unique phi1;
    Description Theorem 1 makes it the phi1; Description Theorem 2 gives phi1 of the
    description; by reductio, Premise 2 contradicts "nothing greater can be conceived".
    Negativity is not used, as Blumson notes. -/
theorem anselm_valid_OZ1991 (L : FreeDescLogic null atomic desc) (C : U -> Prop)
    (G : U -> U -> Prop) (E : U -> Prop) (premise1 : Premise1 null C G)
    (premise2 : Premise2 null desc C G E) (connected : Connected null G) :
    E (desc (NoneGreater null C G)) := by
  cases premise1 with
  | intro x hx =>
    have hd : Is null x (desc (NoneGreater null C G)) :=
      desc_thm1 L _ x hx.1 hx.2 (lemma2 C G connected x hx.1 hx.2)
    have hphi := desc_thm2 L _ x hd
    apply Classical.byContradiction
    intro hne
    exact hphi.2 (premise2 hne)

/-- A0031 (VALID, with G atomic) The simplified argument found by Prover9 (O&Z 2011, Sec. 3.4):
    Premise 2 alone, without Premise 1 and without connectedness. Our verdict agrees with
    Blumson (AFP 2017, Sec. 5, theorem Prover9Argument): it is valid once "greater than" is
    declared ATOMIC (`G_atomic`), which lets Description Theorem 3 show that the description
    denotes. O&Z 2011 call it valid with Premise 2 as the single non-logical premise: in their
    first-order rendering every non-logical predicate is atomic by construction, so G_atomic
    is there implicitly (Blumson, Sec. 7). Without it the argument fails:
    `anselm_simplified_needs_G_atomic`. -/
theorem anselm_valid_simplified (L : FreeDescLogic null atomic desc) (C : U -> Prop)
    (G : U -> U -> Prop) (E : U -> Prop) (premise2 : Premise2 null desc C G E)
    (G_atomic : forall x, atomic (G x)) : E (desc (NoneGreater null C G)) := by
  apply Classical.byContradiction
  intro hne
  cases premise2 hne with
  | intro h hh =>
    have hden : Not (desc (NoneGreater null C G) = null) :=
      desc_thm3 L (G h) _ (G_atomic h) hh.2.1
    have hphi := desc_thm2 L _ _ (And.intro hden rfl)
    exact hphi.2 (Exists.intro h hh)

/-- Circularity (Garbacz 2012, as reported by Rushby 2013 Sec. 4 and Blumson Sec. 6): with G
    atomic, Premise 2 is EQUIVALENT to the conclusion. A critic may therefore reject it as
    begging the question; the logic cannot settle that, it only shows the equivalence. -/
theorem anselm_premise2_iff_conclusion (L : FreeDescLogic null atomic desc) (C : U -> Prop)
    (G : U -> U -> Prop) (E : U -> Prop) (G_atomic : forall x, atomic (G x)) :
    Premise2 null desc C G E <-> E (desc (NoneGreater null C G)) :=
  Iff.intro (fun p2 => anselm_valid_simplified L C G E p2 G_atomic)
    (fun hE hne => absurd hE hne)

/-- Countermodel, definite descriptions: two individuals, `false` is the null one and
    `true` the only real one; the phi is `true` if `true` is phi, otherwise nothing. -/
noncomputable def cmDesc (phi : Bool -> Prop) : Bool :=
  @ite Bool (phi true) (Classical.propDecidable _) true false

/-- Countermodel, atomic predicates: exactly those false of the null individual. -/
def cmAtomic (psi : Bool -> Prop) : Prop := Not (psi false)

/-- The countermodel satisfies the logic of descriptions. -/
theorem cm_logic : FreeDescLogic false cmAtomic cmDesc where
  negativity := fun _ h => h
  identity_atomic := fun _ h => h.1 h.2
  description := by
    intro phi psi hpsi
    by_cases hp : phi true
    case pos =>
      have hd : cmDesc phi = true := ite_eq_left hp
      rw [hd]
      apply Iff.intro
      case mp =>
        intro h
        refine Exists.intro true (And.intro (fun e => Bool.noConfusion e) (And.intro hp (And.intro ?_ h)))
        intro y hy _
        cases y
        case false => exact absurd rfl hy
        case true => exact And.intro (fun e => Bool.noConfusion e) rfl
      case mpr =>
        intro h
        cases h with
        | intro x hx =>
          cases x
          case false => exact absurd rfl hx.1
          case true => exact hx.2.2.2
    case neg =>
      have hd : cmDesc phi = false := ite_eq_right hp
      rw [hd]
      apply Iff.intro
      case mp => exact fun h => absurd h hpsi
      case mpr =>
        intro h
        cases h with
        | intro x hx =>
          cases x
          case false => exact absurd rfl hx.1
          case true => exact absurd hx.2.1 hp

/-- The simplified argument needs G atomic (and the 1991 argument needs Premise 1): in the
    countermodel everything can be conceived, everything is greater than everything (so G is
    true of the null individual, hence NOT atomic) and nothing exists in reality. The logic,
    Premise 2 and connectedness hold, Premise 1 fails, and the conclusion fails.
    Reproduces Blumson, AFP 2017, Sec. 5 ("Isabelle not only fails to verify this argument,
    but finds a counterexample using nitpick"); this countermodel is ours, built by hand. -/
theorem anselm_simplified_needs_G_atomic :
    FreeDescLogic false cmAtomic cmDesc /\
    Premise2 false cmDesc (fun _ => True) (fun _ _ => True) (fun _ => False) /\
    Connected false (fun _ _ => True) /\
    Not (Premise1 false (fun _ => True) (fun _ _ => True)) /\
    Not ((fun (_ : Bool) => False) (cmDesc (NoneGreater false (fun _ => True) (fun _ _ => True)))) /\
    Not (forall x, cmAtomic ((fun (_ _ : Bool) => True) x)) := by
  have hex : FEx false (fun (y : Bool) => True /\ True) :=
    Exists.intro true (And.intro (fun e => Bool.noConfusion e) (And.intro trivial trivial))
  refine And.intro cm_logic (And.intro ?p2 (And.intro ?conn (And.intro ?np1 (And.intro ?nc ?nat))))
  case p2 => exact fun _ => hex
  case conn => exact fun _ _ _ _ => Or.inl trivial
  case np1 =>
    intro h
    cases h with
    | intro x hx => exact hx.2.2 hex
  case nc => exact fun h => h
  case nat => exact fun h => h true trivial

/-- A0031 (VALID) Rushby's PVS formalization (2013, Sec. 3): beings with a trichotomous
    "greater than", P1 (some being has none greater), `someone` (some being really exists),
    `reality_trumps` (a being that really exists is greater than one that does not). Then
    the greatest being is unique and really exists. Reproduces the published verdict:
    Rushby 2013, God_exists "PROVED", proof chain complete, axioms P1, reality_trumps,
    someone. No free logic: "the greatest" is stated as a unique witness. -/
theorem anselm_valid_rushby {B : Type} (gt : B -> B -> Prop) (RE : B -> Prop)
    (trichotomy : forall x y, gt x y \/ gt y x \/ x = y)
    (P1 : exists x, Not (exists y, gt y x))
    (someone : exists x, RE x)
    (reality_trumps : forall x y, RE x -> Not (RE y) -> gt x y) :
    exists g, Not (exists y, gt y g) /\ (forall h, Not (exists y, gt y h) -> h = g) /\ RE g := by
  cases P1 with
  | intro g hg =>
    refine Exists.intro g (And.intro hg (And.intro ?uniq ?real))
    case uniq =>
      intro h hh
      cases trichotomy h g with
      | inl hhg => exact False.elim (hg (Exists.intro h hhg))
      | inr r =>
        cases r with
        | inl hgh => exact False.elim (hh (Exists.intro g hgh))
        | inr e => exact e
    case real =>
      apply Classical.byContradiction
      intro hn
      cases someone with
      | intro x hx => exact hg (Exists.intro x (reality_trumps x g hx hn))

/-- Rushby's P1 is needed: on the natural numbers with "greater" = larger, trichotomy,
    `someone` and `reality_trumps` hold (everything really exists), but no number has none
    greater. The same model is the "one more palm tree" of the island reply (A0032). -/
theorem rushby_needs_P1 :
    (forall x y : Nat, x > y \/ y > x \/ x = y) /\
    (exists x : Nat, (fun _ => True) x) /\
    (forall x y : Nat, (fun _ => True) x -> Not ((fun (_ : Nat) => True) y) -> x > y) /\
    Not (exists x : Nat, Not (exists y : Nat, y > x)) := by
  refine And.intro ?tri (And.intro (Exists.intro 0 trivial) (And.intro ?tr ?np1))
  case tri =>
    intro x y
    cases Nat.lt_or_ge y x with
    | inl h => exact Or.inl h
    | inr h =>
      cases Nat.eq_or_lt_of_le h with
      | inl e => exact Or.inr (Or.inr e)
      | inr h2 => exact Or.inr (Or.inl h2)
  case tr => exact fun _ _ _ h => False.elim (h trivial)
  case np1 =>
    intro h
    cases h with
    | intro x hx => exact hx (Exists.intro (x + 1) (Nat.lt_succ_self x))

/-! ### A0032 - Gaunilo's "perfect island" -/

/-- A0032 (VALID form) Gaunilo's parody, 1991 form: read the same vocabulary over islands
    (`CI` "can be conceived", `GI` "is a greater island", `EI` "exists in reality"). With the
    parallel Premise 1, Premise 2 and connectedness, the island than which none greater can
    be conceived exists in reality. The proof is Anselm's own, instantiated: the FORM is
    valid, so the parody cannot fault the logic; it must fault a premise. -/
theorem gaunilo_island_valid (L : FreeDescLogic null atomic desc) (CI : U -> Prop)
    (GI : U -> U -> Prop) (EI : U -> Prop) (premise1 : Premise1 null CI GI)
    (premise2 : Premise2 null desc CI GI EI) (connected : Connected null GI) :
    EI (desc (NoneGreater null CI GI)) :=
  anselm_valid_OZ1991 L CI GI EI premise1 premise2 connected

/-- A0032 (VALID form) Gaunilo's parody, simplified (2011) form: Premise 2 for islands and
    "greater island" atomic suffice, as for Anselm. -/
theorem gaunilo_island_simplified_valid (L : FreeDescLogic null atomic desc) (CI : U -> Prop)
    (GI : U -> U -> Prop) (EI : U -> Prop) (premise2 : Premise2 null desc CI GI EI)
    (G_atomic : forall x, atomic (GI x)) : EI (desc (NoneGreater null CI GI)) :=
  anselm_valid_simplified L CI GI EI premise2 G_atomic

/-- A0032 (the reply, 1991 form) No maximum makes Premise 1 FALSE for islands: there is no
    conceivable island than which none greater can be conceived. This is the premise the
    reply blocks (Rushby 2013, Sec. 4: "Gaunilo's objection can be refuted by noting that P1
    is surely false for his interpretation"). -/
theorem gaunilo_blocked_premise1 (C : U -> Prop) (G : U -> U -> Prop)
    (no_maximum : NoMaximum null C G) : Not (Premise1 null C G) := by
  intro h
  cases h with
  | intro x hx =>
    cases no_maximum x hx.1 hx.2.1 with
    | intro y hy => exact hx.2.2 (Exists.intro y (And.intro hy.1 (And.intro hy.2.1 hy.2.2)))

/-- A0032 (the reply, simplified form) The simplified form has no Premise 1, so the reply must
    hit Premise 2: with no maximum, "greater island" atomic and "exists in reality" atomic,
    Premise 2 for islands is FALSE. Both atomicity premises carry weight here: G atomic in
    the branch where the island does not exist, E atomic in the branch where it does
    (`gaunilo_premise2_needs_E_atomic`). -/
theorem gaunilo_blocked_premise2 (L : FreeDescLogic null atomic desc) (C : U -> Prop)
    (G : U -> U -> Prop) (E : U -> Prop) (G_atomic : forall x, atomic (G x))
    (E_atomic : atomic E) (no_maximum : NoMaximum null C G) :
    Not (Premise2 null desc C G E) := by
  intro p2
  have hden : Not (desc (NoneGreater null C G) = null) := by
    by_cases hE : E (desc (NoneGreater null C G))
    case pos => exact desc_thm3 L E _ E_atomic hE
    case neg =>
      cases p2 hE with
      | intro h hh => exact desc_thm3 L (G h) _ (G_atomic h) hh.2.1
  have hphi := desc_thm2 L _ _ (And.intro hden rfl)
  cases no_maximum _ hden hphi.1 with
  | intro y hy => exact hphi.2 (Exists.intro y (And.intro hy.1 (And.intro hy.2.1 hy.2.2)))

/-- Without the reply Premise 1 can be true: one island, nothing greater than anything, so
    that island is one than which none greater can be conceived. -/
theorem gaunilo_needs_no_maximum :
    Premise1 false (fun (_ : Bool) => True) (fun _ _ => False) :=
  Exists.intro true (And.intro (fun e => Bool.noConfusion e)
    (And.intro trivial (fun h => match h with | Exists.intro _ hy => hy.2.1)))

/-- `gaunilo_blocked_premise2` needs "exists in reality" atomic: in the two-individual model
    of `cm_logic`, with every island conceivable, an island greater than another iff the
    other is the real one, and "exists in reality" true of everything (also of the null
    individual, so NOT atomic), no maximum and G atomic hold and Premise 2 holds too. The
    description denotes nothing (it is `false`, the null individual), yet E is true of it:
    a conclusion "the island exists" that says nothing. -/
theorem gaunilo_premise2_needs_E_atomic :
    NoMaximum false (fun (_ : Bool) => True) (fun _ x => x = true) /\
    (forall x, cmAtomic ((fun (_ x : Bool) => x = true) x)) /\
    Premise2 false cmDesc (fun _ => True) (fun _ x => x = true) (fun _ => True) /\
    Not (cmAtomic (fun _ => True)) := by
  refine And.intro ?nm (And.intro ?ga (And.intro ?p2 ?na))
  case nm =>
    intro x hx _
    cases x
    case false => exact absurd rfl hx
    case true => exact Exists.intro true (And.intro (fun e => Bool.noConfusion e) (And.intro rfl trivial))
  case ga => exact fun _ e => Bool.noConfusion e
  case p2 => exact fun h => False.elim (h trivial)
  case na => exact fun h => h trivial

/-- The reply is consistent: on the natural numbers (0 the null island, the others counted
    by palm trees, more is greater) every real island has a greater one. -/
theorem palm_trees_no_maximum : NoMaximum (0 : Nat) (fun _ => True) (fun y x => x < y) :=
  fun x _ _ => Exists.intro (x + 1) (And.intro (Nat.succ_ne_zero x) (And.intro (Nat.lt_succ_self x) trivial))

theorem gaunilo_island_valid_twin (L : FreeDescLogic null atomic desc) (CI : U -> Prop)
    (GI : U -> U -> Prop) (EI : U -> Prop) (premise1 : Premise1 null CI GI)
    (premise2 : Premise2 null desc CI GI EI) (connected : Connected null GI) :
    EI (desc (NoneGreater null CI GI)) := by
  first | assumption | trivial | grind | solve_by_elim [gaunilo_island_valid]

theorem gaunilo_blocked_premise1_twin (C : U -> Prop) (G : U -> U -> Prop)
    (no_maximum : NoMaximum null C G) : Not (Premise1 null C G) := by
  first | assumption | trivial | grind | solve_by_elim [gaunilo_blocked_premise1]

theorem gaunilo_blocked_premise2_twin (L : FreeDescLogic null atomic desc) (C : U -> Prop)
    (G : U -> U -> Prop) (E : U -> Prop) (G_atomic : forall x, atomic (G x))
    (E_atomic : atomic E) (no_maximum : NoMaximum null C G) :
    Not (Premise2 null desc C G E) := by
  first | assumption | trivial | grind | solve_by_elim [gaunilo_blocked_premise2]

-- CONTROL A0032.1 gaunilo_island_valid: drop premise "premise1" (the island version of A0031.1)
theorem gaunilo_island_valid_control (L : FreeDescLogic null atomic desc) (CI : U -> Prop)
    (GI : U -> U -> Prop) (EI : U -> Prop)
    (premise2 : Premise2 null desc CI GI EI) (connected : Connected null GI) :
    EI (desc (NoneGreater null CI GI)) := by
  first | assumption | trivial | grind | solve_by_elim [gaunilo_island_valid]

-- CONTROL A0032.2 gaunilo_blocked_premise1: drop premise "no_maximum" (gaunilo_needs_no_maximum is a model)
theorem gaunilo_blocked_premise1_control (C : U -> Prop) (G : U -> U -> Prop) :
    Not (Premise1 null C G) := by
  first | assumption | trivial | grind | solve_by_elim [gaunilo_blocked_premise1]

-- CONTROL A0032.3 gaunilo_blocked_premise2: drop premise "E_atomic" (gaunilo_premise2_needs_E_atomic is a model)
theorem gaunilo_blocked_premise2_control (L : FreeDescLogic null atomic desc) (C : U -> Prop)
    (G : U -> U -> Prop) (E : U -> Prop) (G_atomic : forall x, atomic (G x))
    (no_maximum : NoMaximum null C G) :
    Not (Premise2 null desc C G E) := by
  first | assumption | trivial | grind | solve_by_elim [gaunilo_blocked_premise2]

end Classics.Anselm
