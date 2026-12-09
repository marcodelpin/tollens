import Proofs.Core.Indiscernibles

/-
  Classic arguments - the Leibniz-Clarke correspondence (1715-1716) on absolute space, and
  Black's two spheres (1952).

  A0072: Leibniz's shift argument against absolute space (Third Paper, sec. 5): "if space was
  an absolute being, there would something happen for which it would be impossible there
  should be a sufficient reason ... why God, preserving the same situations of bodies among
  themselves, should have placed them in space after one certain particular manner, and not
  otherwise; why every thing was not placed the quite contrary way, for instance, by changing
  East into West"; and (Fourth Paper, sec. 6) "To suppose two things indiscernible, is to
  suppose the same thing under two names". With absolute space the shifted world is a
  distinct possibility indiscernible from the actual one; that is INCONSISTENT with the
  principle of sufficient reason read contrastively (a choice between two alternatives needs a
  difference between them) together with God's choice, and, separately, INCONSISTENT with the
  identity of indiscernibles (Core): absolute space with the PSR and the PII is inconsistent
  twice over. Clarke's reply (Second Reply, sec. 1; Third Reply, sec. 2): "in things in their
  own nature indifferent; mere will, without any thing external to influence it, is alone that
  sufficient reason", and (Fourth Reply, secs. 5-6) "Two things, by being exactly alike, do not
  cease to be two": a CONSISTENT model of absolute space in which the contrastive PSR and the
  PII both fail and Clarke's volitional reason holds. Leibniz's relational space is a
  CONSISTENT model of the PSR and the PII, with the shift moving nothing.
  A0073: Black, "The Identity of Indiscernibles" (Mind 1952), as reported by the SEP: "a
  universe where there are only two iron spheres, at a certain distance from each other,
  having the same diameter ... the same colour ... the same temperature": a CONSISTENT model
  in which two distinct things share every quality, including the relational quality "at that
  distance from a sphere"; it refutes the PII for those qualities (Core). The spheres are
  weakly discernible (Saunders 2006, Muller 2015, as reported by the SEP): each is at that
  distance from the other and not from itself.

  Neutral reading: a verdict says what follows from which premises. It does not say whether
  space is absolute, whether the PSR or the PII is true, or whether Black's world is possible.

  Prior formalization (calibration): Lean 4, M. Brantner, "formal-logos",
  TruthCore/Space/TranslationBoundary.lean and its result `controls`: in a one-dimensional
  profile, translations preserve every relative displacement and no deterministic selector of
  absolute configurations from relative data is covariant under all translations; its
  disambiguation note records that "Leibniz demands a contrastive explanation of the selected
  placement; Clarke allows intrinsic volition without an external difference", and that the
  theorem "does not refute Clarke or prove relationalism from PSR alone". A0072 agrees: Clarke's
  model is consistent, and the inconsistency needs the contrastive PSR. The same repository
  has a "Black-style" finite model in which identity of real indiscernibles fails
  (TruthCore/Causality/PureIndiscernibility.lean); A0073 agrees.
-/

namespace Classics.LeibnizClarke

open Core.Indiscernibles

/-! ### A0072 - Leibniz's shift argument and Clarke's reply

  `W`: possible worlds (complete states of the created universe). `qual q w`: the qualitative
  features of a world, everything "God or an angel" could discern in it (SEP "Leibniz's
  Philosophy of Physics", Sec. 5.1), above all the situations of bodies among themselves.
  `shift w`: the same world with every thing placed "the quite contrary way" in space.
  `chosen w`: God creates w. `actual`: the world God created. -/

/-- A0072 (INCONSISTENT) The PSR form (Third Paper, sec. 5). `shift_preserves`: the shift keeps
    every quality, "preserving the same situations of bodies among themselves" (granted by
    both sides). `absolute_space`: with space "an absolute being", the shifted world is not
    the actual one. `created`: God created the actual world. `psr`: Leibniz's principle read
    contrastively: if God chooses w and v is a distinct alternative, some quality of w is
    lacking in v ("a reason ... why God ... should have placed them in space after one certain
    particular manner, and not otherwise"). Together they imply False. -/
theorem shift_psr_inconsistent {Q W : Type} (qual : Q -> W -> Prop) (shift : W -> W)
    (chosen : W -> Prop) (actual : W)
    (shift_preserves : Preserves qual shift)
    (absolute_space : Not (shift actual = actual))
    (created : chosen actual)
    (psr : forall w v, chosen w -> Not (w = v) -> exists q, qual q w /\ Not (qual q v)) :
    False := by
  cases psr actual (shift actual) created (fun h => absolute_space h.symm) with
  | intro q hq => exact hq.2 ((shift_preserves q actual).2 hq.1)

/-- A0072 (INCONSISTENT) The PII form (Fourth Paper, sec. 6: "to suppose that the universe could
    have had at first another position of time and place, than that which it actually had;
    and yet that all the parts of the universe should have had the same situation among
    themselves ... is an impossible fiction"). `shift_preserves` and `absolute_space` as
    above, `pii` the identity of indiscernibles for the qualities (Core): together they imply
    False, without the PSR and without God's choice. -/
theorem shift_pii_inconsistent {Q W : Type} (qual : Q -> W -> Prop) (shift : W -> W) (actual : W)
    (shift_preserves : Preserves qual shift)
    (absolute_space : Not (shift actual = actual))
    (pii : PII qual) : False :=
  absolute_space (pii_fixes_preserving_map qual shift pii shift_preserves actual)

/-- A0072 (CONSISTENT) Clarke's reply. Second Reply, sec. 1: "this sufficient reason is
    oft-times no other, than the mere will of God"; Third Reply, sec. 2: "in things in their
    own nature indifferent; mere will, without any thing external to influence it, is alone
    that sufficient reason"; Fourth Reply, secs. 5-6: "Two things, by being exactly alike, do
    not cease to be two". Model: two worlds, the actual `true` and the shifted `false`, one
    quality true of both (nothing discerns them), God wills and chooses `true`. Then the shift
    preserves every quality, absolute space holds (the shifted world is another world), God
    created the actual world, and Clarke's principle holds (`volitional_reason`: whatever God
    chooses he wills, that is its reason); the contrastive PSR fails, and the PII fails. -/
theorem clarke_model :
    let qual := fun (_ : Unit) (_ : Bool) => True
    let shift := fun (w : Bool) => !w
    let willed := fun (w : Bool) => w = true
    let chosen := willed
    Preserves qual shift /\ Not (shift true = true) /\ chosen true /\
    (forall w, chosen w -> willed w) /\
    Not (forall w v, chosen w -> Not (w = v) -> exists q, qual q w /\ Not (qual q v)) /\
    Not (PII qual) := by
  refine And.intro (fun _ _ => Iff.intro id id) (And.intro Bool.noConfusion (And.intro rfl
    (And.intro (fun _ h => h) (And.intro ?_ ?_))))
  case refine_1 =>
    intro h
    cases h true false rfl Bool.noConfusion with
    | intro q hq => exact hq.2 trivial
  case refine_2 =>
    exact twins_refute_pii _ true false (fun _ => Iff.intro id id) Bool.noConfusion

/-- A0072 (CONSISTENT) Leibniz's relational space (Third Paper, sec. 4: space "an order of
    coexistences"): the shift changes nothing, "the one would exactly be the same thing as the
    other" (sec. 5). Model: two worlds told apart by a quality, the shift the identity, God
    chooses `true`. The shift preserves every quality, God created the actual world, the
    contrastive PSR and the PII both hold; only `absolute_space` fails, so it is the premise
    the two inconsistencies above turn on. -/
theorem relational_model :
    let qual := fun (_ : Unit) (w : Bool) => w = true
    let shift := fun (w : Bool) => w
    let chosen := fun (w : Bool) => w = true
    Preserves qual shift /\ shift true = true /\ chosen true /\
    (forall w v, chosen w -> Not (w = v) -> exists q, qual q w /\ Not (qual q v)) /\
    PII qual := by
  refine And.intro (fun _ _ => Iff.intro id id) (And.intro rfl (And.intro rfl (And.intro ?_ ?_)))
  case refine_1 =>
    intro w v hw hne
    refine Exists.intro () (And.intro hw ?_)
    intro hv
    rw [hw, hv] at hne
    exact hne rfl
  case refine_2 =>
    intro a b h
    cases a <;> cases b
    case false.false => rfl
    case true.true => rfl
    case false.true => exact absurd ((h ()).2 rfl) Bool.noConfusion
    case true.false => exact absurd ((h ()).1 rfl) Bool.noConfusion

/-! ### A0073 - Black's two spheres

  `S`: the things of Black's universe, two spheres (`Bool`). The qualities of `black_qual`:
  `true`, "an iron sphere of that diameter, colour and temperature" (true of both), and
  `false`, "at that distance from a sphere" (a relational quality: there is another sphere).
  `apart x y`: x is at that distance from y. -/

/-- The qualities of Black's universe: intrinsic (`true`) and relational (`false`). -/
def black_qual (q x : Bool) : Prop := Bool.rec (exists y : Bool, Not (y = x)) True q

/-- A0073 (CONSISTENT) Black's world: two distinct spheres that share every quality of the
    family, the relational one included; so the PII for these qualities fails (Core
    `twins_refute_pii`). The SEP calls it "the most influential argument against the Identity
    of Indiscernibles in the history of philosophy"; whether such a world is POSSIBLE is
    what its critics dispute (Hacking 1975: one sphere at a distance from itself), not this
    model. -/
theorem black_spheres :
    Indiscernible black_qual true false /\ Not (true = false) /\ Not (PII black_qual) := by
  have hind : Indiscernible black_qual true false := by
    intro q
    cases q
    case true => exact Iff.intro id id
    case false =>
      exact Iff.intro (fun _ => Exists.intro true Bool.noConfusion)
        (fun _ => Exists.intro false Bool.noConfusion)
  exact And.intro hind (And.intro Bool.noConfusion (twins_refute_pii black_qual true false hind
    Bool.noConfusion))

/-- A0073 (CONSISTENT) Weak discernibility (Saunders 2006, Muller 2015, as reported by the
    SEP): with "at that distance from" a relation that holds between the spheres and not of
    either with itself, the spheres are not related to each other as each is to itself; the
    SEP notes this "does not touch the claim that Black's spheres constitute a counterexample"
    to the PII for qualities, which `black_spheres` shows. -/
theorem black_weakly_discernible :
    let apart := fun (x y : Bool) => Not (x = y)
    apart true false /\ Not (apart true true) /\ Not (apart false false) :=
  And.intro Bool.noConfusion (And.intro (fun h => h rfl) (fun h => h rfl))

/-- A0073 (VALID) With "being identical to x" a quality, for every x, Black's two spheres are
    no longer indiscernible: the PII holds for logical reasons alone (Core
    `pii_with_identity_trivial`). The dispute is about which qualities count, which this
    theorem does not settle. -/
theorem black_with_identity_qualities : PII (fun (x a : Bool) => a = x) :=
  pii_with_identity_trivial

end Classics.LeibnizClarke
