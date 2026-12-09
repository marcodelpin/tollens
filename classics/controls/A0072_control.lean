/-
  NEGATIVE CONTROL for A0072 (was K45) - Leibniz's shift argument against absolute space and Clarke's reply (correspondence 1715-1716)

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): shift_psr_inconsistent without "absolute_space" (relational_model) and without "psr" (clarke_model), shift_pii_inconsistent without "pii" (clarke_model), and the contrastive PSR in Clarke's model; same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Indiscernibles

/-- `a` and `b` are indiscernible with respect to the qualities `qual q`, `q : Q`. -/
def Indiscernible {Q A : Type} (qual : Q -> A -> Prop) (a b : A) : Prop :=
  forall q, qual q a <-> qual q b

/-- The identity of indiscernibles for the family `qual`. -/
def PII {Q A : Type} (qual : Q -> A -> Prop) : Prop :=
  forall a b, Indiscernible qual a b -> a = b

/-- The map `f` preserves every quality of the family. -/
def Preserves {Q A : Type} (qual : Q -> A -> Prop) (f : A -> A) : Prop :=
  forall q a, qual q (f a) <-> qual q a

/-- A quality-preserving map sends each thing to an indiscernible one. -/
theorem preserves_indiscernible {Q A : Type} (qual : Q -> A -> Prop) (f : A -> A)
    (hf : Preserves qual f) (a : A) : Indiscernible qual a (f a) :=
  fun q => (hf q a).symm

/-- With the PII, a quality-preserving map moves nothing. -/
theorem pii_fixes_preserving_map {Q A : Type} (qual : Q -> A -> Prop) (f : A -> A)
    (hpii : PII qual) (hf : Preserves qual f) (a : A) : f a = a :=
  (hpii a (f a) (preserves_indiscernible qual f hf a)).symm

/-- Two distinct things indiscernible in the family refute the PII for that family. -/
theorem twins_refute_pii {Q A : Type} (qual : Q -> A -> Prop) (a b : A)
    (hind : Indiscernible qual a b) (hne : Not (a = b)) : Not (PII qual) :=
  fun hpii => hne (hpii a b hind)

/-- With "being identical to x" a quality for every x, the PII holds for logical reasons
    alone: what has every quality of `a` has the quality "being identical to a". -/
theorem pii_with_identity_trivial {A : Type} : PII (fun (x a : A) => a = x) :=
  fun a _ h => ((h a).1 rfl).symm

end Core.Indiscernibles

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

theorem shift_psr_inconsistent_twin {Q W : Type} (qual : Q -> W -> Prop) (shift : W -> W)
    (chosen : W -> Prop) (actual : W)
    (shift_preserves : Preserves qual shift)
    (absolute_space : Not (shift actual = actual))
    (created : chosen actual)
    (psr : forall w v, chosen w -> Not (w = v) -> exists q, qual q w /\ Not (qual q v)) :
    False := by
  first | assumption | trivial | grind | solve_by_elim [shift_psr_inconsistent] | (apply shift_psr_inconsistent <;> assumption)

theorem shift_pii_inconsistent_twin {Q W : Type} (qual : Q -> W -> Prop) (shift : W -> W) (actual : W)
    (shift_preserves : Preserves qual shift)
    (absolute_space : Not (shift actual = actual))
    (pii : PII qual) : False := by
  first | assumption | trivial | grind | solve_by_elim [shift_pii_inconsistent] | (apply shift_pii_inconsistent <;> assumption)

-- CONTROL A0072.1 shift_psr_inconsistent: drop premise "absolute_space" (relational_model is a model)
theorem absolute_space_control {Q W : Type} (qual : Q -> W -> Prop) (shift : W -> W)
    (chosen : W -> Prop) (actual : W)
    (shift_preserves : Preserves qual shift)
    (created : chosen actual)
    (psr : forall w v, chosen w -> Not (w = v) -> exists q, qual q w /\ Not (qual q v)) :
    False := by
  first | assumption | trivial | grind | solve_by_elim [shift_psr_inconsistent] | (apply shift_psr_inconsistent <;> assumption)

-- CONTROL A0072.2 shift_psr_inconsistent: drop premise "psr" (clarke_model is a model)
theorem psr_control {Q W : Type} (qual : Q -> W -> Prop) (shift : W -> W)
    (chosen : W -> Prop) (actual : W)
    (shift_preserves : Preserves qual shift)
    (absolute_space : Not (shift actual = actual))
    (created : chosen actual) : False := by
  first | assumption | trivial | grind | solve_by_elim [shift_psr_inconsistent] | (apply shift_psr_inconsistent <;> assumption)

-- CONTROL A0072.3 shift_pii_inconsistent: drop premise "pii" (clarke_model is a model)
theorem pii_control {Q W : Type} (qual : Q -> W -> Prop) (shift : W -> W) (actual : W)
    (shift_preserves : Preserves qual shift)
    (absolute_space : Not (shift actual = actual)) : False := by
  first | assumption | trivial | grind | solve_by_elim [shift_pii_inconsistent] | (apply shift_pii_inconsistent <;> assumption)

-- CONTROL A0072.4 the contrastive PSR in the model of clarke_model
theorem clarke_psr_control :
    let qual := fun (_ : Unit) (_ : Bool) => True
    let chosen := fun (w : Bool) => w = true
    forall w v, chosen w -> Not (w = v) -> exists q, qual q w /\ Not (qual q v) := by
  first | assumption | trivial | grind | solve_by_elim [clarke_model] | (apply clarke_model <;> assumption)

end Classics.LeibnizClarke
