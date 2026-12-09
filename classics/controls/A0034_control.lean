/-
  NEGATIVE CONTROL for A0034 (was K7) - Aquinas, Tertia via (possibility and necessity): the quantifier shift, the premises that repair it, the regress of caused necessities

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): the bare quantifier shift asked as a general law (its positive form; tertia_step_invalid is a countermodel), then the repaired step with a DECISIVE premise removed (finitely_many; began), then the whole Tertia via without no_regress; each has a countermodel in the file, same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Regress

/-- A well-founded relation has a minimal element in every non-empty collection. -/
theorem wf_min {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) (S : A -> Prop)
    (h : exists a, S a) : exists m, S m /\ forall y, R y m -> Not (S y) := by
  apply Classical.byContradiction
  intro hno
  have none : forall x, Not (S x) := fun x =>
    WellFounded.induction (C := fun x => Not (S x)) wf x
      (fun z ih hz => hno (Exists.intro z (And.intro hz (fun y hy hSy => ih y hy hSy))))
  cases h with
  | intro a ha => exact none a ha

/-- A well-founded relation is irreflexive: nothing precedes itself. -/
theorem wf_irrefl {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) :
    forall x, Not (R x x) := fun x =>
  WellFounded.induction (C := fun x => Not (R x x)) wf x (fun z ih hz => ih z hz hz)

end Core.Regress

namespace Core.Modal

/-- A modal proposition: true or false at each possible world. -/
abbrev MProp (W : Type) := W -> Prop

/-- Validity: true at every world. -/
def Valid {W : Type} (p : MProp W) : Prop := forall w, p w

end Core.Modal

namespace Classics.Aquinas

open Core.Modal (MProp Valid)

/-! ### A lemma on well-founded relations

  "No infinite regress" is stated as WELL-FOUNDEDNESS of the relation "y moves x" (or "y
  causes the necessity of x"): every non-empty collection has a member with no predecessor
  in the collection. Lean's `WellFounded` is a premise of each theorem, never built in.
  The two lemmas are proved once in Proofs/Core/Regress.lean and keep their names here. -/

/-- A well-founded relation has a minimal element in every non-empty collection. -/
theorem wf_min {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) (S : A -> Prop)
    (h : exists a, S a) : exists m, S m /\ forall y, R y m -> Not (S y) :=
  Core.Regress.wf_min wf S h

/-! ### A0034 - Tertia via (the argument from possibility and necessity)

  Things `D`, times `T`, `Ex x t` "x exists at time t". Aquinas glosses "possible not to be"
  temporally: "quod possibile est non esse, quandoque non est" (what can not-be, at some
  time is not). We keep that gloss: `Contingent x` = at some time x does not exist;
  `Necessary x` = x exists at every time. -/

/-- Contingent: at some time x does not exist. -/
def Contingent {D T : Type} (Ex : D -> T -> Prop) (x : D) : Prop := exists t, Not (Ex x t)

/-- Necessary: x exists at every time (validity of Proofs/Core/Modal.lean, with times as the
    points). -/
def Necessary {D T : Type} (Ex : D -> T -> Prop) (x : D) : Prop := Valid (Ex x)

/-- A0034 (INVALID) The step "if everything is possible not to be, at some time nothing was"
    read literally: from "each thing at some time does not exist" to "at some time nothing
    exists" (a quantifier shift, "forall exists" to "exists forall"). Countermodel: two
    things, two times, each thing exists exactly at its own time. Each fails to exist at
    some time; at every time something exists. Published verdict (informal): the step is
    fallacious on this reading (SEP, Cosmological Argument, Sec. 5.2, citing Rowe 1975,
    Plantinga 1967, Kenny 1969 for the modal version; Haldane: "fallacious only on a temporal
    reading"). -/
theorem tertia_step_invalid :
    (forall x : Bool, Contingent (fun (x t : Bool) => x = t) x) /\
    Not (exists t : Bool, forall x : Bool, Not ((fun (x t : Bool) => x = t) x t)) := by
  refine And.intro ?c ?n
  case c => intro x; exact Exists.intro (!x) (by cases x <;> decide)
  case n =>
    intro h
    cases h with
    | intro t ht => exact ht t rfl

/-- Lemma: finitely many things (a list covering them), each with a beginning, and a past in
    which any two moments have an earlier common moment: there is a moment before which none
    of the listed things exists. -/
theorem common_beginning {D T : Type} (Ex : D -> T -> Prop) (before : T -> T -> Prop)
    (trans : forall a b c, before a b -> before b c -> before a c)
    (common_past : forall a b, exists c, before c a /\ before c b) (now : T)
    (began : forall x, exists b, forall t, before t b -> Not (Ex x t)) :
    forall l : List D, exists B, forall x, List.Mem x l -> forall t, before t B -> Not (Ex x t) := by
  intro l
  induction l with
  | nil => exact Exists.intro now (fun x hx => nomatch hx)
  | cons y ys ih =>
    cases ih with
    | intro Bys hBys =>
      cases began y with
      | intro by_ hby =>
        cases common_past by_ Bys with
        | intro c hc =>
          refine Exists.intro c ?_
          intro x hx t ht
          cases hx with
          | head => exact hby t (trans t c by_ ht hc.1)
          | tail _ hm => exact hBys x hm t (trans t c Bys ht hc.2)

/-- A0034 (VALID with named premises) The step becomes valid when three premises are added:
    `finitely_many` (a finite list of all things), `began` (each contingent thing has a
    beginning: "found to be generated and to corrupt"), and `common_past` (any two moments
    have an earlier common moment: the past has no first moment, i.e. an infinite past),
    plus transitivity of "before" and some moment `now`. Then at some moment, earlier than
    `now`, nothing exists. Without `finitely_many` or without `began` the step fails
    (`tertia_step_needs_finitely_many`, `tertia_step_needs_began`). Our verdict, new formal
    work; the finite-and-infinite-past reading is one of those discussed in the literature
    the SEP entry cites, not a claim about Aquinas's intent. -/
theorem tertia_step_valid {D T : Type} (Ex : D -> T -> Prop) (before : T -> T -> Prop)
    (trans : forall a b c, before a b -> before b c -> before a c)
    (common_past : forall a b, exists c, before c a /\ before c b) (now : T)
    (finitely_many : exists l : List D, forall x, List.Mem x l)
    (began : forall x, exists b, forall t, before t b -> Not (Ex x t)) :
    exists t, before t now /\ forall x, Not (Ex x t) := by
  cases finitely_many with
  | intro l hl =>
    cases common_beginning Ex before trans common_past now began l with
    | intro B hB =>
      cases common_past B now with
      | intro t ht => exact Exists.intro t (And.intro ht.2 (fun x => hB x (hl x) t ht.1))

/-- `finitely_many` is decisive. Countermodel: integer times, one thing for each integer,
    thing x exists from time x on. Each thing began (and is contingent), the past is
    infinite, yet at every time t the thing t exists. -/
theorem tertia_step_needs_finitely_many :
    (forall a b c : Int, a < b -> b < c -> a < c) /\
    (forall a b : Int, exists c, c < a /\ c < b) /\
    (forall x : Int, exists b : Int, forall t, t < b -> Not (x <= t)) /\
    (forall x : Int, Contingent (fun (x t : Int) => x <= t) x) /\
    Not (exists t : Int, forall x : Int, Not (x <= t)) := by
  refine And.intro ?tr (And.intro ?cp (And.intro ?bg (And.intro ?ct ?ne)))
  case tr => intro a b c h1 h2; omega
  case cp => intro a b; exact Exists.intro (min a b - 1) (by omega)
  case bg => intro x; exact Exists.intro x (fun t ht h => by omega)
  case ct => intro x; exact Exists.intro (x - 1) (by omega)
  case ne =>
    intro h
    cases h with
    | intro t ht => exact ht t (Int.le_refl t)

/-- `began` is decisive. Countermodel: integer times, two things; `true` has always existed
    and ceases after time 0, `false` begins at time 0 and never ceases. Finitely many things,
    infinite past, each contingent (each fails to exist at some time), yet at every time one
    of them exists. -/
theorem tertia_step_needs_began :
    (exists l : List Bool, forall x, List.Mem x l) /\
    (forall x : Bool, Contingent (fun (x : Bool) (t : Int) => (x = true /\ t <= 0) \/ (x = false /\ 0 <= t)) x) /\
    Not (exists t : Int, forall x : Bool, Not ((x = true /\ t <= 0) \/ (x = false /\ 0 <= t))) := by
  refine And.intro ?fm (And.intro ?ct ?ne)
  case fm =>
    refine Exists.intro [true, false] (fun x => ?_)
    cases x
    case true => exact List.Mem.head _
    case false => exact List.Mem.tail _ (List.Mem.head _)
  case ct =>
    intro x
    cases x
    case false => exact Exists.intro (-1) (by decide)
    case true => exact Exists.intro 1 (by decide)
  case ne =>
    intro h
    cases h with
    | intro t ht =>
      cases Int.le_total t 0 with
      | inl h0 => exact ht true (Or.inl (And.intro rfl h0))
      | inr h0 => exact ht false (Or.inr (And.intro rfl h0))

/-- A0034 (VALID with named premises) The whole Tertia via. First half: if every thing were
    contingent, then (`tertia_step_valid`, with `began` restricted to contingent things) at
    some time before now nothing existed; "what does not exist begins to exist only through
    something already existing" (`nothing_from_nothing`) then gives nothing now, against
    `something_now`; so some thing is necessary. Second half: "every necessary thing either
    has its necessity caused by another, or not"; the causes of necessity are themselves
    necessary (`cause_necessary`), and there is no infinite regress of caused necessities
    (`no_regress`, well-foundedness of "y causes the necessity of x"); so some necessary
    thing has its necessity of itself: nothing causes it. Text: ST I q.2 a.3 co. Our
    verdict, new formal work. What the conclusion does NOT say: that this being is unique,
    or that it is God (A0035 (c), `hume_material_world_consistent`). -/
theorem tertia_via_valid {D T : Type} (Ex : D -> T -> Prop) (before : T -> T -> Prop)
    (causes : D -> D -> Prop)
    (trans : forall a b c, before a b -> before b c -> before a c)
    (common_past : forall a b, exists c, before c a /\ before c b) (now : T)
    (finitely_many : exists l : List D, forall x, List.Mem x l)
    (began : forall x, Contingent Ex x -> exists b, forall t, before t b -> Not (Ex x t))
    (nothing_from_nothing : forall t s, before t s -> (forall x, Not (Ex x t)) ->
      forall x, Not (Ex x s))
    (something_now : exists x, Ex x now)
    (cause_necessary : forall y x, causes y x -> Necessary Ex y)
    (no_regress : WellFounded causes) :
    exists g, Necessary Ex g /\ Not (exists y, causes y g) := by
  have hnec : exists x, Necessary Ex x := by
    apply Classical.byContradiction
    intro hno
    have hall : forall x, Contingent Ex x := fun x =>
      Classical.byContradiction (fun hc =>
        hno (Exists.intro x (fun t => Classical.byContradiction (fun ht =>
          hc (Exists.intro t ht)))))
    cases tertia_step_valid Ex before trans common_past now finitely_many
        (fun x => began x (hall x)) with
    | intro t ht =>
      cases something_now with
      | intro x hx => exact nothing_from_nothing t now ht.1 ht.2 x hx
  cases wf_min no_regress (Necessary Ex) hnec with
  | intro g hg =>
    refine Exists.intro g (And.intro hg.1 ?_)
    intro hc
    cases hc with
    | intro y hy => exact hg.2 y hy (cause_necessary y g hy)

/-- The second half needs `no_regress`. Countermodel: necessary beings 0, 1, 2, ..., each
    existing at every time, the necessity of n caused by n + 1 (a cause that is itself
    necessary). Some thing exists, every thing is necessary, nothing is necessary of itself. -/
theorem tertia_second_half_needs_no_regress :
    (forall y x : Nat, y = x + 1 -> Necessary (fun (_ : Nat) (_ : Int) => True) y) /\
    (exists x : Nat, Necessary (fun (_ : Nat) (_ : Int) => True) x) /\
    Not (exists g : Nat, Necessary (fun (_ : Nat) (_ : Int) => True) g /\
      Not (exists y, y = g + 1)) := by
  refine And.intro (fun _ _ _ _ => trivial) (And.intro (Exists.intro 0 (fun _ => trivial)) ?_)
  intro h
  cases h with
  | intro g hg => exact hg.2 (Exists.intro (g + 1) rfl)

theorem tertia_step_valid_twin {D T : Type} (Ex : D -> T -> Prop) (before : T -> T -> Prop)
    (trans : forall a b c, before a b -> before b c -> before a c)
    (common_past : forall a b, exists c, before c a /\ before c b) (now : T)
    (finitely_many : exists l : List D, forall x, List.Mem x l)
    (began : forall x, exists b, forall t, before t b -> Not (Ex x t)) :
    exists t, before t now /\ forall x, Not (Ex x t) := by
  first | assumption | trivial | grind | solve_by_elim [tertia_step_valid] | (apply tertia_step_valid <;> assumption)

theorem tertia_via_valid_twin {D T : Type} (Ex : D -> T -> Prop) (before : T -> T -> Prop)
    (causes : D -> D -> Prop)
    (trans : forall a b c, before a b -> before b c -> before a c)
    (common_past : forall a b, exists c, before c a /\ before c b) (now : T)
    (finitely_many : exists l : List D, forall x, List.Mem x l)
    (began : forall x, Contingent Ex x -> exists b, forall t, before t b -> Not (Ex x t))
    (nothing_from_nothing : forall t s, before t s -> (forall x, Not (Ex x t)) ->
      forall x, Not (Ex x s))
    (something_now : exists x, Ex x now)
    (cause_necessary : forall y x, causes y x -> Necessary Ex y)
    (no_regress : WellFounded causes) :
    exists g, Necessary Ex g /\ Not (exists y, causes y g) := by
  first | assumption | trivial | grind | solve_by_elim [tertia_via_valid] | (apply tertia_via_valid <;> assumption)

-- CONTROL A0034.1 the quantifier shift as a general law: each thing at some time is not, so at some time nothing is (tertia_step_invalid is a countermodel)
theorem tertia_shift_control {D T : Type} (Ex : D -> T -> Prop)
    (all_contingent : forall x, Contingent Ex x) :
    exists t, forall x, Not (Ex x t) := by
  first | assumption | trivial | grind | solve_by_elim [tertia_step_valid] | (apply tertia_step_valid <;> assumption)

-- CONTROL A0034.2 tertia_step_valid: drop premise "finitely_many" (tertia_step_needs_finitely_many is a model)
theorem tertia_step_valid_control_finite {D T : Type} (Ex : D -> T -> Prop) (before : T -> T -> Prop)
    (trans : forall a b c, before a b -> before b c -> before a c)
    (common_past : forall a b, exists c, before c a /\ before c b) (now : T)
    (began : forall x, exists b, forall t, before t b -> Not (Ex x t)) :
    exists t, before t now /\ forall x, Not (Ex x t) := by
  first | assumption | trivial | grind | solve_by_elim [tertia_step_valid] | (apply tertia_step_valid <;> assumption)

-- CONTROL A0034.3 tertia_step_valid: drop premise "began", keep "each thing is contingent" (tertia_step_needs_began is a model)
theorem tertia_step_valid_control_began {D T : Type} (Ex : D -> T -> Prop) (before : T -> T -> Prop)
    (trans : forall a b c, before a b -> before b c -> before a c)
    (common_past : forall a b, exists c, before c a /\ before c b) (now : T)
    (finitely_many : exists l : List D, forall x, List.Mem x l)
    (all_contingent : forall x, Contingent Ex x) :
    exists t, before t now /\ forall x, Not (Ex x t) := by
  first | assumption | trivial | grind | solve_by_elim [tertia_step_valid] | (apply tertia_step_valid <;> assumption)

-- CONTROL A0034.4 tertia_via_valid: drop premise "no_regress" (tertia_second_half_needs_no_regress is a model)
theorem tertia_via_valid_control {D T : Type} (Ex : D -> T -> Prop) (before : T -> T -> Prop)
    (causes : D -> D -> Prop)
    (trans : forall a b c, before a b -> before b c -> before a c)
    (common_past : forall a b, exists c, before c a /\ before c b) (now : T)
    (finitely_many : exists l : List D, forall x, List.Mem x l)
    (began : forall x, Contingent Ex x -> exists b, forall t, before t b -> Not (Ex x t))
    (nothing_from_nothing : forall t s, before t s -> (forall x, Not (Ex x t)) ->
      forall x, Not (Ex x s))
    (something_now : exists x, Ex x now)
    (cause_necessary : forall y x, causes y x -> Necessary Ex y) :
    exists g, Necessary Ex g /\ Not (exists y, causes y g) := by
  first | assumption | trivial | grind | solve_by_elim [tertia_via_valid] | (apply tertia_via_valid <;> assumption)

end Classics.Aquinas
