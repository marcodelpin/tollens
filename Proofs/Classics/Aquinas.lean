import Proofs.Core.Regress
import Proofs.Core.Modal

/-
  Classic arguments - Aquinas, Summa Theologiae I q.2 a.3 (Prima via, Tertia via), and
  Hume, Dialogues concerning Natural Religion, Part IX.

  Unlike A0028-A0032 this is NEW formal work, not calibration: no machine-checked formalization of
  the First or of the Third Way was found (searches in classics/README.md). The nearest one, the
  Isabelle/HOL entry "Foundations and Limits of Essentially Ordered Causal Regress Arguments"
  (Ramos, Hulak, de Queiroz, Archive of Formal Proofs, August 2026,
  https://www.isa-afp.org/entries/Thomistic_Causal_Arguments.html), reconstructs the SECOND
  Way and declares the First and Third Ways outside its scope. What can be compared with a
  published verdict is the INFORMAL one: the quantifier-shift objection to the Third Way
  (Stanford Encyclopedia of Philosophy, "Cosmological Argument", Sec. 5.2) and Hume's
  objections.

  Sources (checked 2026-12-07):
  - Thomas Aquinas, Summa Theologiae I q.2 a.3, Latin text, Corpus Thomisticum,
    https://www.corpusthomisticum.org/sth1002.html ; English, Fathers of the English Dominican
    Province, New Advent, https://www.newadvent.org/summa/1002.htm
  - D. Hume, Dialogues concerning Natural Religion (1779), Part IX, Project Gutenberg eBook
    4583, https://www.gutenberg.org/ebooks/4583
  - B. Reichenbach, "Cosmological Argument", Stanford Encyclopedia of Philosophy, Sec. 5.2
    and 5.3, https://plato.stanford.edu/entries/cosmological-argument/

  Main declarations: A0033 prima_via_valid (VALID), prima_via_needs_no_regress (countermodel),
  prima_via_not_unique (two first movers); A0034 tertia_step_invalid (countermodel, quantifier
  shift), tertia_step_valid (VALID with named premises), tertia_step_needs_finitely_many,
  tertia_step_needs_began (countermodels), tertia_via_valid (VALID, both halves),
  tertia_second_half_needs_no_regress (countermodel); A0035 hume_infinite_chain_consistent,
  hume_composition_invalid, hume_material_world_consistent (models).
-/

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

/-- A well-founded relation is irreflexive: nothing precedes itself. -/
theorem wf_irrefl {A : Type} {R : A -> A -> Prop} (wf : WellFounded R) :
    forall x, Not (R x x) :=
  Core.Regress.wf_irrefl wf

/-! ### A0033 - Prima via (the argument from motion) -/

/-- x is moved: something moves x. `moves y x` reads "y puts x in motion". -/
def Moved {T : Type} (moves : T -> T -> Prop) (x : T) : Prop := exists y, moves y x

/-- A first mover: it moves something and is put in motion by no other ("primum movens, quod
    a nullo movetur"). -/
def FirstMover {T : Type} (moves : T -> T -> Prop) (m : T) : Prop :=
  (exists x, moves m x) /\ Not (Moved moves m)

/-- Premise "whatever is moved is moved by another" (omne quod movetur ab alio movetur):
    nothing moves itself. -/
def ByAnother {T : Type} (moves : T -> T -> Prop) : Prop := forall x y, moves y x -> Not (y = x)

/-- A0033 (VALID) Prima via. From "no infinite regress of movers" (well-foundedness of "moves")
    and "something is moved" (certum est ... aliqua moveri), a first mover exists: a mover
    put in motion by no other. Text: ST I q.2 a.3 co. Our verdict, new formal work (no
    published machine-checked version found). Proof: among the things that move something,
    take a minimal one for "moves"; whatever moved it would itself be a mover, hence it has
    no mover. The premise "moved by another" is NOT needed once the regress premise is
    well-foundedness: it follows from it (`prima_via_by_another_follows`). In Aquinas it is
    what generates the series; in this reading the regress premise carries the weight. -/
theorem prima_via_valid {T : Type} (moves : T -> T -> Prop)
    (no_regress : WellFounded moves) (something_moved : exists x, Moved moves x) :
    exists m, FirstMover moves m := by
  cases something_moved with
  | intro a ha =>
    cases ha with
    | intro b hb =>
      cases wf_min no_regress (fun y => exists x, moves y x) (Exists.intro b (Exists.intro a hb)) with
      | intro m hm =>
        refine Exists.intro m (And.intro hm.1 ?_)
        intro hmoved
        cases hmoved with
        | intro y hy => exact hm.2 y hy (Exists.intro m hy)

/-- Well-foundedness already gives "whatever is moved is moved by another". -/
theorem prima_via_by_another_follows {T : Type} (moves : T -> T -> Prop)
    (no_regress : WellFounded moves) : ByAnother moves :=
  fun x y h e => wf_irrefl no_regress x (by rw [e] at h; exact h)

/-- The regress premise is decisive. Countermodel: the natural numbers, n + 1 moves n (an
    infinite chain). Every moved thing is moved by another, something is moved, and nothing
    is a first mover; so "moves" is not well-founded here. -/
theorem prima_via_needs_no_regress :
    ByAnother (fun (y x : Nat) => y = x + 1) /\ (exists x, Moved (fun (y x : Nat) => y = x + 1) x) /\
    Not (exists m, FirstMover (fun (y x : Nat) => y = x + 1) m) := by
  refine And.intro ?ba (And.intro ?sm ?nf)
  case ba => intro x y h e; omega
  case sm => exact Exists.intro 0 (Exists.intro 1 rfl)
  case nf =>
    intro h
    cases h with
    | intro m hm => exact hm.2 (Exists.intro (m + 1) rfl)

/-- What the Prima via does NOT give: uniqueness. In this model 0 moves 2 and 1 moves 3;
    every premise holds and there are two distinct first movers. "This everyone understands
    to be God" needs a further premise. -/
theorem prima_via_not_unique :
    WellFounded (fun (y x : Nat) => (y = 0 /\ x = 2) \/ (y = 1 /\ x = 3)) /\
    FirstMover (fun (y x : Nat) => (y = 0 /\ x = 2) \/ (y = 1 /\ x = 3)) 0 /\
    FirstMover (fun (y x : Nat) => (y = 0 /\ x = 2) \/ (y = 1 /\ x = 3)) 1 := by
  refine And.intro ?wf (And.intro ?f0 ?f1)
  case wf =>
    exact WellFounded.intro (fun x => Acc.intro x (fun y hy => Acc.intro y (fun z hz =>
      False.elim (by omega))))
  case f0 =>
    refine And.intro (Exists.intro 2 (Or.inl (And.intro rfl rfl))) ?_
    intro h
    cases h with
    | intro y hy => omega
  case f1 =>
    refine And.intro (Exists.intro 3 (Or.inr (And.intro rfl rfl))) ?_
    intro h
    cases h with
    | intro y hy => omega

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

/-! ### A0035 - Hume, Dialogues concerning Natural Religion, Part IX

  Cleanthes answers Demea's "a priori" argument (a Clarke-style argument, not Aquinas by
  name; the mapping to A0033 and A0034 below is ours). Each item is a model or a countermodel. -/

/-- A0035 (a) (CONSISTENT) "In tracing an eternal succession of objects, it seems absurd to
    inquire for a general cause": an infinite chain in which every member has a cause other
    than itself is consistent. Model: the natural numbers, the cause of n is n + 1; every
    member is caused, by another, and no member is uncaused. Targets the regress premise:
    `no_regress` of A0033 (`prima_via_valid`) and of the second half of A0034 (`tertia_via_valid`);
    the model violates it, and with it the argument has no first member
    (`prima_via_needs_no_regress`). Logic does not decide between the regress premise and
    this model: rejecting the model is a premise, not a theorem. -/
theorem hume_infinite_chain_consistent :
    (forall x : Nat, exists y, y = x + 1 /\ Not (y = x)) /\
    Not (exists m : Nat, Not (exists y, y = m + 1)) /\
    Not (WellFounded (fun (y x : Nat) => y = x + 1)) := by
  refine And.intro ?ev (And.intro ?nf ?nw)
  case ev => intro x; exact Exists.intro (x + 1) (And.intro rfl (by omega))
  case nf =>
    intro h
    cases h with
    | intro m hm => exact hm (Exists.intro (m + 1) rfl)
  case nw =>
    intro wf
    cases prima_via_valid (fun (y x : Nat) => y = x + 1) wf (Exists.intro 0 (Exists.intro 1 rfl)) with
    | intro m hm => exact hm.2 (Exists.intro (m + 1) rfl)

/-- A0035 (b) (INVALID) "Did I show you the particular causes of each individual in a
    collection of twenty particles of matter, I should think it very unreasonable, should you
    afterwards ask me, what was the cause of the whole twenty": from "every part has a cause"
    it does not follow that "the whole has a cause" (fallacy of composition). Countermodel:
    individuals `some n` (the parts, an infinite chain, the cause of part n is part n + 1)
    and `none` (the whole); every part has a cause, the whole has none. Targets the support
    Demea gives for the regress premise ("the whole eternal chain ... requires a cause"); it
    does not touch the VALIDITY of A0033 or A0034, which take the regress premise as given. The
    reply of Rowe 1975 (SEP Sec. 5.3: the Hume-Edwards principle) disputes that explaining
    the parts explains the whole: a dispute about a premise, not about this inference. -/
theorem hume_composition_invalid :
    (forall n : Nat, exists y, (fun (y x : Option Nat) => exists k, x = some k /\ y = some (k + 1)) y (some n)) /\
    Not (exists y, (fun (y x : Option Nat) => exists k, x = some k /\ y = some (k + 1)) y none) := by
  refine And.intro ?parts ?whole
  case parts => intro n; exact Exists.intro (some (n + 1)) (Exists.intro n (And.intro rfl rfl))
  case whole =>
    intro h
    cases h with
    | intro y hy =>
      cases hy with
      | intro k hk => exact Option.some_ne_none k hk.1.symm

/-- A0035 (c) (CONSISTENT) "Why may not the material universe be the necessarily existent
    Being?" A model of EVERY premise of `tertia_via_valid` in which the only necessary thing
    (hence the only one necessary of itself) is `true`, read as the material world (the other thing, `false`,
    a part of it that begins at time 0). The premises do not decide whether that being is
    material: with `Material` true of it, or false of it, both readings satisfy them (the
    premises do not mention `Material`). Targets the last step of A0033 and A0034, "and this
    everyone understands to be God": identifying the conclusion's being with God needs a
    further premise (for instance "a necessary being is not material"), which this model
    violates if `Material` is true of the world. -/
theorem hume_material_world_consistent :
    (forall a b c : Int, a < b -> b < c -> a < c) /\
    (forall a b : Int, exists c, c < a /\ c < b) /\
    (exists l : List Bool, forall x, List.Mem x l) /\
    (forall x : Bool, Contingent (fun (x : Bool) (t : Int) => x = true \/ 0 <= t) x ->
      exists b : Int, forall t, t < b -> Not (x = true \/ 0 <= t)) /\
    (forall t s : Int, t < s -> (forall x : Bool, Not (x = true \/ 0 <= t)) ->
      forall x : Bool, Not (x = true \/ 0 <= s)) /\
    (exists x : Bool, x = true \/ (0 : Int) <= 0) /\
    (forall y x : Bool, (fun (_ _ : Bool) => False) y x -> Necessary (fun (x : Bool) (t : Int) => x = true \/ 0 <= t) y) /\
    WellFounded (fun (_ _ : Bool) => False) /\
    (forall g : Bool, Necessary (fun (x : Bool) (t : Int) => x = true \/ 0 <= t) g -> g = true) /\
    (fun (_ : Bool) => True) true := by
  refine And.intro ?tr (And.intro ?cp (And.intro ?fm (And.intro ?bg (And.intro ?nn
    (And.intro ?sn (And.intro ?cn (And.intro ?wf (And.intro ?un trivial))))))))
  case tr => intro a b c h1 h2; omega
  case cp => intro a b; exact Exists.intro (min a b - 1) (by omega)
  case fm =>
    refine Exists.intro [true, false] (fun x => ?_)
    cases x
    case true => exact List.Mem.head _
    case false => exact List.Mem.tail _ (List.Mem.head _)
  case bg =>
    intro x hx
    cases x
    case true =>
      cases hx with
      | intro t ht => exact False.elim (ht (Or.inl rfl))
    case false =>
      refine Exists.intro 0 (fun t ht h => ?_)
      cases h with
      | inl e => exact Bool.noConfusion e
      | inr h => omega
  case nn => intro t _ _ h x _; exact h true (Or.inl rfl)
  case sn => exact Exists.intro true (Or.inl rfl)
  case cn => intro _ _ h; exact False.elim h
  case wf => exact WellFounded.intro (fun a => Acc.intro a (fun _ h => False.elim h))
  case un =>
    intro g hg
    cases g
    case true => rfl
    case false =>
      cases hg (-1) with
      | inl e => exact Bool.noConfusion e
      | inr h => exact absurd h (by decide)

end Classics.Aquinas
