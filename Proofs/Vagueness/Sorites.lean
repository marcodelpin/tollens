/-
  Vagueness - the sorites paradox (the heap).

  The classical premise set (a big number of grains is a heap; removing one grain never turns
  a heap into a non-heap; a single grain is not a heap) and the main responses to it, each
  formalized as an ALTERNATIVE PREMISE SET with its own verdict. The map of responses follows
  the Stanford Encyclopedia of Philosophy entry "Sorites Paradox" (Hyde and Raffman, revision of
  26 August 2025). As everywhere in this repository, a verdict says what FOLLOWS from which
  premises, never which response is right.

  Numbers. `n` counts grains (Nat). Degrees of truth (A0114) are whole numbers on a scale 0..D,
  D standing for "wholly true": Lean 4 core has no real numbers, so the continuum-valued logics
  of the literature are represented by their finite sub-scales (see the README of the topic for
  what this does and does not capture).

  Each block below (one per id) is self-contained: the snippet `vagueness/snippets/<id>.lean` is
  the block copied unchanged.
-/

/-! ## A0110 - the classical sorites: an inconsistent premise set -/

namespace Vagueness.Classical

/-- The tolerance principle applied k times (finite chain, one premise per step below `top`):
    if every step below `top` passes "heap" down, a heap at n + k <= top gives a heap at n. -/
theorem chain_down (Heap : Nat -> Prop) (top : Nat)
    (tolerance : forall n, n < top -> Heap (n + 1) -> Heap n) :
    forall k n, n + k <= top -> Heap (n + k) -> Heap n := by
  intro k
  induction k with
  | zero => intro n _ h; exact h
  | succ k ih =>
    intro n hle h
    have h1 : Heap (n + k + 1) := by rw [Nat.add_assoc]; exact h
    exact ih n (by omega) (tolerance (n + k) (by omega) h1)

/-- A0110 (INCONSISTENT) The conditional form: 9999 premises "if n + 1 grains make a heap, so do n
    grains" (n < 10000), with 10000 grains a heap, contradict "a single grain is not a heap". -/
theorem V1_conditional_sorites (Heap : Nat -> Prop)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [tolerance] one grain less never turns a heap into a non-heap (one premise per n < 10000)
    (tolerance : forall n, n < 10000 -> Heap (n + 1) -> Heap n)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    False :=
  oneGrain (chain_down Heap 10000 tolerance 9999 1 (by omega) base)

/-- A0110 (INCONSISTENT) The inductive form: the same with the tolerance principle universally
    quantified. It is weaker to state and as fatal: only its instances below 10000 are used. -/
theorem V1_inductive_sorites (Heap : Nat -> Prop)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [tolerance] for every n: if n + 1 grains make a heap, so do n grains
    (tolerance : forall n, Heap (n + 1) -> Heap n)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    False :=
  V1_conditional_sorites Heap base (fun n _ h => tolerance n h) oneGrain

/-- A0110 (INCONSISTENT) The negative form, read upward: "if n grains are not a heap, neither are
    n + 1" (the shape in which the paradox is usually told). Same three claims. Turning the
    upward form into the downward one uses excluded middle (`Classical.byContradiction`). -/
theorem V1_negative_sorites (Heap : Nat -> Prop)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [tolerance] for every n: if n grains are not a heap, n + 1 grains are not one either
    (toleranceUp : forall n, Not (Heap n) -> Not (Heap (n + 1)))
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    False :=
  V1_inductive_sorites Heap base
    (fun n h => Classical.byContradiction fun hn => toleranceUp n hn h) oneGrain

/-- A0110 (CONSISTENT, three times) Every TWO of the three claims hold together: the set is
    minimally inconsistent, so logic says that one must go, not which. Each response below
    keeps two and drops (or reinterprets) the third.
    (a) without the base: nothing is a heap (A0116, nihilism);
    (b) without "a single grain is not a heap": everything is a heap;
    (c) without tolerance: a sharp cutoff, here at 5000 grains (A0112, epistemicism). -/
theorem V1_every_pair_consistent :
    ((forall n : Nat, (fun _ => False) (n + 1) -> (fun _ => False) n) /\
      Not ((fun (_ : Nat) => False) 1)) /\
    ((fun (_ : Nat) => True) 10000 /\
      (forall n : Nat, (fun _ => True) (n + 1) -> (fun _ => True) n)) /\
    ((fun (n : Nat) => 5000 <= n) 10000 /\ Not ((fun (n : Nat) => 5000 <= n) 1)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . exact And.intro (fun _ h => h) (fun h => h)
  . exact And.intro trivial (fun _ _ => trivial)
  . exact And.intro (by decide) (by decide)

end Vagueness.Classical

/-! ## A0111 - the line-drawing form: bivalence alone yields a sharp line -/

namespace Vagueness.LineDrawing

/-- A0111 (VALID) With bivalence decided case by case (a decision procedure for "heap", which
    no one need know), a heap at `low + k` and a non-heap at `low` give a LAST non-heap n
    followed by a heap: n < low + k, not Heap n, Heap (n + 1). The proof is a search: no
    `Classical.choice` in its axiom report. -/
theorem line_of_decidable (Heap : Nat -> Prop) [DecidablePred Heap] (low : Nat) :
    forall k, Heap (low + k) -> Not (Heap low) ->
      Exists fun n => low <= n /\ n < low + k /\ Not (Heap n) /\ Heap (n + 1) := by
  intro k
  induction k with
  | zero => intro h hn; exact absurd h hn
  | succ k ih =>
    intro h hlow
    by_cases hk : Heap (low + k)
    . match ih hk hlow with
      | Exists.intro n hn =>
        exact Exists.intro n (And.intro hn.1 (And.intro (by have := hn.2.1; omega) hn.2.2))
    . exact Exists.intro (low + k) (And.intro (by omega) (And.intro (by omega)
        (And.intro hk (by rw [Nat.add_assoc]; exact h))))

/-- A0111 (VALID) The line-drawing sorites (SEP, section 2): from "10000 grains are a heap" and
    "a single grain is not a heap" ALONE there is an n between 1 and 10000 such that n grains
    are not a heap and n + 1 grains are. For an arbitrary proposition this uses excluded
    middle (the axiom report shows `Classical.choice`): it is exactly where bivalence enters. -/
theorem V2_line_drawing (Heap : Nat -> Prop)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    Exists fun n => 1 <= n /\ n < 10000 /\ Not (Heap n) /\ Heap (n + 1) := by
  have : DecidablePred Heap := fun n => Classical.propDecidable (Heap n)
  match line_of_decidable Heap 1 9999 base oneGrain with
  | Exists.intro n hn => exact Exists.intro n hn

/-- A0111 (VALID) The same conclusion as the negation of the tolerance principle: the classical
    reasoner who keeps the base and the single grain must reject tolerance (one instance at
    least is false). This direction needs no excluded middle. -/
theorem V2_not_tolerance (Heap : Nat -> Prop)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    Not (forall n, Heap (n + 1) -> Heap n) := by
  intro tolerance
  have chain : forall k, Heap (1 + k) -> Heap 1 := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih => intro h; exact ih (tolerance (1 + k) (by rw [Nat.add_assoc]; exact h))
  exact oneGrain (chain 9999 base)

/-- A0111 (countermodel) What `oneGrain` does for `V2_line_drawing`: when every number of grains
    is a heap, the base "10000 grains make a heap" holds and there is no n with n grains not a
    heap and n + 1 grains a heap. Without "a single grain is not a heap" the line does not
    follow. -/
theorem V2_line_drawing_all_heaps_countermodel :
    (fun (_ : Nat) => True) 10000 /\
      Not (Exists fun n => 1 <= n /\ n < 10000 /\ Not ((fun (_ : Nat) => True) n) /\
        (fun (_ : Nat) => True) (n + 1)) :=
  And.intro trivial (fun h => match h with | Exists.intro _ hn => hn.2.2.1 trivial)

end Vagueness.LineDrawing

/-! ## A0112 - epistemicism: a sharp cutoff, unknown -/

namespace Vagueness.Epistemic

/-- The epistemicist model: "heap" has a sharp cutoff c (c grains or more), whose location
    we do not know. -/
def HeapAt (c n : Nat) : Prop := c <= n

/-- A0112 (CONSISTENT) With a cutoff c between 2 and 10000 (any such c; which one is unknown),
    the base and "a single grain is not a heap" hold, and the tolerance conditional holds at
    every n EXCEPT n = c - 1, where it is false. The premise rejected is tolerance, by exactly
    one instance. -/
theorem V3_sharp_cutoff_model (c : Nat)
    -- [epistemicist premise] the cutoff lies somewhere between 2 and 10000 grains
    (low : 2 <= c) (high : c <= 10000) :
    HeapAt c 10000 /\ Not (HeapAt c 1) /\
      (forall n, Not (n + 1 = c) -> HeapAt c (n + 1) -> HeapAt c n) /\
      Not (HeapAt c c -> HeapAt c (c - 1)) := by
  unfold HeapAt
  refine And.intro (by omega) (And.intro (by omega) (And.intro ?_ ?_))
  . intro n hn h; omega
  . intro h; have := h (Nat.le_refl c); omega

/-- Knowledge with a margin for error e (Williamson): P is KNOWN at n only if P holds at every
    m within e of n. -/
def Known (P : Nat -> Prop) (e n : Nat) : Prop := forall m, n <= m + e -> m <= n + e -> P m

/-- A0112 (VALID) Margin for error gives a TRUE tolerance principle about knowledge: if n + 1
    grains are known to be a heap (margin e >= 1), then n grains are a heap. The epistemicist
    explanation of why tolerance seems true: its knowledge version is true. -/
theorem V3_margin_tolerance (P : Nat -> Prop) (e n : Nat)
    -- [epistemic premise] knowledge is inexact: a margin of at least one grain
    (margin : 1 <= e)
    (known : Known P e (n + 1)) :
    P n :=
  known n (by omega) (by omega)

/-- A0112 (VALID) Hence the cutoff is never KNOWN: no n is known to be a non-heap while n + 1 is
    known to be a heap. Any predicate, any cutoff, any margin of at least one grain. -/
theorem V3_cutoff_unknowable (P : Nat -> Prop) (e n : Nat)
    -- [epistemic premise] knowledge is inexact: a margin of at least one grain
    (margin : 1 <= e)
    (knownHeap : Known P e (n + 1))
    (knownNotHeap : Known (fun m => Not (P m)) e n) :
    False :=
  knownNotHeap n (by omega) (by omega) (knownHeap n (by omega) (by omega))

/-- A0112 (INCONSISTENT) The objection "what could fix the cutoff?" (SEP 3.2): if the meaning of
    "heap" supervenes on use (same use, same application) and use does not distinguish n from
    n + 1 grains at any n, tolerance follows, and the classical set is inconsistent again. The
    epistemicist (Williamson) answers by denying `useTolerant`: the dispositions of all
    speakers, taken together, do differ somewhere. -/
theorem V3_supervenience_on_tolerant_use (Heap : Nat -> Prop) (use : Nat -> Nat)
    -- [semantic premise] meaning supervenes on use: same use, same application of "heap"
    (supervenience : forall n m, use n = use m -> (Heap n <-> Heap m))
    -- [premise about use] use never distinguishes n grains from n + 1
    (useTolerant : forall n, use (n + 1) = use n)
    -- [fact, stipulated] 10000 grains make a heap
    (base : Heap 10000)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    False := by
  have tolerance : forall n, Heap (n + 1) -> Heap n :=
    fun n h => (supervenience (n + 1) n (useTolerant n)).mp h
  have chain : forall k, Heap (1 + k) -> Heap 1 := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih => intro h; exact ih (tolerance (1 + k) (by rw [Nat.add_assoc]; exact h))
  exact oneGrain (chain 9999 base)

end Vagueness.Epistemic

/-! ## A0113 - supervaluationism: truth on every admissible sharpening -/

namespace Vagueness.Supervaluation

/-- A precisification sharpens "heap" to a cutoff c; it is admissible when lo <= c <= hi
    (lo and hi bound the borderline region). -/
def HeapAt (c n : Nat) : Prop := c <= n

/-- A claim about precisifications is SUPER-TRUE when it holds on every admissible one. -/
def SuperTrue (lo hi : Nat) (phi : Nat -> Prop) : Prop := forall c, lo <= c -> c <= hi -> phi c

/-- A0113 (VALID) Validity stays classical: modus ponens preserves super-truth. -/
theorem V4_mp_preserves (lo hi : Nat) (A B : Nat -> Prop)
    (hA : SuperTrue lo hi A) (hAB : SuperTrue lo hi (fun c => A c -> B c)) :
    SuperTrue lo hi B :=
  fun c h1 h2 => hAB c h1 h2 (hA c h1 h2)

/-- A0113 (CONSISTENT, computed generically) The supervaluationist verdict (SEP 3.3.1), for any
    borderline region 2 <= lo < hi <= 10000:
    (a) the base and "a single grain is not a heap" are super-true;
    (b) the universal tolerance principle is super-FALSE (false on every precisification);
    (c) "there is a last non-heap" is super-true;
    (d) yet no instance of it is super-true (no particular n is the line);
    (e) no single tolerance conditional is super-false ("though, admittedly, none is false");
    (f) a borderline n (lo <= n < hi) is neither super-true a heap nor super-true a non-heap. -/
theorem V4_supervaluation_verdicts (lo hi : Nat)
    -- [supervaluationist premise] the admissible cutoffs fill a region of more than one point
    (low : 2 <= lo) (wide : lo < hi) (high : hi <= 10000) :
    (SuperTrue lo hi (fun c => HeapAt c 10000) /\ SuperTrue lo hi (fun c => Not (HeapAt c 1))) /\
    SuperTrue lo hi (fun c => Not (forall n, HeapAt c (n + 1) -> HeapAt c n)) /\
    SuperTrue lo hi (fun c => Exists fun n => Not (HeapAt c n) /\ HeapAt c (n + 1)) /\
    (forall n, Not (SuperTrue lo hi (fun c => Not (HeapAt c n) /\ HeapAt c (n + 1)))) /\
    (forall n, Not (SuperTrue lo hi (fun c => Not (HeapAt c (n + 1) -> HeapAt c n)))) /\
    (forall n, lo <= n -> n < hi ->
      Not (SuperTrue lo hi (fun c => HeapAt c n)) /\
      Not (SuperTrue lo hi (fun c => Not (HeapAt c n)))) := by
  unfold SuperTrue HeapAt
  refine And.intro (And.intro ?_ ?_) (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  . intro c _ h2; omega
  . intro c h1 _ h; omega
  . intro c h1 _ tol
    have h := tol (c - 1)
    have e : c - 1 + 1 = c := by omega
    rw [e] at h
    have := h (Nat.le_refl c)
    omega
  . intro c h1 _
    exact Exists.intro (c - 1) (And.intro (by omega) (by omega))
  . intro n h
    have a := h lo (Nat.le_refl lo) (by omega)
    have b := h hi (by omega) (Nat.le_refl hi)
    omega
  . intro n h
    by_cases hn : n + 1 = lo
    . exact h hi (by omega) (Nat.le_refl hi) (fun h' => by omega)
    . exact h lo (Nat.le_refl lo) (by omega) (fun h' => by omega)
  . intro n h1 h2
    exact And.intro (fun h => by have := h hi (by omega) (Nat.le_refl hi); omega)
      (fun h => h lo (Nat.le_refl lo) (by omega) (by omega))

/-- A0113 (INCONSISTENT) The objection: a true existential should have a true instance (the
    "witness property"). Added to the supervaluationist model, with any borderline region of
    more than one point, it gives False. The supervaluationist rejects the witness property
    for super-truth; the critic keeps it and rejects super-truth as truth. -/
theorem V4_witness_property_fails (lo hi : Nat)
    -- [supervaluationist premise] the admissible cutoffs fill a region of more than one point
    (low : 2 <= lo) (wide : lo < hi) (high : hi <= 10000)
    -- [critic's premise] a super-true existential has a super-true instance
    (witness : forall P : Nat -> Nat -> Prop,
      SuperTrue lo hi (fun c => Exists fun n => P c n) ->
        Exists fun n => SuperTrue lo hi (fun c => P c n)) :
    False := by
  have hex := (V4_supervaluation_verdicts lo hi low wide high).2.2.1
  have hno := (V4_supervaluation_verdicts lo hi low wide high).2.2.2.1
  match witness (fun c n => Not (HeapAt c n) /\ HeapAt c (n + 1)) hex with
  | Exists.intro n hn => exact hno n hn

/-- A0113 (VALID) Higher-order vagueness: "definitely a heap" (super-true) has a sharp boundary of
    its own. In this model the last grain count that is not definitely a heap is hi - 1. Any
    model with a sharp admissible region has the same shape one level up; the answer "the
    metalanguage is vague too" (Tye) cannot be stated in Lean, whose own semantics is sharp. -/
theorem V4_definitely_has_sharp_line (lo hi : Nat) (wide : lo < hi) :
    Not (SuperTrue lo hi (fun c => HeapAt c (hi - 1))) /\
      SuperTrue lo hi (fun c => HeapAt c hi) := by
  unfold SuperTrue HeapAt
  exact And.intro (fun h => by have := h hi (by omega) (Nat.le_refl hi); omega)
    (fun _ _ h2 => h2)

end Vagueness.Supervaluation

/-! ## A0114 - degrees of truth: Lukasiewicz on a finite scale -/

namespace Vagueness.Degrees

/-- Degrees of truth 0..D (D = wholly true). Degree to which n grains make a heap: one step
    per grain from 1 grain (degree 0) to D + 1 grains (degree D). -/
def deg (D n : Nat) : Nat := min (n - 1) D

/-- Lukasiewicz negation and implication on the scale 0..D. -/
def neg (D a : Nat) : Nat := D - a
def imp (D a b : Nat) : Nat := min D (D - a + b)

/-- A0114 (computed generically) The degree model (Goguen 1969, Machina 1976, SEP 3.3.3), for any
    scale D >= 2: (a) "D + 1 grains are a heap" and "a single grain is not a heap" are wholly
    true (degree D); (b) every tolerance conditional "if n + 1 grains are a heap, so are n" has
    degree at least D - 1 (nearly true), and degree exactly D - 1 at n = 1. -/
theorem V5_degree_model (D : Nat)
    -- [degree premise] the scale has at least three values
    (scale : 2 <= D) :
    (deg D (D + 1) = D /\ neg D (deg D 1) = D) /\
    (forall n, D - 1 <= imp D (deg D (n + 1)) (deg D n)) /\
    imp D (deg D 2) (deg D 1) = D - 1 := by
  unfold deg neg imp
  refine And.intro (And.intro ?_ ?_) (And.intro ?_ ?_)
  . simp only [Nat.add_sub_cancel, Nat.min_self]
  . simp
  . intro n
    simp only [Nat.min_def]
    split <;> split <;> split <;> omega
  . simp only [Nat.min_def]
    split <;> split <;> split <;> omega

/-- A0114 (VALID) Validity as preservation of the value D (Hyde 2008, "type 2" in SEP): modus
    ponens preserves degree D, so the conditional sorites is VALID; it is UNSOUND because a
    premise (a tolerance conditional, degree D - 1) is not wholly true. -/
theorem V5_mp_preserves_full (D a b : Nat) (hb : b <= D)
    (ha : a = D) (hab : imp D a b = D) : b = D := by
  unfold imp at hab
  simp only [Nat.min_def] at hab
  split at hab <;> omega

/-- A0114 (VALID) Lukasiewicz modus ponens loses at most what the conditional lacks: the degree
    of the conclusion is at least deg(A) + deg(A -> B) - D. Over k steps the loss adds up,
    which is how D - 1 at every step reaches 0 after D steps (a property of the Lukasiewicz
    connectives, proved here on the scale 0..D). -/
theorem V5_mp_loss_bound (D a b : Nat) (ha : a <= D) :
    a + imp D a b <= b + D := by
  unfold imp
  simp only [Nat.min_def]
  split <;> omega

/-- A0114 (INVALID, countermodel) Validity as preservation of the LOWEST premise degree (Machina
    1976): every premise of the conditional sorites has degree at least D - 1 >= 1, the
    conclusion "a single grain is a heap" has degree 0. Shown for D = 100 and 101 grains. -/
theorem V5_machina_countermodel :
    deg 100 101 = 100 /\
      (forall n, n < 101 -> 99 <= imp 100 (deg 100 (n + 1)) (deg 100 n)) /\
      deg 100 1 = 0 := by
  refine And.intro (by decide) (And.intro ?_ (by decide))
  intro n _
  unfold imp deg
  simp only [Nat.min_def]
  split <;> split <;> split <;> omega

/-- A0114 (VALID, computed) The objection (SEP 3.3.3; Keefe 2000): excluded middle "n grains are a
    heap or not" is not wholly true at a borderline n (degree of a disjunction = the max). Here
    at 51 grains on the scale 100 it has degree 50. The supervaluationist keeps it super-true. -/
theorem V5_excluded_middle_not_full :
    max (deg 100 51) (neg 100 (deg 100 51)) = 50 := by decide

/-- A0114 (computed) The degree model fixes the base at D + 1 grains, not at a fixed count: with
    the base of 10000 grains used for the classical sorites, the scale D = 10000 gives that base
    degree 9999, one below wholly true; 10001 grains reach degree 10000. -/
theorem V5_fixed_base_counterexample :
    deg 10000 10000 = 9999 /\ deg 10000 10001 = 10000 := by decide

end Vagueness.Degrees

/-! ## A0115 - contextualism: each step true in its own context -/

namespace Vagueness.Context

/-- A context fixes a cutoff c for "heap"; the admissible contexts are lo <= c <= hi. -/
def HeapAt (c n : Nat) : Prop := c <= n

/-- A0115 (VALID) Every instance of tolerance, the pair n, n + 1 considered together (Raffman), is
    true in SOME admissible context, and in fact both members get the same verdict there. -/
theorem V6_each_step_true_somewhere (lo hi : Nat)
    -- [contextualist premise] at least two admissible contexts
    (wide : lo < hi) :
    forall n, Exists fun c => lo <= c /\ c <= hi /\ (HeapAt c (n + 1) <-> HeapAt c n) := by
  intro n
  unfold HeapAt
  by_cases hn : n + 1 = lo
  . exact Exists.intro hi (And.intro (by omega) (And.intro (Nat.le_refl hi)
      (Iff.intro (fun _ => by omega) (fun h => by omega))))
  . exact Exists.intro lo (And.intro (Nat.le_refl lo) (And.intro (by omega)
      (Iff.intro (fun h => by omega) (fun h => by omega))))

/-- The context assignment of the countermodel below: the premise about n grains is read with
    cutoff 5000, except the premise about 4999 grains, read with cutoff 6000. -/
def shiftCtx (n : Nat) : Nat := if n = 4999 then 6000 else 5000

/-- A0115 (INVALID, countermodel) With each tolerance premise read in its own context (ctx n), the
    base and every premise hold while the conclusion "a single grain is a heap" fails: the
    argument EQUIVOCATES on context. Contexts: cutoff 5000 everywhere except at n = 4999,
    whose premise is read with cutoff 6000. -/
theorem V6_shifting_context_countermodel :
    HeapAt 5000 10000 /\
      (forall n, HeapAt (shiftCtx n) (n + 1) -> HeapAt (shiftCtx n) n) /\
      Not (HeapAt 5000 1) := by
  unfold HeapAt
  refine And.intro (by decide) (And.intro ?_ (by decide))
  intro n h
  unfold shiftCtx at *
  split at h <;> split <;> omega

/-- A0115 (INCONSISTENT) Stanley's objection (2003): read with ellipsis, the chain of conditionals
    keeps ONE context throughout; then every premise is evaluated with the same cutoff and the
    classical sorites returns. Raffman (2005) rejects `oneContext` (vague words are not
    indexicals: "that elephant is big, and so is that flea"). -/
theorem V6_one_context_restores_paradox (ctx : Nat -> Nat) (c0 : Nat)
    -- [Stanley's premise] one context for the whole chain, the one of the base and of 1 grain
    (oneContext : forall n, ctx n = c0)
    -- [fact, stipulated] 10000 grains make a heap in the context of utterance
    (base : HeapAt c0 10000)
    -- [tolerance] each conditional true in its context
    (tolerance : forall n, HeapAt (ctx n) (n + 1) -> HeapAt (ctx n) n)
    -- [fact] a single grain is not a heap in the context of utterance
    (oneGrain : Not (HeapAt c0 1)) :
    False := by
  have t : forall n, HeapAt c0 (n + 1) -> HeapAt c0 n := by
    intro n h; have := tolerance n; rw [oneContext n] at this; exact this h
  have chain : forall k, HeapAt c0 (1 + k) -> HeapAt c0 1 := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih => intro h; exact ih (t (1 + k) (by rw [Nat.add_assoc]; exact h))
  exact oneGrain (chain 9999 base)

end Vagueness.Context

/-! ## A0116 - nihilism: "heap" applies to nothing -/

namespace Vagueness.Nihilism

/-- A0116 (VALID) Accepting the negative sorites as sound (Unger 1979, Wheeler 1979): from "a
    single grain is not a heap" and upward tolerance, no number of grains (from 1 on) is a
    heap. -/
theorem V7_no_heaps (Heap : Nat -> Prop)
    -- [fact] a single grain is not a heap
    (oneGrain : Not (Heap 1))
    -- [tolerance] if n grains are not a heap, neither are n + 1
    (toleranceUp : forall n, Not (Heap n) -> Not (Heap (n + 1))) :
    forall k, Not (Heap (1 + k)) := by
  intro k
  induction k with
  | zero => exact oneGrain
  | succ k ih => rw [<- Nat.add_assoc]; exact toleranceUp (1 + k) ih

/-- A0116 (CONSISTENT) The nihilist premise set: tolerance in both directions and "a single grain
    is not a heap" hold when "heap" is empty; the base (10000 grains are a heap) is false. -/
theorem V7_nihilist_model :
    let Heap := fun (_ : Nat) => False
    Not (Heap 1) /\ (forall n, Not (Heap n) -> Not (Heap (n + 1))) /\
      (forall n, Heap (n + 1) -> Heap n) /\ Not (Heap 10000) :=
  And.intro (fun h => h) (And.intro (fun _ _ h => h) (And.intro (fun _ h => h) (fun h => h)))

/-- A0116 (INCONSISTENT) Embracing EVERY sorites (SEP 3.4): the positive sorites ("a single grain
    is a heap; adding one keeps a heap") and the negative one cannot both be sound, since their
    unconditional premises contradict each other. -/
theorem V7_embrace_both (Heap : Nat -> Prop)
    -- [premise of the positive sorites] a single grain is a heap
    (oneGrainHeap : Heap 1)
    -- [premise of the negative sorites] a single grain is not a heap
    (oneGrain : Not (Heap 1)) :
    False :=
  oneGrain oneGrainHeap

end Vagueness.Nihilism

/-! ## A0117 - calibration: supervenience, tolerance and connectedness (Dzhafarov) -/

namespace Vagueness.VSpace

/-- A V-space (Frechet), in core Lean: `Vic x V` says that V (a predicate on X) is a vicinity
    of x. A cover picks one vicinity for each x. -/
def IsCover {X : Type} (Vic : X -> (X -> Prop) -> Prop) (cover : X -> X -> Prop) : Prop :=
  forall x, Vic x (cover x)

/-- a and b are connected: for every cover there is a finite chain a = s 0, ..., s k = b whose
    consecutive vicinities overlap (Dzhafarov 2019, Definition 1.2). -/
def Connected {X : Type} (Vic : X -> (X -> Prop) -> Prop) (a b : X) : Prop :=
  forall cover, IsCover Vic cover ->
    Exists fun k : Nat => Exists fun s : Nat -> X => s 0 = a /\ s k = b /\
      forall j, j < k -> Exists fun z => cover (s j) z /\ cover (s (j + 1)) z

/-- The core step: along a chain whose consecutive (chosen) vicinities overlap and on each of
    which the attribute pi is constant, pi does not change. -/
theorem chain_constant {X Y : Type} (pi : X -> Y) (cover : X -> X -> Prop)
    (constant : forall x y, cover x y -> pi y = pi x) (s : Nat -> X) (k : Nat)
    (links : forall j, j < k -> Exists fun z => cover (s j) z /\ cover (s (j + 1)) z) :
    forall j, j <= k -> pi (s j) = pi (s 0) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    match links j (by omega) with
    | Exists.intro z hz =>
      have e1 := constant (s j) z hz.1
      have e2 := constant (s (j + 1)) z hz.2
      rw [<- ih (by omega), <- e1, e2]

/-- A0117 (INCONSISTENT) Theorem 1.3 of Dzhafarov 2019 (from Dzhafarov and Dzhafarov 2010,
    Theorem 3.5), as a premise set: supervenience (an attribute pi), tolerance (every x has a
    vicinity on which pi is constant), connectedness of a and b, and pi a different from pi b cannot all
    hold. The proof CHOOSES a cover from tolerance (`Classical.choice` in the axiom report). -/
theorem V8_connectedness_vs_tolerance {X Y : Type} (Vic : X -> (X -> Prop) -> Prop)
    -- [supervenience] each element has an attribute
    (pi : X -> Y) (a b : X)
    -- [tolerance] every x has a vicinity on which the attribute is constant
    (tolerance : forall x, Exists fun V => Vic x V /\ forall y, V y -> pi y = pi x)
    -- [connectedness] a and b are connected
    (connected : Connected Vic a b)
    -- [the sorites ends] a and b differ in attribute
    (differ : Not (pi a = pi b)) :
    False := by
  let cover := fun x => Classical.choose (tolerance x)
  have isCover : IsCover Vic cover := fun x => (Classical.choose_spec (tolerance x)).1
  have constant : forall x y, cover x y -> pi y = pi x :=
    fun x y h => (Classical.choose_spec (tolerance x)).2 y h
  match connected cover isCover with
  | Exists.intro k (Exists.intro s hs) =>
    have h := chain_constant pi cover constant s k hs.2.2 k (Nat.le_refl k)
    rw [hs.2.1, hs.1] at h
    exact differ h.symm

/-- A0117 (INCONSISTENT) Theorem 1.5 of Dzhafarov 2019 (Dzhafarov and Dzhafarov 2010, Theorem
    3.10): in the V-space INDUCED by pi (the only vicinity of x is the set of elements with the
    attribute of x), two elements with different attributes are not connected. Here the cover is
    given, not chosen: the axiom report shows no `Classical.choice`. -/
theorem V8_induced_space_not_connected {X Y : Type} (pi : X -> Y) (a b : X)
    -- [connectedness] a and b are connected in the V-space induced by pi
    (connected : Connected (fun x V => V = fun y => pi y = pi x) a b)
    -- [the sorites ends] a and b differ in attribute
    (differ : Not (pi a = pi b)) :
    False := by
  match connected (fun x y => pi y = pi x) (fun _ => rfl) with
  | Exists.intro k (Exists.intro s hs) =>
    have h := chain_constant pi (fun x y => pi y = pi x) (fun _ _ h => h) s k hs.2.2 k
      (Nat.le_refl k)
    rw [hs.2.1, hs.1] at h
    exact differ h.symm

/-- A0117 (VALID) The heap as an instance: X = grain counts, pi = the verdict "heap" as a Bool,
    vicinity of n = {n, n + 1} (one grain more). Tolerance on every such vicinity makes the
    verdict at 1 grain equal to the verdict at 10000. -/
theorem V8_heap_instance (heap : Nat -> Bool)
    -- [tolerance] one grain more never changes the verdict
    (tolerance : forall n, heap (n + 1) = heap n) :
    heap 1 = heap 10000 := by
  have h := chain_constant heap (fun x y => y = x \/ y = x + 1)
    (fun x y hy => by cases hy with
      | inl e => rw [e]
      | inr e => rw [e, tolerance x])
    (fun j => j + 1) 9999
    (fun j _ => Exists.intro (j + 1 + 1) (And.intro (Or.inr rfl) (Or.inl rfl))) 9999 (by omega)
  exact h.symm

end Vagueness.VSpace

/-! ## A0118 - the same tolerance structure in the gradualism rows of the abortion domain -/

namespace Vagueness.Gradualism

/-- A0118 (INCONSISTENT) The continuum argument against a line in development, a sorites over
    days: the newborn (day 270) has the right to life; one day earlier never makes the
    difference; the embryo at day 1 has no right to life. Same form as A0110. A position that
    keeps the newborn and the embryo verdicts must reject the day-by-day tolerance: this is
    where abortion/POSITIONS.md of tollens-debates C5 (birth), C6 (viability) and M4 (a threshold fixes the
    boundary) place a line, the epistemicist or precisification move of A0112 and A0113. -/
theorem V9_continuum_sorites (RightToLife : Nat -> Prop)
    -- [moral premise] the newborn, at day 270 of development, has the right to life
    (newborn : RightToLife 270)
    -- [tolerance] one day of development less never removes the right
    (tolerance : forall d, RightToLife (d + 1) -> RightToLife d)
    -- [moral premise] the embryo at day 1 has no right to life
    (embryo : Not (RightToLife 1)) :
    False := by
  have chain : forall k, RightToLife (1 + k) -> RightToLife 1 := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih => intro h; exact ih (tolerance (1 + k) (by rw [Nat.add_assoc]; exact h))
  exact embryo (chain 269 newborn)

/-- Lukasiewicz implication on the scale 0..D (as in A0114). -/
def imp (D a b : Nat) : Nat := min D (D - a + b)

/-- A0118 (VALID, computed generically) The gradualist reading is the DEGREE response of A0114:
    with status min(d, N) (the model named in the price column of C7: growth that stops at
    day N, before birth), every day-by-day tolerance conditional "status at d + 1, so status
    at d" has degree at least N - 1 on the scale 0..N: nearly true, never wholly true before
    day N, wholly true from day N on. G1 and G2 (Debates/Abortion/Phase2Gradualism.lean of tollens-debates) are
    the costs of the two other places to stop the growth. -/
theorem V9_gradualism_as_degrees (N : Nat)
    -- [degree premise] the status scale has at least three values
    (scale : 2 <= N) :
    (forall d, N - 1 <= imp N (min (d + 1) N) (min d N)) /\
      (forall d, N <= d -> imp N (min (d + 1) N) (min d N) = N) /\
      imp N (min 1 N) (min 0 N) = N - 1 := by
  unfold imp
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro d
    simp only [Nat.min_def]
    split <;> split <;> split <;> omega
  . intro d hd
    simp only [Nat.min_def]
    split <;> split <;> split <;> omega
  . simp only [Nat.min_def]
    split <;> split <;> split <;> omega

end Vagueness.Gradualism
