/-
  NEGATIVE CONTROL for A0113 (was V4) - supervaluationism: truth on every admissible sharpening

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the positive form of a countermodel. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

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

theorem V4_witness_property_fails_twin (lo hi : Nat)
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

theorem V4_definitely_has_sharp_line_twin (lo hi : Nat) (wide : lo < hi) :
    Not (SuperTrue lo hi (fun c => HeapAt c (hi - 1))) /\
      SuperTrue lo hi (fun c => HeapAt c hi) := by
  unfold SuperTrue HeapAt
  exact And.intro (fun h => by have := h hi (by omega) (Nat.le_refl hi); omega)
    (fun _ _ h2 => h2)

-- CONTROL A0113.1 V4_supervaluation_verdicts (d): one admissible cutoff only (lo = hi): then the line IS super-true
theorem V4_no_supertrue_instance_control (lo : Nat) :
    forall n, Not (SuperTrue lo lo (fun c => Not (HeapAt c n) /\ HeapAt c (n + 1))) := by
  unfold SuperTrue HeapAt
  intro n h
  have a := h lo (Nat.le_refl lo) (Nat.le_refl lo)
  omega

-- CONTROL A0113.2 V4_witness_property_fails: borderline region of one point at most (lo <= hi)
theorem V4_witness_property_control (lo hi : Nat)
    (low : 2 <= lo) (notWide : lo <= hi) (high : hi <= 10000)
    (witness : forall P : Nat -> Nat -> Prop,
      SuperTrue lo hi (fun c => Exists fun n => P c n) ->
        Exists fun n => SuperTrue lo hi (fun c => P c n)) :
    False := by
  have hex := (V4_supervaluation_verdicts lo hi low (by omega) high).2.2.1
  have hno := (V4_supervaluation_verdicts lo hi low (by omega) high).2.2.2.1
  match witness (fun c n => Not (HeapAt c n) /\ HeapAt c (n + 1)) hex with
  | Exists.intro n hn => exact hno n hn

-- CONTROL A0113.3 V4_definitely_has_sharp_line: claim hi - 1 grains are definitely a heap
theorem V4_definitely_control (lo hi : Nat) (wide : lo < hi) :
    SuperTrue lo hi (fun c => HeapAt c (hi - 1)) := by
  unfold SuperTrue HeapAt
  intro c _ h2
  omega

end Vagueness.Supervaluation
