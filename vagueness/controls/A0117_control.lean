/-
  NEGATIVE CONTROL for A0117 (was V8) - calibration: supervenience, tolerance and connectedness (Dzhafarov)

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the positive form of a countermodel. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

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

theorem V8_connectedness_vs_tolerance_twin {X Y : Type} (Vic : X -> (X -> Prop) -> Prop)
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

theorem V8_induced_space_not_connected_twin {X Y : Type} (pi : X -> Y) (a b : X)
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

theorem V8_heap_instance_twin (heap : Nat -> Bool)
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

-- CONTROL A0117.1 V8_connectedness_vs_tolerance: connectedness of a with itself only
theorem V8_connectedness_control {X Y : Type} (Vic : X -> (X -> Prop) -> Prop)
    (pi : X -> Y) (a b : X)
    (tolerance : forall x, Exists fun V => Vic x V /\ forall y, V y -> pi y = pi x)
    (connected : Connected Vic a a)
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

-- CONTROL A0117.2 V8_induced_space_not_connected: connectedness of a with itself only
theorem V8_induced_control {X Y : Type} (pi : X -> Y) (a b : X)
    (connected : Connected (fun x V => V = fun y => pi y = pi x) a a)
    (differ : Not (pi a = pi b)) :
    False := by
  match connected (fun x y => pi y = pi x) (fun _ => rfl) with
  | Exists.intro k (Exists.intro s hs) =>
    have h := chain_constant pi (fun x y => pi y = pi x) (fun _ _ h => h) s k hs.2.2 k
      (Nat.le_refl k)
    rw [hs.2.1, hs.1] at h
    exact differ h.symm

-- CONTROL A0117.3 V8_heap_instance: tolerance only below 5000 grains
theorem V8_heap_instance_control (heap : Nat -> Bool)
    (tolerance : forall n, n < 5000 -> heap (n + 1) = heap n) :
    heap 1 = heap 10000 := by
  have h := chain_constant heap (fun x y => y = x \/ y = x + 1)
    (fun x y hy => by cases hy with
      | inl e => rw [e]
      | inr e => rw [e, tolerance x])
    (fun j => j + 1) 9999
    (fun j _ => Exists.intro (j + 1 + 1) (And.intro (Or.inr rfl) (Or.inl rfl))) 9999 (by omega)
  exact h.symm

end Vagueness.VSpace
