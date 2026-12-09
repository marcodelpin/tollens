/-
  NEGATIVE CONTROL for A0043 (was K16) - Leibniz, Theodicy and Monadology 53-55: the actual world is the best of all possible worlds

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): leibniz_actual_is_best without "best_exists", leibniz_no_best_inconsistent without "no_best"; each has a model in the file, same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Greater

/-- Classical form: x is maximal, nothing is greater than x. -/
def Maximal {U : Type} (G : U -> U -> Prop) (x : U) : Prop := forall y, Not (G y x)

/-- Classical form of no maximum: everything has something greater. -/
def Unbounded {U : Type} (G : U -> U -> Prop) : Prop := forall x, exists y, G y x

/-- With no maximum, nothing is maximal (classical form). -/
theorem not_maximal_of_unbounded {U : Type} (G : U -> U -> Prop) (unbounded : Unbounded G)
    (x : U) : Not (Maximal G x) := by
  cases unbounded x with
  | intro y hy => exact fun hx => hx y hy

end Core.Greater

namespace Classics.Evil

/-! ### Vocabulary shared by A0043-A0046

  `W`: possible worlds. A world is "the whole succession and the whole agglomeration of all
  existent things" (Theodicy 8), so one world is actual. `better v w`: v is better than w.
  `actual`: the actual world. `Creates w`: God creates (actualizes) w. `CanCreate w`: it is
  within God's power to create w. `Evil w`: w contains evil. The divine attributes are
  propositions (`Omnipotent`, `Omniscient`, `WhollyGood`) whose content is given only by the
  premises that mention them: nothing about power, knowledge or goodness is built in. -/

/-- A best world: no possible world is better ("the best (optimum) among all possible worlds",
    Theodicy 8). Several worlds may be best in this sense; uniqueness is a separate matter.
    A maximal element in the classical form of Proofs/Core/Greater.lean (`Maximal`). -/
def Best {W : Type} (better : W -> W -> Prop) (w : W) : Prop := Core.Greater.Maximal better w

/-- No maximum: every world has a better one ("an infinite series of ever better worlds",
    SEP, Leibniz on the Problem of Evil, Sec. 3.1, after Adams 1972). The same shape as the
    reply to Gaunilo's island (A0032): one more palm tree. The classical form of Proofs/Core/
    Greater.lean (`Unbounded`). -/
def NoBest {W : Type} (better : W -> W -> Prop) : Prop := Core.Greater.Unbounded better

/-! ### A0043 - Leibniz: the actual world is the best of all possible worlds -/

/-- A0043 (VALID) "This supreme wisdom, united to a goodness that is no less infinite, cannot but
    have chosen the best" (Theodicy 8); "the actual existence of the best that wisdom makes
    known to God is due to this, that His goodness makes Him choose it, and His power makes Him
    produce it" (Monadology 55). Premises: `god` (God is omnipotent, omniscient and wholly
    good); `creates_best` (such a being creates every best world: power to produce it, wisdom to
    know it, goodness to choose it); `one_actual` ("only one of them can be actual",
    Monadology 53: whatever God creates is the actual world); `best_exists` (there is a best
    possible world). Conclusion: the actual world is a best possible world. -/
theorem leibniz_actual_is_best {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual)
    (best_exists : exists b, Best better b) :
    Best better actual := by
  cases best_exists with
  | intro b hb =>
    have h : b = actual := one_actual b (creates_best god b hb)
    rw [h] at hb
    exact hb

/-- A0043, the evils (VALID) "If the smallest evil that comes to pass in the world were missing
    in it, it would no longer be this world; which, with nothing omitted and all allowance
    made, was found the best by the Creator who chose it" (Theodicy 9). Same premises as
    `leibniz_actual_is_best`, plus `evil_actual` (the actual world contains evil): a best world
    contains that evil. -/
theorem leibniz_evils_in_best {W : Type} (better : W -> W -> Prop) (Creates Evil : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual)
    (best_exists : exists b, Best better b)
    (evil_actual : Evil actual) :
    exists b, Best better b /\ Evil b :=
  Exists.intro actual (And.intro
    (leibniz_actual_is_best better Creates actual Omnipotent Omniscient WhollyGood god
      creates_best one_actual best_exists)
    evil_actual)

/-- A0043, uniqueness (VALID) The premises `creates_best` and `one_actual` already exclude two
    distinct best worlds: both would be created, and only one world is actual. So "a UNIQUE
    best world exists" adds nothing to "a best world exists" here; with two distinct best
    worlds the premises are inconsistent (Theodicy 8: "when there is ... nothing
    distinguished, ... nothing at all is done"). -/
theorem leibniz_best_unique {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual) :
    forall b c, Best better b -> Best better c -> b = c := by
  intro b c hb hc
  exact (one_actual b (creates_best god b hb)).trans (one_actual c (creates_best god c hc)).symm

/-- A0043, countermodel (INVALID without `best_exists`) Worlds are the natural numbers and n+1 is
    better than n: there is no maximum (`NoBest`). God has the three attributes, creates every
    best world (vacuously: there is none), and creates world 0, the actual one. Every premise
    of `leibniz_actual_is_best` except `best_exists` holds, and the actual world is not a best
    world. -/
theorem leibniz_needs_best_exists :
    (True /\ True /\ True) /\
    (True /\ True /\ True -> forall b : Nat, Best (fun v w : Nat => w < v) b -> b = 0) /\
    (forall w : Nat, w = 0 -> w = 0) /\
    NoBest (fun v w : Nat => w < v) /\
    Not (Best (fun v w : Nat => w < v) 0) := by
  refine And.intro (And.intro trivial (And.intro trivial trivial)) ?_
  refine And.intro ?_ (And.intro (fun _ h => h) (And.intro ?_ ?_))
  . intro _ b hb
    exact False.elim (hb (b + 1) (Nat.lt_succ_self b))
  . intro w
    exact Exists.intro (w + 1) (Nat.lt_succ_self w)
  . intro h
    exact h 1 (Nat.lt_succ_self 0)

/-- A0043, model (CONSISTENT) The premises of `leibniz_actual_is_best` hold together: one world,
    best, created and actual, with evil in it. -/
theorem leibniz_premises_consistent :
    (True /\ True /\ True) /\
    (True /\ True /\ True -> forall b : Unit, Best (fun _ _ : Unit => False) b -> b = ()) /\
    (forall w : Unit, w = () -> w = ()) /\
    (exists b : Unit, Best (fun _ _ : Unit => False) b) /\
    (fun _ : Unit => True) () := by
  refine And.intro (And.intro trivial (And.intro trivial trivial)) ?_
  refine And.intro (fun _ b _ => rfl) (And.intro (fun _ h => h) (And.intro ?_ trivial))
  exact Exists.intro () (fun _ h => h)

/-- A0043, Leibniz's stronger premise (VALID) "There would be something to correct in the actions
    of God if it were possible to do better" (Theodicy 8): `not_worse`, a being with the three
    attributes does not create a world when a better one is possible. With it, the existence of
    this world (`creates_actual`) is enough: the actual world is a best world, so a best world
    exists. SEP (Leibniz on the Problem of Evil, Sec. 3.1): "The existence of this world proves
    there is a best world". -/
theorem leibniz_world_proves_best {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (not_worse : Omnipotent /\ Omniscient /\ WhollyGood -> forall w, Creates w -> Best better w)
    (creates_actual : Creates actual) :
    Best better actual :=
  not_worse god actual creates_actual

/-- A0043, no best world (INCONSISTENT) "If there were not the best (optimum) among all possible
    worlds, God would not have produced any" (Theodicy 8). With the stronger premise
    `not_worse`, "no maximum" (`no_best`) and "God created this world" cannot all hold: the
    objection from an infinite series of ever better worlds (Adams 1972, as reported by SEP)
    must reject `not_worse` or the creation premise. -/
theorem leibniz_no_best_inconsistent {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (not_worse : Omnipotent /\ Omniscient /\ WhollyGood -> forall w, Creates w -> Best better w)
    (creates_actual : Creates actual)
    (no_best : NoBest better) : False :=
  Core.Greater.not_maximal_of_unbounded better no_best actual (not_worse god actual creates_actual)

theorem leibniz_actual_is_best_twin {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual)
    (best_exists : exists b, Best better b) :
    Best better actual := by
  first | assumption | trivial | grind | solve_by_elim [leibniz_actual_is_best] | (apply leibniz_actual_is_best <;> assumption)

theorem leibniz_no_best_inconsistent_twin {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (not_worse : Omnipotent /\ Omniscient /\ WhollyGood -> forall w, Creates w -> Best better w)
    (creates_actual : Creates actual)
    (no_best : NoBest better) : False := by
  first | assumption | trivial | grind | solve_by_elim [leibniz_no_best_inconsistent] | (apply leibniz_no_best_inconsistent <;> assumption)

-- CONTROL A0043.1 leibniz_actual_is_best: drop premise "best_exists" (leibniz_needs_best_exists is a countermodel)
theorem leibniz_control_best_exists {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (creates_best : Omnipotent /\ Omniscient /\ WhollyGood -> forall b, Best better b -> Creates b)
    (one_actual : forall w, Creates w -> w = actual)
     :
    Best better actual := by
  first | assumption | trivial | grind | solve_by_elim [leibniz_actual_is_best] | (apply leibniz_actual_is_best <;> assumption)

-- CONTROL A0043.2 leibniz_no_best_inconsistent: drop premise "no_best" (the one-world model of leibniz_premises_consistent also satisfies not_worse)
theorem leibniz_control_no_best {W : Type} (better : W -> W -> Prop) (Creates : W -> Prop)
    (actual : W) (Omnipotent Omniscient WhollyGood : Prop)
    (god : Omnipotent /\ Omniscient /\ WhollyGood)
    (not_worse : Omnipotent /\ Omniscient /\ WhollyGood -> forall w, Creates w -> Best better w)
    (creates_actual : Creates actual)
     : False := by
  first | assumption | trivial | grind | solve_by_elim [leibniz_no_best_inconsistent] | (apply leibniz_no_best_inconsistent <;> assumption)

end Classics.Evil
