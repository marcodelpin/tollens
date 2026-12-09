/-
  NEGATIVE CONTROL for A0066 (was K39) - The argument from divine foreknowledge (Luther, De servo arbitrio, 1525; SEP Basic Argument)

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): fixity_valid without "fixity" and theological_fatalism_valid without "pap" (consequence_reading_invalid is a countermodel to the first); same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Modal

/-- A modal proposition: true or false at each possible world. -/
abbrev MProp (W : Type) := W -> Prop

/-- Necessity: `p` holds at every world accessible from the current one. -/
def Box {W : Type} (R : W -> W -> Prop) (p : MProp W) : MProp W := fun w => forall v, R w v -> p v

/-- Possibility: `p` holds at some world accessible from the current one. -/
def Dia {W : Type} (R : W -> W -> Prop) (p : MProp W) : MProp W := fun w => exists v, R w v /\ p v

/-- Axiom K, valid in every frame: necessity distributes over implication. -/
theorem box_k {W : Type} (R : W -> W -> Prop) (p q : MProp W) (w : W)
    (himp : Box R (fun v => p v -> q v) w) (hp : Box R p w) : Box R q w :=
  fun v hv => himp v hv (hp v hv)

/-- The scope distinction, "necessity of the consequence" against "necessity of the consequent":
    "necessarily (if p then q)" and "p" do NOT give "necessarily q", even in S5. Countermodel:
    two worlds, each seeing both (the universal frame); p and q true only at `true`. At
    `true`, p holds and "if p then q" holds at every world, but q fails at `false`. Only
    "if p then necessarily q" (the necessity on the consequent) would give it. No axiom. -/
theorem consequence_not_consequent :
    Not (forall (p q : MProp Bool) (w : Bool),
      Box (fun (_ _ : Bool) => True) (fun v => p v -> q v) w -> p w ->
        Box (fun (_ _ : Bool) => True) q w) := by
  intro h
  have hq : false = true :=
    h (fun v => v = true) (fun v => v = true) true (fun _ _ hv => hv) rfl false trivial
  exact Bool.noConfusion hq

end Core.Modal

namespace Classics.Foreknowledge

/-! ### A0066 - The argument from foreknowledge

  `W`: possible worlds; `R w v`: v is possible from w (what can still be otherwise, at the time
  of the act). `knew w`: God foreknew that I would do A (in world w). `does w`: I do A. `free w`:
  I do A freely. Necessity is `Box R` (Proofs/Core/Modal.lean). Infallibility, "it is not
  possible that God believes p and p is false" (SEP, Sec. 1), is `Box R (knew -> does)`: the
  necessity of the consequence. -/

open Core.Modal (MProp Box Dia box_k consequence_not_consequent)

/-- A0066 (INVALID) From infallibility read as the necessity of the consequence, and from God's
    foreknowledge, "necessarily I do A" does NOT follow, even in S5 (every world sees every
    world). Countermodel (Core `consequence_not_consequent`): two worlds; at `true` I do A and
    God foreknew it; at `false` I do not, and God did not foreknow it. Erasmus, De libero
    arbitrio (Opera omnia IX, col. 1231): "What if Judas had changed his will? God's
    foreknowledge would not have been false, since He would have foreknown exactly that". -/
theorem consequence_reading_invalid :
    Not (forall (knew does : MProp Bool) (w : Bool),
      Box (fun (_ _ : Bool) => True) (fun v => knew v -> does v) w -> knew w ->
        Box (fun (_ _ : Bool) => True) does w) :=
  consequence_not_consequent

/-- A0066 (VALID) With the necessity on the consequent ("if God foreknew it, then necessarily I
    do A") the step is modus ponens. This is the reading the scholastics, as Erasmus reports
    them, reject ("consequentis necessitatem rejiciunt"). -/
theorem consequent_reading_valid {W : Type} (R : W -> W -> Prop) (knew does : MProp W) (w : W)
    (foreknowledge : knew w)
    (necessity_of_consequent : knew w -> Box R does w) : Box R does w :=
  necessity_of_consequent foreknowledge

/-- A0066 (VALID) Luther's route: God's knowledge is "eternal and immutable, for it is part of
    his nature", so it is itself necessary (`immutable_knowledge`); with infallibility as the
    necessity of the consequence, axiom K (the Transfer of Necessity Principle, SEP premise 5)
    gives "necessarily I do A". -/
theorem immutability_valid {W : Type} (R : W -> W -> Prop) (knew does : MProp W) (w : W)
    (immutable_knowledge : Box R knew w)
    (infallible : Box R (fun v => knew v -> does v) w) : Box R does w :=
  box_k R knew does w infallible immutable_knowledge

/-- A0066 (VALID) The SEP's Basic Argument, steps 1-6: God foreknew (1); what is past is now
    necessary (2, the Principle of the Necessity of the Past, applied to God's past belief:
    `fixity`); so it is now necessary that God foreknew (3); infallibility (4); transfer of
    necessity (5, axiom K); so it is now necessary that I do A (6). -/
theorem fixity_valid {W : Type} (R : W -> W -> Prop) (knew does : MProp W) (w : W)
    (foreknowledge : knew w)
    (fixity : knew w -> Box R knew w)
    (infallible : Box R (fun v => knew v -> does v) w) : Box R does w :=
  immutability_valid R knew does w (fixity foreknowledge) infallible

/-- A0066 (VALID) The whole Basic Argument, steps 1-10: with the Principle of Alternate
    Possibilities (9: acting freely requires that not doing A be possible, `pap`), I do not
    do A freely. Every premise is used. -/
theorem theological_fatalism_valid {W : Type} (R : W -> W -> Prop) (knew does free : MProp W)
    (w : W)
    (foreknowledge : knew w)
    (fixity : knew w -> Box R knew w)
    (infallible : Box R (fun v => knew v -> does v) w)
    (pap : free w -> Dia R (fun v => Not (does v)) w) : Not (free w) := by
  intro hfree
  have hnec : Box R does w := fixity_valid R knew does w foreknowledge fixity infallible
  cases pap hfree with
  | intro v hv => exact hv.2 (hnec v hv.1)

theorem fixity_valid_twin {W : Type} (R : W -> W -> Prop) (knew does : MProp W) (w : W)
    (foreknowledge : knew w)
    (fixity : knew w -> Box R knew w)
    (infallible : Box R (fun v => knew v -> does v) w) : Box R does w := by
  first | assumption | trivial | grind | solve_by_elim [fixity_valid] | (apply fixity_valid <;> assumption)

theorem theological_fatalism_valid_twin {W : Type} (R : W -> W -> Prop) (knew does free : MProp W)
    (w : W)
    (foreknowledge : knew w)
    (fixity : knew w -> Box R knew w)
    (infallible : Box R (fun v => knew v -> does v) w)
    (pap : free w -> Dia R (fun v => Not (does v)) w) : Not (free w) := by
  first | assumption | trivial | grind | solve_by_elim [theological_fatalism_valid] | (apply theological_fatalism_valid <;> assumption)

-- CONTROL A0066.1 fixity_valid: drop premise "fixity" (consequence_reading_invalid is a countermodel)
theorem fixity_control {W : Type} (R : W -> W -> Prop) (knew does : MProp W) (w : W)
    (foreknowledge : knew w)
    (infallible : Box R (fun v => knew v -> does v) w) : Box R does w := by
  first | assumption | trivial | grind | solve_by_elim [fixity_valid] | (apply fixity_valid <;> assumption)

-- CONTROL A0066.2 theological_fatalism_valid: drop premise "pap"
theorem pap_control {W : Type} (R : W -> W -> Prop) (knew does free : MProp W)
    (w : W)
    (foreknowledge : knew w)
    (fixity : knew w -> Box R knew w)
    (infallible : Box R (fun v => knew v -> does v) w) : Not (free w) := by
  first | assumption | trivial | grind | solve_by_elim [theological_fatalism_valid] | (apply theological_fatalism_valid <;> assumption)

end Classics.Foreknowledge
