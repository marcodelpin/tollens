/-
  NEGATIVE CONTROL for A0067 (was K40) - The replies: Boethius (conditioned necessity), Ockham (the necessity of the past), Erasmus (De libero arbitrio, 1524)

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): False from foreknowledge, infallibility and the ability to do otherwise without "fixity" (foreknowledge_and_alternatives_consistent is a model), and the model's foreknowledge claimed necessary (foreknowledge_not_necessary_in_model); same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Modal

/-- A modal proposition: true or false at each possible world. -/
abbrev MProp (W : Type) := W -> Prop

/-- Necessity: `p` holds at every world accessible from the current one. -/
def Box {W : Type} (R : W -> W -> Prop) (p : MProp W) : MProp W := fun w => forall v, R w v -> p v

/-- Possibility: `p` holds at some world accessible from the current one. -/
def Dia {W : Type} (R : W -> W -> Prop) (p : MProp W) : MProp W := fun w => exists v, R w v /\ p v

/-- The universal frame: every world is accessible from every world (a model of S5). -/
def UniversalFrame {W : Type} (R : W -> W -> Prop) : Prop := forall w v, R w v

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

/-! ### A0067 - The replies: Boethius, Ockham, Erasmus

  Same vocabulary as A0066. The replies keep foreknowledge and infallibility and deny that God's
  foreknowledge is itself necessary: Boethius's "conditioned" necessity is the necessity of the
  consequence; Ockham restricts the necessity of the past ("accidental necessity") so that it
  does not cover God's past beliefs about the future (SEP, Sec. 1 and 3.1); Erasmus's Judas
  could have changed his will, and God would have foreknown that. -/

open Core.Modal (MProp Box Dia UniversalFrame consequence_not_consequent)

/-- A0067 (INVALID) Boethius, Consolation V, prose 6: "if you know that someone is walking, he
    must necessarily be walking" (the "conditioned" necessity) does not carry "that other
    simple necessity". In modal terms: "necessarily (if known, then walking)" and "known" do
    not give "necessarily walking"; same countermodel as A0066. -/
theorem boethius_conditioned_not_simple :
    Not (forall (known walking : MProp Bool) (w : Bool),
      Box (fun (_ _ : Bool) => True) (fun v => known v -> walking v) w -> known w ->
        Box (fun (_ _ : Bool) => True) walking w) :=
  consequence_not_consequent

/-- A0067 (CONSISTENT) Foreknowledge, infallibility, omniscience and the ability to do otherwise
    hold together. Model: two worlds, each possible from each (S5); I do A only at `true`, and
    God foreknows exactly what I do in each world. At `true`: God foreknew, I do A, the
    conditional "if God foreknew, I do A" is necessary, God foreknows whatever I do in every
    world, and not doing A is possible. -/
theorem foreknowledge_and_alternatives_consistent :
    let R := fun (_ _ : Bool) => True
    let knew := fun (v : Bool) => v = true
    let does := fun (v : Bool) => v = true
    UniversalFrame R /\ knew true /\ does true /\
    Box R (fun v => knew v -> does v) true /\
    (forall v, does v -> knew v) /\
    Dia R (fun v => Not (does v)) true :=
  And.intro (fun _ _ => trivial)
    (And.intro rfl
      (And.intro rfl
        (And.intro (fun _ _ h => h)
          (And.intro (fun _ h => h)
            (Exists.intro false (And.intro trivial Bool.noConfusion))))))

/-- A0067 (CONSISTENT, the cost) In that model God's foreknowledge is NOT itself necessary: at
    `false`, where I do not do A, God did not foreknow it. This is the premise Ockham denies
    (the necessity of the past does not cover God's past beliefs about the future) and the one
    Luther asserts (God's knowledge is immutable). -/
theorem foreknowledge_not_necessary_in_model :
    let R := fun (_ _ : Bool) => True
    let knew := fun (v : Bool) => v = true
    knew true /\ Not (Box R knew true) :=
  And.intro rfl (fun h => Bool.noConfusion (h false trivial))

/-- A0067 (INCONSISTENT) Fixity of God's past belief, infallibility, foreknowledge and the
    ability not to do A cannot all hold: one of them must go. The incompatibilist answers
    drop the ability (Luther) or infallible foreknowledge; Ockham and Erasmus keep both and
    drop fixity for God's beliefs; Boethius drops "God foreknew" as a fact located in the past
    (SEP, Sec. 2.3). -/
theorem fixity_inconsistent_with_alternatives {W : Type} (R : W -> W -> Prop)
    (knew does : MProp W) (w : W)
    (foreknowledge : knew w)
    (fixity : knew w -> Box R knew w)
    (infallible : Box R (fun v => knew v -> does v) w)
    (can_do_otherwise : Dia R (fun v => Not (does v)) w) : False := by
  cases can_do_otherwise with
  | intro v hv => exact hv.2 (infallible v hv.1 (fixity foreknowledge v hv.1))

theorem fixity_inconsistent_with_alternatives_twin {W : Type} (R : W -> W -> Prop)
    (knew does : MProp W) (w : W)
    (foreknowledge : knew w)
    (fixity : knew w -> Box R knew w)
    (infallible : Box R (fun v => knew v -> does v) w)
    (can_do_otherwise : Dia R (fun v => Not (does v)) w) : False := by
  first | assumption | trivial | grind | solve_by_elim [fixity_inconsistent_with_alternatives] | (apply fixity_inconsistent_with_alternatives <;> assumption)

-- CONTROL A0067.1 fixity_inconsistent_with_alternatives: drop premise "fixity" (foreknowledge_and_alternatives_consistent is a model)
theorem no_fixity_control {W : Type} (R : W -> W -> Prop)
    (knew does : MProp W) (w : W)
    (foreknowledge : knew w)
    (infallible : Box R (fun v => knew v -> does v) w)
    (can_do_otherwise : Dia R (fun v => Not (does v)) w) : False := by
  first | assumption | trivial | grind | solve_by_elim [fixity_inconsistent_with_alternatives] | (apply fixity_inconsistent_with_alternatives <;> assumption)

-- CONTROL A0067.2 the model of foreknowledge_and_alternatives_consistent with God's foreknowledge necessary (foreknowledge_not_necessary_in_model)
theorem necessary_in_model_control :
    let R := fun (_ _ : Bool) => True
    let knew := fun (v : Bool) => v = true
    Box R knew true := by
  first | assumption | trivial | grind | solve_by_elim [foreknowledge_not_necessary_in_model] | (apply foreknowledge_not_necessary_in_model <;> assumption)

end Classics.Foreknowledge
