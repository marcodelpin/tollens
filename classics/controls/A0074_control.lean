/-
  NEGATIVE CONTROL for A0074 (was K47) - Foot (1967): the trolley driver, double effect and negative duties

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): dde_common_verdicts without "dde_side" and without "dde_means", numbers_footbridge_inconsistent without "numbers", dde_numbers_inconsistent without "dde_means", and the numbers principle in the model of common_verdicts_model; same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Deontic

/-- Act reading: an act is forbidden when it is not permissible. -/
def Forbidden {A : Type} (Permissible : A -> Prop) (a : A) : Prop := Not (Permissible a)

end Core.Deontic

namespace Classics.Trolley

open Core.Deontic (Forbidden)

/-! ### The cases

  `Case`: the agent's act in each case. `driver`: Foot's driver turns his trolley onto the
  one. `switch`: Thomson's bystander throws the switch. `footbridge`: the bystander shoves the
  man off the footbridge. `transplant`: the surgeon cuts up one patient for five. `loop`:
  the bystander turns the trolley onto a side track that loops back, where the one's body
  stops it. In every case the act leaves one dead instead of five. -/

/-- The acts of the five cases. -/
inductive Case
  | driver
  | switch
  | footbridge
  | transplant
  | loop

/-- The act kills someone (the one). True in every case: turning a trolley onto a man kills
    him (Thomson 1985, p. 1397). -/
def kills (_ : Case) : Prop := True

/-- Not acting would KILL the five (not merely let them die). Only the driver "would be
    driving a trolley into the five if he does not turn it" (Thomson 1985, p. 1397). -/
def alt_kills (c : Case) : Prop := Case.rec True False False False False c

/-- The one's death (or his being hit) is the agent's means to saving the five: the agent
    "needs" the one (Thomson 1985, p. 1401). Footbridge, transplant and loop. -/
def means (c : Case) : Prop := Case.rec False False True True True c

/-- The act ends in fewer deaths than not acting (one instead of five). True in every case. -/
def fewer (_ : Case) : Prop := True

/-! ### A0074 - Foot (1967): the trolley driver, double effect and negative duties -/

/-- A0074 (VALID) Double effect gives the common verdicts. `dde_means`: a death intended as a
    means is forbidden (the traditional condition "the good effect be not produced by means
    of the evil effect", Mangan 1949, SEP); `dde_side`: a death that is not a means, when the
    good outweighs it, may be permitted (proportionality). With the case facts: turning the
    trolley at the switch is permissible, shoving the man off the footbridge is forbidden. -/
theorem dde_common_verdicts (Permissible : Case -> Prop)
    (dde_means : forall c, means c -> Forbidden Permissible c)
    (dde_side : forall c, Not (means c) -> fewer c -> Permissible c) :
    Permissible Case.switch /\ Forbidden Permissible Case.footbridge :=
  And.intro (dde_side Case.switch (fun h => h) trivial) (dde_means Case.footbridge trivial)

/-- A0074 (VALID) Foot's own solution. `negative_duty`: killing is worse than letting die, so
    much that killing one to save five who would otherwise only die is forbidden (Thomson's
    thesis (I), 1985, p. 1396); `fewer_harm`: when every option kills, kill fewer. The surgeon
    would kill one rather than let five die: forbidden; the driver chooses between killing
    one and killing five: permissible. -/
theorem foot_driver_and_transplant (Permissible : Case -> Prop)
    (negative_duty : forall c, kills c -> Not (alt_kills c) -> Forbidden Permissible c)
    (fewer_harm : forall c, kills c -> alt_kills c -> fewer c -> Permissible c) :
    Permissible Case.driver /\ Forbidden Permissible Case.transplant :=
  And.intro (fewer_harm Case.driver trivial trivial trivial)
    (negative_duty Case.transplant trivial (fun h => h))

/-- A0074 (INCONSISTENT) "The numbers count" (`numbers`: an act that ends in fewer deaths is
    permissible) with the common footbridge verdict: shoving the man ends in fewer deaths. -/
theorem numbers_footbridge_inconsistent (Permissible : Case -> Prop)
    (numbers : forall c, fewer c -> Permissible c)
    (footbridge_forbidden : Forbidden Permissible Case.footbridge) : False :=
  footbridge_forbidden (numbers Case.footbridge trivial)

/-- A0074 (INCONSISTENT) A pair of principles inconsistent on the footbridge facts alone, with
    no verdict assumed: double effect forbids the push (the death is a means), the numbers
    permit it (one instead of five). -/
theorem dde_numbers_inconsistent (Permissible : Case -> Prop)
    (dde_means : forall c, means c -> Forbidden Permissible c)
    (numbers : forall c, fewer c -> Permissible c) : False :=
  dde_means Case.footbridge trivial (numbers Case.footbridge trivial)

/-- A0074 (CONSISTENT) A model of double effect (both clauses), Foot's tie-break among negative
    duties, and the four verdicts: driver and switch permissible, footbridge and transplant
    forbidden. Permissible = the death is not a means. The numbers principle fails in it, and
    so does Foot's thesis (I) (the switch kills one rather than let five die, and is
    permitted): double effect does not need either. -/
theorem common_verdicts_model :
    let Permissible := fun (c : Case) => Not (means c)
    (forall c, means c -> Forbidden Permissible c) /\
    (forall c, Not (means c) -> fewer c -> Permissible c) /\
    (forall c, kills c -> alt_kills c -> fewer c -> Permissible c) /\
    Permissible Case.driver /\ Permissible Case.switch /\
    Forbidden Permissible Case.footbridge /\ Forbidden Permissible Case.transplant /\
    Not (forall c, fewer c -> Permissible c) /\
    Not (forall c, kills c -> Not (alt_kills c) -> Forbidden Permissible c) := by
  refine And.intro (fun _ h hn => hn h) (And.intro (fun _ h _ => h) (And.intro ?_
    (And.intro (fun h => h) (And.intro (fun h => h) (And.intro (fun h => h trivial)
    (And.intro (fun h => h trivial) (And.intro ?_ ?_)))))))
  case refine_1 =>
    intro c _ halt _
    cases c
    case driver => exact fun h => h
    all_goals exact False.elim halt
  case refine_2 =>
    intro h
    exact h Case.footbridge trivial trivial
  case refine_3 =>
    intro h
    exact h Case.switch trivial (fun h => h) (fun h => h)

theorem dde_common_verdicts_twin (Permissible : Case -> Prop)
    (dde_means : forall c, means c -> Forbidden Permissible c)
    (dde_side : forall c, Not (means c) -> fewer c -> Permissible c) :
    Permissible Case.switch /\ Forbidden Permissible Case.footbridge := by
  first | assumption | trivial | grind | solve_by_elim [dde_common_verdicts] | (apply dde_common_verdicts <;> assumption)

theorem foot_driver_and_transplant_twin (Permissible : Case -> Prop)
    (negative_duty : forall c, kills c -> Not (alt_kills c) -> Forbidden Permissible c)
    (fewer_harm : forall c, kills c -> alt_kills c -> fewer c -> Permissible c) :
    Permissible Case.driver /\ Forbidden Permissible Case.transplant := by
  first | assumption | trivial | grind | solve_by_elim [foot_driver_and_transplant] | (apply foot_driver_and_transplant <;> assumption)

theorem numbers_footbridge_inconsistent_twin (Permissible : Case -> Prop)
    (numbers : forall c, fewer c -> Permissible c)
    (footbridge_forbidden : Forbidden Permissible Case.footbridge) : False := by
  first | assumption | trivial | grind | solve_by_elim [numbers_footbridge_inconsistent] | (apply numbers_footbridge_inconsistent <;> assumption)

theorem dde_numbers_inconsistent_twin (Permissible : Case -> Prop)
    (dde_means : forall c, means c -> Forbidden Permissible c)
    (numbers : forall c, fewer c -> Permissible c) : False := by
  first | assumption | trivial | grind | solve_by_elim [dde_numbers_inconsistent] | (apply dde_numbers_inconsistent <;> assumption)

-- CONTROL A0074.1 dde_common_verdicts: drop premise "dde_side" (nothing makes the switch permissible)
theorem dde_side_control (Permissible : Case -> Prop)
    (dde_means : forall c, means c -> Forbidden Permissible c) :
    Permissible Case.switch /\ Forbidden Permissible Case.footbridge := by
  first | assumption | trivial | grind | solve_by_elim [dde_common_verdicts] | (apply dde_common_verdicts <;> assumption)

-- CONTROL A0074.2 dde_common_verdicts: drop premise "dde_means" (nothing forbids the push)
theorem dde_means_control (Permissible : Case -> Prop)
    (dde_side : forall c, Not (means c) -> fewer c -> Permissible c) :
    Permissible Case.switch /\ Forbidden Permissible Case.footbridge := by
  first | assumption | trivial | grind | solve_by_elim [dde_common_verdicts] | (apply dde_common_verdicts <;> assumption)

-- CONTROL A0074.3 numbers_footbridge_inconsistent: drop premise "numbers" (common_verdicts_model is a model)
theorem numbers_control (Permissible : Case -> Prop)
    (footbridge_forbidden : Forbidden Permissible Case.footbridge) : False := by
  first | assumption | trivial | grind | solve_by_elim [numbers_footbridge_inconsistent] | (apply numbers_footbridge_inconsistent <;> assumption)

-- CONTROL A0074.4 dde_numbers_inconsistent: drop premise "dde_means"
theorem dde_numbers_control (Permissible : Case -> Prop)
    (numbers : forall c, fewer c -> Permissible c) : False := by
  first | assumption | trivial | grind | solve_by_elim [dde_numbers_inconsistent] | (apply dde_numbers_inconsistent <;> assumption)

-- CONTROL A0074.5 the numbers principle in the model of common_verdicts_model
theorem numbers_in_model_control :
    let Permissible := fun (c : Case) => Not (means c)
    forall c, fewer c -> Permissible c := by
  first | assumption | trivial | grind | solve_by_elim [common_verdicts_model] | (apply common_verdicts_model <;> assumption)

end Classics.Trolley
