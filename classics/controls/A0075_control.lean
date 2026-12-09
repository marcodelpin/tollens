/-
  NEGATIVE CONTROL for A0075 (was K48) - Thomson (1976, 1985, 2008): the bystander at the switch, the loop and the reversal

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): bystander_refutes_thesis_one without "negative_duty", loop_refutes_means_ban without "loop_permissible", thomson_1985_verdicts without "no_infringing", thomson_2008_switch_forbidden without "no_imposing", and the 1985 switch verdict in the model of thomson_2008_model; same generic proof.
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

/-! ### A0075 - Thomson (1976, 1985, 2008): the bystander, the loop and the reversal -/

/-- A0075 (INCONSISTENT) The bystander at the switch against Foot's thesis (I). If the
    bystander throws the switch "he kills the one"; if he does not, "he merely fails to save
    them - he lets them die" (Thomson 1985, p. 1397). `negative_duty` forbids it, and Thomson:
    "my own feeling is that the bystander may intervene". -/
theorem bystander_refutes_thesis_one (Permissible : Case -> Prop)
    (negative_duty : forall c, kills c -> Not (alt_kills c) -> Forbidden Permissible c)
    (switch_permissible : Permissible Case.switch) : False :=
  negative_duty Case.switch trivial (fun h => h) switch_permissible

/-- A0075 (INCONSISTENT) A pair of principles inconsistent on the switch facts alone: Foot's
    thesis (I) forbids turning (it kills one, and not turning only lets five die), the
    numbers permit it. -/
theorem doing_numbers_inconsistent (Permissible : Case -> Prop)
    (negative_duty : forall c, kills c -> Not (alt_kills c) -> Forbidden Permissible c)
    (numbers : forall c, fewer c -> Permissible c) : False :=
  negative_duty Case.switch trivial (fun h => h) (numbers Case.switch trivial)

/-- A0075 (INCONSISTENT) The loop variant against double effect read as a ban on using the one
    as a means. In the loop "the agent here needs the one (fat) track workman ... if he is to
    save his five", yet "it really does seem right to think (despite the discomfort) that the
    agent may proceed" (Thomson 1985, pp. 1402-1403). -/
theorem loop_refutes_means_ban (Permissible : Case -> Prop)
    (dde_means : forall c, means c -> Forbidden Permissible c)
    (loop_permissible : Permissible Case.loop) : False :=
  dde_means Case.loop trivial loop_permissible

/-- The bystander makes the threat to the five threaten the one instead (switch, loop,
    footbridge; not the driver, who is the threat, nor the surgeon). -/
def deflects (c : Case) : Prop := Case.rec False True True False True c

/-- The agent's means "themselves constitute an infringement of a right of the one's":
    shoving a man off a footbridge does, turning a trolley does not (Thomson 1985, p. 1409);
    cutting up a patient does. -/
def infringes (c : Case) : Prop := Case.rec False False True True False c

/-- A0075 (VALID) Thomson's 1985 principle: "it is not morally required of us that we let a
    burden descend out of the blue onto five when we can make it instead descend onto one if
    we can make it descend onto the one by means which do not themselves constitute
    infringements of rights of the one" (p. 1409). `redirect`: deflecting a threat onto fewer
    by means that infringe no right is permissible; `no_infringing`: means that infringe a
    right are forbidden. Switch and loop permissible, footbridge forbidden. -/
theorem thomson_1985_verdicts (Permissible : Case -> Prop)
    (redirect : forall c, deflects c -> Not (infringes c) -> fewer c -> Permissible c)
    (no_infringing : forall c, infringes c -> Forbidden Permissible c) :
    Permissible Case.switch /\ Permissible Case.loop /\ Forbidden Permissible Case.footbridge :=
  And.intro (redirect Case.switch trivial (fun h => h) trivial)
    (And.intro (redirect Case.loop trivial (fun h => h) trivial)
      (no_infringing Case.footbridge trivial))

/-- The bystander would not pay the cost himself: offered a third option, turning the trolley
    onto himself, he would not take it (Thomson 2008, "Bystander's Three Options", as reported
    by the SEP and by Rechnitzer 2022). True of the bystander's acts, not of the driver's. -/
def would_not_pay (c : Case) : Prop := Case.rec False True True True True c

/-- A0075 (VALID) Thomson 2008. `no_imposing`: one may not make another pay a cost of a good
    deed that one would not pay oneself ("Doing so would be like stealing someone's wallet
    to give to charity", SEP). With the bystander unwilling to turn the trolley onto himself,
    turning it onto the one is forbidden, and so is the push. Foot's thesis (I), which Thomson
    2008 states as "A must let five die if saving them requires killing B" (Rechnitzer 2022,
    quoting p. 360), forbids the switch by itself as well (`bystander_refutes_thesis_one`). -/
theorem thomson_2008_switch_forbidden (Permissible : Case -> Prop)
    (no_imposing : forall c, kills c -> would_not_pay c -> Forbidden Permissible c) :
    Forbidden Permissible Case.switch /\ Forbidden Permissible Case.footbridge :=
  And.intro (no_imposing Case.switch trivial trivial)
    (no_imposing Case.footbridge trivial trivial)

/-- A0075 (CONSISTENT) The 2008 premise set has a model: Foot's thesis (I), the tie-break among
    negative duties ("A must not kill five if he can instead kill one", p. 360), the
    principle against imposing costs, the driver's turning permissible and every other act
    forbidden (switch and footbridge included). The 1985 verdict on the switch fails in it,
    so the two sets of Thomson's premises differ exactly on the switch. -/
theorem thomson_2008_model :
    let Permissible := fun (c : Case) => alt_kills c
    (forall c, kills c -> Not (alt_kills c) -> Forbidden Permissible c) /\
    (forall c, kills c -> alt_kills c -> fewer c -> Permissible c) /\
    (forall c, kills c -> would_not_pay c -> Forbidden Permissible c) /\
    Permissible Case.driver /\ Forbidden Permissible Case.switch /\
    Forbidden Permissible Case.footbridge /\ Not (Permissible Case.switch) := by
  refine And.intro (fun _ _ h => h) (And.intro (fun _ _ h _ => h) (And.intro ?_
    (And.intro trivial (And.intro (fun h => h) (And.intro (fun h => h) (fun h => h))))))
  intro c _ hw
  cases c
  case driver => exact False.elim hw
  all_goals exact fun h => h

theorem bystander_refutes_thesis_one_twin (Permissible : Case -> Prop)
    (negative_duty : forall c, kills c -> Not (alt_kills c) -> Forbidden Permissible c)
    (switch_permissible : Permissible Case.switch) : False := by
  first | assumption | trivial | grind | solve_by_elim [bystander_refutes_thesis_one] | (apply bystander_refutes_thesis_one <;> assumption)

theorem doing_numbers_inconsistent_twin (Permissible : Case -> Prop)
    (negative_duty : forall c, kills c -> Not (alt_kills c) -> Forbidden Permissible c)
    (numbers : forall c, fewer c -> Permissible c) : False := by
  first | assumption | trivial | grind | solve_by_elim [doing_numbers_inconsistent] | (apply doing_numbers_inconsistent <;> assumption)

theorem loop_refutes_means_ban_twin (Permissible : Case -> Prop)
    (dde_means : forall c, means c -> Forbidden Permissible c)
    (loop_permissible : Permissible Case.loop) : False := by
  first | assumption | trivial | grind | solve_by_elim [loop_refutes_means_ban] | (apply loop_refutes_means_ban <;> assumption)

theorem thomson_1985_verdicts_twin (Permissible : Case -> Prop)
    (redirect : forall c, deflects c -> Not (infringes c) -> fewer c -> Permissible c)
    (no_infringing : forall c, infringes c -> Forbidden Permissible c) :
    Permissible Case.switch /\ Permissible Case.loop /\ Forbidden Permissible Case.footbridge := by
  first | assumption | trivial | grind | solve_by_elim [thomson_1985_verdicts] | (apply thomson_1985_verdicts <;> assumption)

theorem thomson_2008_switch_forbidden_twin (Permissible : Case -> Prop)
    (no_imposing : forall c, kills c -> would_not_pay c -> Forbidden Permissible c) :
    Forbidden Permissible Case.switch /\ Forbidden Permissible Case.footbridge := by
  first | assumption | trivial | grind | solve_by_elim [thomson_2008_switch_forbidden] | (apply thomson_2008_switch_forbidden <;> assumption)

-- CONTROL A0075.1 bystander_refutes_thesis_one: drop premise "negative_duty" (common_verdicts_model, A0074, is a model)
theorem negative_duty_control (Permissible : Case -> Prop)
    (switch_permissible : Permissible Case.switch) : False := by
  first | assumption | trivial | grind | solve_by_elim [bystander_refutes_thesis_one] | (apply bystander_refutes_thesis_one <;> assumption)

-- CONTROL A0075.2 loop_refutes_means_ban: drop premise "loop_permissible"
theorem loop_permissible_control (Permissible : Case -> Prop)
    (dde_means : forall c, means c -> Forbidden Permissible c) : False := by
  first | assumption | trivial | grind | solve_by_elim [loop_refutes_means_ban] | (apply loop_refutes_means_ban <;> assumption)

-- CONTROL A0075.3 thomson_1985_verdicts: drop premise "no_infringing" (nothing forbids the push)
theorem no_infringing_control (Permissible : Case -> Prop)
    (redirect : forall c, deflects c -> Not (infringes c) -> fewer c -> Permissible c) :
    Permissible Case.switch /\ Permissible Case.loop /\ Forbidden Permissible Case.footbridge := by
  first | assumption | trivial | grind | solve_by_elim [thomson_1985_verdicts] | (apply thomson_1985_verdicts <;> assumption)

-- CONTROL A0075.4 thomson_2008_switch_forbidden: drop premise "no_imposing" (nothing forbids the switch)
theorem no_imposing_control (Permissible : Case -> Prop) :
    Forbidden Permissible Case.switch /\ Forbidden Permissible Case.footbridge := by
  first | assumption | trivial | grind | solve_by_elim [thomson_2008_switch_forbidden] | (apply thomson_2008_switch_forbidden <;> assumption)

-- CONTROL A0075.5 the 1985 switch verdict in the model of thomson_2008_model
theorem switch_1985_in_2008_model_control :
    let Permissible := fun (c : Case) => alt_kills c
    Permissible Case.switch := by
  first | assumption | trivial | grind | solve_by_elim [thomson_2008_model] | (apply thomson_2008_model <;> assumption)

end Classics.Trolley
