import Proofs.Core.Deontic

/-
  Classic arguments - the trolley problem: Foot (1967) and Thomson (1976, 1985, 2008).

  A0074: Foot, "The Problem of Abortion and the Doctrine of the Double Effect" (Oxford Review 5,
  1967), as reported by Thomson (1985) and the SEP. The driver of a runaway trolley may turn it
  from five track workmen onto one; a surgeon may not cut up one patient to save five. Foot
  considers the doctrine of double effect (a death intended as a means is forbidden, a death
  foreseen as a side effect may be permitted if proportionate) and proposes instead that "the
  negative duty to refrain from causing injury is stricter than the positive duty to provide
  aid" (Thomson's summary, 1985, p. 1396, note 4), so that, in Thomson's words, "(I) Killing one
  is worse than letting five die"; the driver chooses between killing one and killing five. The
  two cases now standard are Thomson's: the bystander at the switch (1976, 1985) and the
  footbridge, "Fat Man" (1985). VALID: double effect gives the common verdicts (switch
  permissible, footbridge not); VALID: Foot's duties give her verdicts (driver permissible,
  transplant not); INCONSISTENT: "the numbers count" with the footbridge verdict, and double
  effect with the numbers count on the footbridge; CONSISTENT: a model of double effect, Foot's
  tie-break among negative duties and the four verdicts.
  A0075: Thomson's critique. "Killing, Letting Die, and the Trolley Problem" (Monist 1976) and
  "The Trolley Problem" (Yale Law Journal 1985): the bystander "kills one" if he throws the
  switch and "lets five die" if he does not, so if he may turn the trolley "there is serious
  trouble for Mrs. Foot's thesis (I)" (1985, p. 1397): INCONSISTENT; the loop variant, where the
  agent "needs the one" yet "may proceed" (pp. 1402-1403): INCONSISTENT with double effect read
  as a ban on using as a means; VALID: Thomson's 1985 principle (deflect a threat by means that
  infringe no right of the one) gives switch and loop permissible, footbridge not. "Turning the
  Trolley" (Philosophy and Public Affairs 36, 2008, pp. 359-374): Thomson changes her mind and
  holds that the bystander may NOT turn the trolley; a different premise set, VALID for that
  verdict and CONSISTENT, inconsistent with her 1985 verdict.

  Neutral reading: a verdict says what follows from which premises. It does not say which
  principle is correct, or whether turning the trolley is permissible.

  Prior formalizations (calibration): Lean 4, M. Brantner, "formal-logos",
  TruthCore/Ethics/Trolley.lean with Results/Ethics/Trolley/Solution.lean: four scenarios as
  causal graphs; double effect, the means principle and a redirection principle each yield the
  common triad (switch yes, footbridge no, transplant no); act consequentialism is excluded by
  the footbridge verdict, no-killing deontology by the switch verdict; on the loop, double
  effect (causal reading) forbids, redirection permits. A0074-A0075 agree on every shared verdict.
  Lean 4, "ZTL" (inventor1975), lean/Trolley.lean: the counting and the doing principles form an
  inconsistent pair on the switch (`bridges_refuted_pair`); A0075 `doing_numbers_inconsistent`
  agrees. Automated (not Lean): Govindarajulu and Bringsjord, "On Automating the Doctrine of
  Double Effect" (IJCAI 2017, arXiv:1703.08922): switch permitted, push not; A0074 agrees.
-/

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

end Classics.Trolley
