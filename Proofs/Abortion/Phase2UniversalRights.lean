import Proofs.Core.Equivocation

/-
  PHASE 2 - internal critique: from premises a position itself ACCEPTS.
  Lean 4, core only.

  Method examined: moral rules have necessary FORMAL features (they hold
  for all); and the universal human rights texts are widely accepted. If a position
  contradicts rights its holders recognise, it is inconsistent by premises its holders
  accept, not by premises added from outside.

  Texts (checked 2026-12-06; wording to confirm on the official treaty texts):
  - ICCPR art. 6.1: "Every human being has the inherent right to life."
  - UDHR art. 1: "All human beings are BORN free and equal in dignity and rights";
    the meaning of "born" was debated by the drafters (moral vs physical birth).
  - UDHR preamble, ICCPR preamble: "inherent dignity".
  - CRC preamble: protection "before as well as after birth" (its drafting record
    is contested); American Convention art. 4.1: life protected "in general, from
    the moment of conception".
-/

namespace Phase2UniversalRights

variable {Being : Type}

/-- U1 (INVALID) Universality is a real formal constraint: it excludes rules with
    named exceptions ("everyone, except these people"). But "a universal rule protects
    every human being" does not follow: "every being that has been conscious has the
    right to life" is universal in form and leaves out the embryo (countermodel). Form
    alone does not choose the criterion; the criterion is Phase2AdHoc.F1's question. The
    form is an equivocation with no bridge (Proofs/Core/Equivocation.lean). -/
theorem U1_universal_form_does_not_fix_the_criterion :
    Not (forall (Being : Type) (HumanBeing Criterion RightToLife : Being -> Prop) (x : Being),
      (forall y, Criterion y -> RightToLife y) -> HumanBeing x -> RightToLife x) :=
  fun h => Core.Equivocation.equivocation_invalid
    (fun B S1 S2 Q x h1 principle => h B S1 S2 Q x principle h1)

/-- U2 (INCONSISTENT) The internal critique, strongest form: whoever accepts ICCPR 6.1
    as written ("every human being has the inherent right to life") and phase 1 (the
    fetus is a living human being: Phase1Errors.P1) cannot also hold that the fetus has
    no right to life. -/
theorem U2_every_human_being_vs_no_right_for_the_fetus
    (HumanBeing RightToLife : Being -> Prop) (fetus : Being)
    (iccpr6 : forall x, HumanBeing x -> RightToLife x)
    (phaseOne : HumanBeing fetus)
    (claim : Not (RightToLife fetus)) :
    False :=
  claim (iccpr6 fetus phaseOne)

/-- U3 (CONSISTENT, model) The escape: read "human being" in those texts as "BORN
    human being", leaning on UDHR art. 1 ("born free and equal"). With that reading
    there is no contradiction. -/
structure BornReading (Being : Type) where
  fetus : Being
  Born : Being -> Prop
  RightToLife : Being -> Prop
  reading : forall x, RightToLife x <-> Born x
  fetusUnborn : Not (Born fetus)
  fetusNoRight : Not (RightToLife fetus)

def U3_born_reading_model : BornReading Unit where
  fetus := ()
  Born := fun _ => False
  RightToLife := fun _ => False
  reading := fun _ => Iff.rfl
  fetusUnborn := fun h => h
  fetusNoRight := fun h => h

/-- U4 (INCONSISTENT) But the same texts call the right and the dignity INHERENT: they
    belong to the being by what it is, not by where it is. With "a being at least as
    developed as one that has the right has it too", a preterm baby born at 30 weeks
    (has the right) and a fetus of 32 weeks still in the womb contradict the born
    reading. With that added premise, the documents' own word contradicts the escape
    of U3 (same structure as Phase2Gradualism.G2). -/
theorem U4_inherent_vs_born_reading
    (RightToLife Born : Being -> Prop) (AtLeastAsDeveloped : Being -> Being -> Prop)
    (preterm30w fetus32w : Being)
    (inherent : forall x y, AtLeastAsDeveloped y x -> RightToLife x -> RightToLife y)
    (bornReading : forall x, RightToLife x <-> Born x)
    (pretermBorn : Born preterm30w) (fetusUnborn : Not (Born fetus32w))
    (moreDeveloped : AtLeastAsDeveloped fetus32w preterm30w) :
    False :=
  fetusUnborn ((bornReading fetus32w).mp
    (inherent preterm30w fetus32w moreDeveloped ((bornReading preterm30w).mpr pretermBorn)))

/-- U5 (CONSISTENT is still possible) The limit of the internal critique: U4 refutes
    the BIRTH reading, not every reading. Whoever reads "human being" in those texts
    as "being that has been conscious" makes the right depend on an intrinsic property
    (no U4 contradiction) - but then uses "human being" in a non-biological sense, the
    move of NotYetHuman.N3, and slides into the equivocation N5 if they also use it in
    the biological sense. So the critique leaves them two exits, both with a price:
    redefine "human being" against biology, or give up the texts' literal reading. -/
theorem U5_conscious_reading_has_no_birth_problem
    (RightToLife HasBeenConscious : Being -> Prop) (preterm30w : Being)
    (reading : forall x, RightToLife x <-> HasBeenConscious x)
    (wasConscious : HasBeenConscious preterm30w) :
    RightToLife preterm30w :=
  (reading preterm30w).mpr wasConscious

end Phase2UniversalRights
