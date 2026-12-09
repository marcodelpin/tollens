import Proofs.Core.Equivocation

/-
  Abortion arguments, for and against: a formal catalogue.
  Lean 4, core only (no Mathlib).

  Every entry carries ONE machine-checked verdict:

  VALID         a proof term exists: IF the premises are true, the conclusion is true.
                Whether the premises ARE true is a moral or empirical question
                that Lean cannot decide. Two valid arguments with opposite
                conclusions disagree in their premises, never in their logic.
  INVALID       a countermodel exists: all premises true, conclusion false.
                Proved as `Not (forall ...)` by exhibiting that model.
  INCONSISTENT  a set of claims that some people hold together implies False:
                at least one of them has to go.

  Lean knows nothing about what "Person" or "Permissible" mean. Every property
  they have must be written down as a premise, and that is the point: hidden
  premises become visible.

  Simplifications: moral claims are all-or-nothing (no degrees, no weighing of
  competing reasons); "prima facie" qualifications are dropped and noted.
-/

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

/- ===================================================================
   PART A - arguments AGAINST abortion
   =================================================================== -/

/-- A1 Substance view (VALID). Contested premise: P1, that membership of the
    human species is what makes a being a person. -/
theorem A1_substance
    (HumanOrganism Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop)
    (P1 : forall x, HumanOrganism x -> Person x)
    (P2 : HumanOrganism (victim abortion))
    (P3 : Innocent (victim abortion))
    (P4 : Kills abortion)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a)) :
    Not (Permissible abortion) :=
  P5 abortion P4 (P1 _ P2) P3

/-- A2 Future like ours, Marquis 1989 (VALID). Killing is wrong because it takes
    away a valuable future; the fetus has one. Marquis says "prima facie seriously
    wrong": the qualifier is dropped here. Contested premise: M1 (what makes
    killing wrong) and whether M2 applies to an embryo. -/
theorem A2_future_like_ours
    (HasValuableFuture : Being -> Prop) (Kills Permissible : Act -> Prop)
    (M1 : forall a, Kills a -> HasValuableFuture (victim a) -> Not (Permissible a))
    (M2 : HasValuableFuture (victim abortion))
    (M3 : Kills abortion) :
    Not (Permissible abortion) :=
  M1 abortion M3 M2

/-- A3 Potentiality (VALID as written). Note that it needs P2 itself: the general
    rule "a potential X has the rights of an actual X" fails elsewhere (a potential
    president does not command the army), so it cannot be used to support P2. -/
theorem A3_potentiality
    (PotentialPerson : Being -> Prop) (Kills Permissible : Act -> Prop)
    (P1 : PotentialPerson (victim abortion))
    (P2 : forall a, Kills a -> PotentialPerson (victim a) -> Not (Permissible a))
    (P3 : Kills abortion) :
    Not (Permissible abortion) :=
  P2 abortion P3 P1

/-- A5 Precaution (VALID). If it has not been established that the being is NOT a
    person, killing it is not permissible. Contested premise: R1 (how much
    uncertainty forbids an act) and R2 (whether the question is open). -/
theorem A5_precaution
    (EstablishedNonPerson : Being -> Prop) (Kills Permissible : Act -> Prop)
    (R1 : forall a, Kills a -> Not (EstablishedNonPerson (victim a)) -> Not (Permissible a))
    (R2 : Not (EstablishedNonPerson (victim abortion)))
    (R3 : Kills abortion) :
    Not (Permissible abortion) :=
  R1 abortion R3 R2

/-- A6b "Abortion is murder" read as a LEGAL claim. Murder is by definition an
    UNLAWFUL killing of a person, so where abortion is lawful it is not murder
    (VALID). The claim that survives is a different one: "it should be treated as
    murder", a moral and political claim. -/
theorem A6b_murder_is_a_legal_category
    (Person : Being -> Prop) (Kills Lawful Murder : Act -> Prop)
    (definition : forall a, Murder a -> Kills a /\ Person (victim a) /\ Not (Lawful a))
    (lawful : Lawful abortion) :
    Not (Murder abortion) :=
  fun hm => (definition _ hm).2.2 lawful

/-- A9 Responsibility (VALID). Whoever knowingly caused another being's dependence
    on their body may not withdraw that support. Contested premise: R2, whether
    consenting to sex is consenting to that dependence; R2 plainly FAILS in rape,
    which is why this argument and the rape exception go together (see C1). -/
theorem A9_responsibility
    (WithdrawsBodilySupport ResponsibleForDependence Permissible : Act -> Prop)
    (R1 : forall a, WithdrawsBodilySupport a -> ResponsibleForDependence a -> Not (Permissible a))
    (R2 : ResponsibleForDependence abortion)
    (R3 : WithdrawsBodilySupport abortion) :
    Not (Permissible abortion) :=
  R1 abortion R3 R2

/- ===================================================================
   PART B - arguments FOR the permissibility of abortion
   =================================================================== -/

/-- B1 Personhood criteria, Warren 1973 (VALID). A person must be capable of
    reasoning (Warren lists five traits; one stands for them here). Contested
    premise: Q1, and see B1b for what it also implies. -/
theorem B1_personhood_criteria
    (Person Rational : Being -> Prop) (Consent Permissible : Act -> Prop)
    (Q1 : forall x, Person x -> Rational x)
    (Q2 : Not (Rational (victim abortion)))
    (Q3 : forall a, Not (Person (victim a)) -> Consent a -> Permissible a)
    (Q4 : Consent abortion) :
    Permissible abortion :=
  Q3 abortion (fun hp => Q2 (Q1 _ hp)) Q4

/-- B2 Bodily autonomy, Thomson 1971, "the violinist" (VALID). It GRANTS that the
    fetus is a person (T1) and Lean reports T1 as unused: for this argument
    personhood does not matter. Contested premise: T2, see C5. -/
theorem B2_thomson
    (Person : Being -> Prop) (WithdrawsBodilySupport Consent Permissible : Act -> Prop)
    (T1 : Person (victim abortion))
    (T2 : forall a, WithdrawsBodilySupport a -> Consent a -> Permissible a)
    (T3 : WithdrawsBodilySupport abortion)
    (T4 : Consent abortion) :
    Permissible abortion :=
  T2 abortion T3 T4

/-- B3 Parity with organ donation (VALID). No one can be legally required to give
    bodily support (an organ, blood) even to save a life, including a parent for
    a child. Continuing a pregnancy is bodily support. Contested: whether
    pregnancy is a special case (A9 says it is). -/
theorem B3_organ_donation_parity
    (BodilySupport LegallyRequired : Act -> Prop) (continuePregnancy : Act)
    (NoDuty : forall s, BodilySupport s -> Not (LegallyRequired s))
    (P : BodilySupport continuePregnancy) :
    Not (LegallyRequired continuePregnancy) :=
  NoDuty continuePregnancy P

/-- B5 Harm reduction (VALID). Its conclusion is about LEGALITY, not morality:
    a ban that increases harm (unsafe abortions) should not be enacted.
    H2 is an empirical premise. Using this conclusion as a MORAL one is B6. -/
theorem B5_harm_reduction
    (BanIncreasesHarm ShouldBeLegal : Act -> Prop)
    (H1 : forall a, BanIncreasesHarm a -> ShouldBeLegal a)
    (H2 : BanIncreasesHarm abortion) :
    ShouldBeLegal abortion :=
  H1 abortion H2

/- ===================================================================
   PART C - positions that are INCONSISTENT as commonly held
   =================================================================== -/

/-- C1 (against-side) Absolute ban on killing innocent persons + personhood from
    conception + an exception for pregnancy from rape: INCONSISTENT.
    A consistent repair exists: see `RapeExceptionPosition` below. -/
theorem C1_rape_exception_inconsistent
    (Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop) (rapeCase : Act)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (hP : Person (victim rapeCase)) (hI : Innocent (victim rapeCase)) (hK : Kills rapeCase)
    (exception : Permissible rapeCase) :
    False :=
  P5 rapeCase hK hP hI exception

/-- A8 (against-side) "If your mother had aborted you, you would not exist."
    The principle it needs, "an act that prevents a valued existence is wrong",
    condemns contraception too: holding it together with "contraception is
    permissible" is INCONSISTENT. -/
theorem A8_your_mother_proves_too_much
    (PreventsAValuedExistence Permissible : Act -> Prop) (contraception : Act)
    (G : forall a, PreventsAValuedExistence a -> Not (Permissible a))
    (hC : PreventsAValuedExistence contraception)
    (hCP : Permissible contraception) :
    False :=
  G contraception hC hCP

/-- B1b (for-side) Warren's criterion Q1 + "newborns cannot reason" + "a newborn is
    a person": INCONSISTENT. Q1 also denies personhood to newborns, a consequence
    some philosophers accept (Giubilini and Minerva 2012) and most people reject. -/
theorem B1b_newborn_inconsistent
    (Person Rational : Being -> Prop) (newborn : Being)
    (Q1 : forall x, Person x -> Rational x)
    (lacks : Not (Rational newborn))
    (newbornIsPerson : Person newborn) :
    False :=
  lacks (Q1 newborn newbornIsPerson)

/-- C2 (for-side) "The fetus is not a person" + "killing a wanted fetus in an
    assault is homicide" + "homicide requires a person as victim": INCONSISTENT.
    Repair: make the offence one against the woman, not a homicide. -/
theorem C2_fetal_homicide_inconsistent
    (Person : Being -> Prop) (Homicide : Act -> Prop) (assault : Act)
    (definition : forall a, Homicide a -> Person (victim a))
    (noPersonYet : Not (Person (victim assault)))
    (assaultIsHomicide : Homicide assault) :
    False :=
  noPersonYet (definition assault assaultIsHomicide)

/-- C3 (for-side and legal practice) Protection starts at viability + moral status
    depends only on intrinsic properties: INCONSISTENT, because viability depends
    on the hospital. Two fetuses alike in every intrinsic respect, one viable in a
    neonatal unit, one not viable where none exists. One premise has to go. -/
theorem C3_viability_vs_intrinsic_status
    (Protected Viable : Being -> Prop) (SameIntrinsic : Being -> Being -> Prop) (x y : Being)
    (intrinsic : forall u v, SameIntrinsic u v -> (Protected u <-> Protected v))
    (viability : forall u, Protected u <-> Viable u)
    (alike : SameIntrinsic x y) (vx : Viable x) (nvy : Not (Viable y)) :
    False :=
  nvy ((viability y).mp ((intrinsic x y alike).mp ((viability x).mpr vx)))

/-- C4 (against-side) Twinning, after Anscombe and Ford: "this individual began at
    fertilization" + each identical twin IS that zygote + the twins are two:
    INCONSISTENT (identity is transitive). Repairs: the individual begins around
    day 14, after twinning is no longer possible, or the zygote ceases when it
    splits. It targets "the individual begins at conception", not the claim that
    the embryo has moral worth. -/
theorem C4_twinning_inconsistent
    (zygote twinA twinB : Being)
    (sameIndividual : twinA = zygote /\ twinB = zygote)
    (twoIndividuals : Not (twinA = twinB)) :
    False :=
  twoIndividuals (sameIndividual.1.trans sameIndividual.2.symm)

/-- C5 Thomson's principle (B2/T2) and the responsibility principle (A9/R1) cannot
    both hold where the woman consented and is responsible: INCONSISTENT.
    This is where the debate between B2 and A9 actually lives. -/
theorem C5_autonomy_vs_responsibility
    (WithdrawsBodilySupport Consent ResponsibleForDependence Permissible : Act -> Prop)
    (T2 : forall a, WithdrawsBodilySupport a -> Consent a -> Permissible a)
    (R1 : forall a, WithdrawsBodilySupport a -> ResponsibleForDependence a -> Not (Permissible a))
    (hW : WithdrawsBodilySupport abortion) (hC : Consent abortion)
    (hR : ResponsibleForDependence abortion) :
    False :=
  R1 abortion hW hR (T2 abortion hW hC)

end Arguments

/- ===================================================================
   PART D - the "no line can be drawn" argument, both directions
   PersonAt n = "the being is a person at day n of development".
   =================================================================== -/

theorem personhood_descends (PersonAt : Nat -> Prop)
    (tolerance : forall n, PersonAt (n + 1) -> PersonAt n) :
    forall m n, PersonAt (n + m) -> PersonAt n := by
  intro m
  induction m with
  | zero => intro n h; exact h
  | succ k ih => intro n h; exact ih n (tolerance (n + k) h)

theorem nonpersonhood_ascends (PersonAt : Nat -> Prop)
    (tolerance : forall n, Not (PersonAt n) -> Not (PersonAt (n + 1))) :
    forall m n, Not (PersonAt n) -> Not (PersonAt (n + m)) := by
  intro m
  induction m with
  | zero => intro n h; exact h
  | succ k ih => intro n h; exact tolerance (n + k) (ih n h)

/-- A4 (against-side) Continuity (VALID): a newborn is a person, one day of
    development never makes the moral difference, so the embryo at day 0 is a
    person. -/
theorem A4_continuity (PersonAt : Nat -> Prop) (birth : Nat)
    (newborn : PersonAt birth)
    (tolerance : forall n, PersonAt (n + 1) -> PersonAt n) :
    PersonAt 0 :=
  personhood_descends PersonAt tolerance birth 0 (by rw [Nat.zero_add]; exact newborn)

/-- B4 (for-side) The mirror (VALID): a fertilized egg is not a person, one day never
    makes the difference, so a newborn is not a person either. -/
theorem B4_continuity_mirror (PersonAt : Nat -> Prop) (birth : Nat)
    (zygote : Not (PersonAt 0))
    (tolerance : forall n, Not (PersonAt n) -> Not (PersonAt (n + 1))) :
    Not (PersonAt birth) := by
  have h := nonpersonhood_ascends PersonAt tolerance birth 0 zygote
  rw [Nat.zero_add] at h
  exact h

/-- D1 Both endpoints + either tolerance premise: INCONSISTENT. Whoever thinks the
    newborn is a person and the zygote is not must reject "one day never matters"
    (a sorites, as with "heap"): the arguments A4 and B4 are valid, and both rest
    on the same tolerance premise, which cannot hold together with both endpoints. -/
theorem D1_endpoints_refute_tolerance (PersonAt : Nat -> Prop) (birth : Nat)
    (newborn : PersonAt birth) (zygote : Not (PersonAt 0))
    (tolerance : forall n, PersonAt (n + 1) -> PersonAt n) :
    False :=
  zygote (A4_continuity PersonAt birth newborn tolerance)

/- ===================================================================
   PART E - INVALID arguments (countermodels), both sides
   =================================================================== -/

/-- A6 (against-side) Equivocation: "the fetus is a human being (biology); killing
    a human being (person) is wrong; so killing the fetus is wrong". Without the
    bridge P1 of A1 it is INVALID: countermodel with a human organism that is not
    a person. -/
theorem A6_equivocation_invalid :
    Not (forall (Being : Type) (HumanOrganism Person WrongToKill : Being -> Prop) (f : Being),
      HumanOrganism f -> (forall x, Person x -> WrongToKill x) -> WrongToKill f) :=
  Core.Equivocation.equivocation_invalid

/-- A7 (against-side) Appeal to nature: "it is unnatural, so it is wrong": INVALID. -/
theorem A7_appeal_to_nature_invalid :
    Not (forall (Act : Type) (Natural Permissible : Act -> Prop) (a : Act),
      Not (Natural a) -> Not (Permissible a)) := by
  intro h
  exact h Unit (fun _ => False) (fun _ => True) () (fun hn => hn) trivial

/-- A7b ... and with the bridge "everything unnatural is wrong" it becomes valid
    but proves too much: surgery is unnatural and permissible. INCONSISTENT. -/
theorem A7b_nature_principle_proves_too_much
    (Act : Type) (Natural Permissible : Act -> Prop) (surgery : Act)
    (principle : forall a, Not (Natural a) -> Not (Permissible a))
    (unnatural : Not (Natural surgery)) (ok : Permissible surgery) :
    False :=
  principle surgery unnatural ok

/-- A10 (against-side) "It is immoral, so it must be banned": INVALID. -/
theorem A10_immoral_hence_banned_invalid :
    Not (forall (Act : Type) (Permissible ShouldBeBanned : Act -> Prop) (a : Act),
      Not (Permissible a) -> ShouldBeBanned a) := by
  intro h
  exact h Unit (fun _ => False) (fun _ => False) () (fun hp => hp)

/-- A10b ... and "the law must ban every immoral act" proves too much: lying is
    immoral and not banned. INCONSISTENT with that common view. -/
theorem A10b_ban_principle_proves_too_much
    (Act : Type) (Permissible ShouldBeBanned : Act -> Prop) (lying : Act)
    (principle : forall a, Not (Permissible a) -> ShouldBeBanned a)
    (immoral : Not (Permissible lying)) (notBanned : Not (ShouldBeBanned lying)) :
    False :=
  notBanned (principle lying immoral)

/-- B6 (for-side) "It should be legal, so it is moral": INVALID (B5 reaches
    legality only). -/
theorem B6_legal_hence_moral_invalid :
    Not (forall (Act : Type) (ShouldBeLegal Permissible : Act -> Prop) (a : Act),
      ShouldBeLegal a -> Permissible a) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial

/-- B7 (for-side) "Women abort anyway, bans do not stop it, so it is moral":
    INVALID. It can support legality (B5), not morality. -/
theorem B7_happens_anyway_invalid :
    Not (forall (Act : Type) (HappensEvenIfBanned Permissible : Act -> Prop) (a : Act),
      HappensEvenIfBanned a -> Permissible a) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial

/-- E1 (both sides) Ad hominem: "a man cannot judge abortion" or "those people are
    selfish, so their conclusion is false": INVALID. Who speaks can matter to a
    DIFFERENT question (who should decide), never to whether a conclusion follows. -/
theorem E1_ad_hominem_invalid :
    Not (forall (Speaker : Type) (Claim : Prop) (Disqualified : Speaker -> Prop) (s : Speaker),
      Disqualified s -> Not Claim) := by
  intro h
  exact h Unit True (fun _ => True) () trivial trivial

/-- E2 (both sides) Tu quoque: "you support the death penalty" or "you oppose it
    yet accept abortion", so your claim is false: INVALID. An inconsistent opponent
    can still be right on this point. -/
theorem E2_tu_quoque_invalid :
    Not (forall (Claim OpponentIsInconsistent : Prop), OpponentIsInconsistent -> Not Claim) := by
  intro h
  exact h True True trivial trivial

/- ===================================================================
   PART F - a CONSISTENT position, shown by a model
   C1 is repaired by letting the ban depend on consent to the risk (A9's idea).
   Consistency is not "no contradiction found": it is a concrete model in which
   every premise holds at once.
   =================================================================== -/

structure RapeExceptionPosition (Being Act : Type) where
  victim : Act -> Being
  Kills : Act -> Prop
  Person : Being -> Prop
  Innocent : Being -> Prop
  ConsentedToRisk : Act -> Prop
  Permissible : Act -> Prop
  ordinaryCase : Act
  rapeCase : Act
  killingRule : forall a, Kills a -> Person (victim a) -> Innocent (victim a) ->
    ConsentedToRisk a -> Not (Permissible a)
  personFromConception : forall a, Person (victim a)
  innocent : forall a, Innocent (victim a)
  kills : forall a, Kills a
  rapeNotConsented : Not (ConsentedToRisk rapeCase)
  ordinaryConsented : ConsentedToRisk ordinaryCase
  rapeCasePermissible : Permissible rapeCase
  ordinaryCaseForbidden : Not (Permissible ordinaryCase)

/-- The model: two cases (false = ordinary, true = rape); all premises hold. -/
def repairedPositionModel : RapeExceptionPosition Unit Bool where
  victim := fun _ => ()
  Kills := fun _ => True
  Person := fun _ => True
  Innocent := fun _ => True
  ConsentedToRisk := fun a => a = false
  Permissible := fun a => a = true
  ordinaryCase := false
  rapeCase := true
  killingRule := by
    intro a _ _ _ h1 h2
    cases a with
    | false => cases h2
    | true => cases h1
  personFromConception := fun _ => trivial
  innocent := fun _ => trivial
  kills := fun _ => trivial
  rapeNotConsented := by intro h; cases h
  ordinaryConsented := rfl
  rapeCasePermissible := rfl
  ordinaryCaseForbidden := by intro h; cases h

end Abortion
