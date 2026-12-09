/-
  A0119 - voluntary active euthanasia under the premises of the abortion domain
  Verdict: VALID (the ban on killing an innocent person forbids it); VALID (the value-of-a-future premise forbids it, with M2); VALID (the request premise permits it); INCONSISTENT (the ban with the permission); CONSISTENT (the value-of-a-future premise with the permission)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/Abortion.lean and Proofs/EndOfLife/EndOfLife.lean of the
  repository (same statements, same proofs). The end-of-life theorems are proved by APPLYING
  the abortion theorems to the euthanasia act.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean end-of-life/snippets/A0119.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Abortion

section Arguments

variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)

-- A1_substance (VALID), abortion domain. One line per hypothesis, what it means:
--   P1 [moral premise]: every human organism is a person
--   P2 [fact]: the one killed is a human organism
--   P3 [moral premise]: the one killed is innocent
--   P4 [fact]: the act kills
--   P5 [moral premise]: killing an innocent person is never permissible
/-- A1 Substance view (VALID). -/
theorem A1_substance
    (HumanOrganism Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop)
    (P1 : forall x, HumanOrganism x -> Person x)
    (P2 : HumanOrganism (victim abortion))
    (P3 : Innocent (victim abortion))
    (P4 : Kills abortion)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a)) :
    Not (Permissible abortion) :=
  P5 abortion P4 (P1 _ P2) P3

-- A2_future_like_ours (VALID), abortion domain (Marquis 1989, F0154). One line per hypothesis:
--   M1 [moral premise]: killing a being with a valuable future is not permissible
--   M2 [moral premise]: the one killed has a valuable future
--   M3 [fact]: the act kills
/-- A2 Future like ours, Marquis 1989 (VALID). -/
theorem A2_future_like_ours
    (HasValuableFuture : Being -> Prop) (Kills Permissible : Act -> Prop)
    (M1 : forall a, Kills a -> HasValuableFuture (victim a) -> Not (Permissible a))
    (M2 : HasValuableFuture (victim abortion))
    (M3 : Kills abortion) :
    Not (Permissible abortion) :=
  M1 abortion M3 M2

-- C1_rape_exception_inconsistent (INCONSISTENT), abortion domain. One line per hypothesis:
--   P5 [moral premise]: killing an innocent person is never permissible
--   hP [moral premise]: the one killed is a person
--   hI [moral premise]: the one killed is innocent
--   hK [fact]: the act kills
--   exception [moral premise]: the act is permissible
/-- C1 Absolute ban + an exception it does not allow: INCONSISTENT. -/
theorem C1_rape_exception_inconsistent
    (Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop) (rapeCase : Act)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (hP : Person (victim rapeCase)) (hI : Innocent (victim rapeCase)) (hK : Kills rapeCase)
    (exception : Permissible rapeCase) :
    False :=
  P5 rapeCase hK hP hI exception

end Arguments

end Abortion

namespace EndOfLife

/-- The acts of the models (two from the abortion domain, four from end of life). -/
inductive Case where
  | abortionWithdrawal
  | feticide
  | treatmentWithdrawal
  | sedation
  | vae
  | assistedSuicide
  deriving DecidableEq

section General

variable {Being Act : Type}

-- EL1_vae_ban_from_substance (VALID). One line per hypothesis, what it means:
--   P1 [moral premise]: every human organism is a person (the universal premise of A1; agreement that this patient is a person does not establish it)
--   P2 [fact]: the patient is a human organism
--   P3 [moral premise]: the patient is innocent (has done nothing that forfeits protection)
--   P4 [fact]: euthanasia kills the patient
--   P5 [moral premise]: killing an innocent person is never permissible (premise P5 of A1)
/-- A0119 (VALID) P5 applied to voluntary active euthanasia, by `Abortion.A1_substance`. -/
theorem EL1_vae_ban_from_substance (victim : Act -> Being) (vae : Act)
    (HumanOrganism Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop)
    (P1 : forall x, HumanOrganism x -> Person x)
    (P2 : HumanOrganism (victim vae))
    (P3 : Innocent (victim vae))
    (P4 : Kills vae)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a)) :
    Not (Permissible vae) :=
  Abortion.A1_substance victim vae HumanOrganism Person Innocent Kills Permissible P1 P2 P3 P4 P5

-- EL1_vae_ban_from_future (VALID). One line per hypothesis, what it means:
--   M1 [moral premise]: killing a being with a valuable future is not permissible (Marquis 1989, F0154)
--   M2 [moral premise]: the patient's future is valuable (the premise the other side denies)
--   M3 [fact]: euthanasia kills the patient
/-- A0119 (VALID) M1 applied to voluntary active euthanasia, by `Abortion.A2_future_like_ours`. -/
theorem EL1_vae_ban_from_future (victim : Act -> Being) (vae : Act)
    (HasValuableFuture : Being -> Prop) (Kills Permissible : Act -> Prop)
    (M1 : forall a, Kills a -> HasValuableFuture (victim a) -> Not (Permissible a))
    (M2 : HasValuableFuture (victim vae))
    (M3 : Kills vae) :
    Not (Permissible vae) :=
  Abortion.A2_future_like_ours victim vae HasValuableFuture Kills Permissible M1 M2 M3

-- EL1_vae_permitted_by_request (VALID). One line per hypothesis, what it means:
--   request [moral premise]: a killing at the request of the one killed, whose future is not a good to them, is permissible (SEP "Voluntary Euthanasia", F0155)
--   kills [fact]: euthanasia kills the patient
--   requested [fact]: the patient requests it
--   noGoodFuture [moral premise]: the patient's future is not a good to them (a hypothesis of this proof, not a premise every defender of honoring a request holds)
/-- A0119 (VALID) The other side: the request premise (restated: see the library). -/
theorem EL1_vae_permitted_by_request (victim : Act -> Being) (vae : Act)
    (HasValuableFuture : Being -> Prop) (Kills Requested Permissible : Act -> Prop)
    (request : forall a, Kills a -> Requested a -> Not (HasValuableFuture (victim a)) ->
      Permissible a)
    (kills : Kills vae) (requested : Requested vae)
    (noGoodFuture : Not (HasValuableFuture (victim vae))) :
    Permissible vae :=
  request vae kills requested noGoodFuture

-- EL1_ban_vs_permission_inconsistent (INCONSISTENT). One line per hypothesis, what it means:
--   P5 [moral premise]: killing an innocent person is never permissible
--   hP [moral premise]: the patient is a person
--   hI [moral premise]: the patient is innocent
--   hK [fact]: euthanasia kills the patient
--   permitted [moral premise]: voluntary euthanasia is permissible
/-- A0119 (INCONSISTENT) P5 with the permission, by `Abortion.C1_rape_exception_inconsistent`. -/
theorem EL1_ban_vs_permission_inconsistent (victim : Act -> Being) (vae : Act)
    (Person Innocent : Being -> Prop) (Kills Permissible : Act -> Prop)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (hP : Person (victim vae)) (hI : Innocent (victim vae)) (hK : Kills vae)
    (permitted : Permissible vae) :
    False :=
  Abortion.C1_rape_exception_inconsistent victim Person Innocent Kills Permissible vae P5 hP hI hK
    permitted

end General

-- EL1_future_account_model (CONSISTENT): M1, the request premise, a requested killing, and the
-- killing permitted, in a model where the patient's future is not a good to them.
/-- A0119 (CONSISTENT) M1 with the request premise and a permitted euthanasia. -/
theorem EL1_future_account_model :
    let HasValuableFuture := fun (_ : Case) => False
    let Kills := fun (c : Case) => c = Case.vae
    let Requested := fun (c : Case) => c = Case.vae
    let Permissible := fun (c : Case) => c = Case.vae
    (forall a, Kills a -> HasValuableFuture a -> Not (Permissible a)) /\
    (forall a, Kills a -> Requested a -> Not (HasValuableFuture a) -> Permissible a) /\
    Kills Case.vae /\ Requested Case.vae /\ Permissible Case.vae := by
  dsimp only
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  all_goals first | (intro a; cases a <;> decide) | decide

end EndOfLife

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Abortion.A1_substance
#print axioms Abortion.A2_future_like_ours
#print axioms Abortion.C1_rape_exception_inconsistent
#print axioms EndOfLife.EL1_vae_ban_from_substance
#print axioms EndOfLife.EL1_vae_ban_from_future
#print axioms EndOfLife.EL1_vae_permitted_by_request
#print axioms EndOfLife.EL1_ban_vs_permission_inconsistent
#print axioms EndOfLife.EL1_future_account_model
