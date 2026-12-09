/-
  NEGATIVE CONTROL for A0013 (was C8) - Bodily autonomy (Thomson), rape case

  Part 1 (before the first "-- CONTROL" marker): the "twin" theorems, each with ALL
  its premises and a generic automatic proof. They must compile: they show the
  generic tactic is strong enough.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed,
  same generic proof. Each one MUST FAIL to compile. Run: `bash verify.sh`.
  (An invalid inference: the control is its positive form. A model: the control adds
  a premise the model violates.)
-/

namespace Phase2Thomson

variable {Act : Type}

/-- KS3 Thomson's reply, shown CONSISTENT by a model: she can ACCEPT the kidney
    verdict and still allow disconnecting the violinist. The difference she draws:
    the kidney is now part of the other's body, and taking it back invades THEIR body
    and kills; disconnecting ends an ONGOING use of MY body and, on her reading, lets
    the other die rather than kills. So KS1 does not refute her by itself: it moves
    the question back to Thomson.KL - does this act kill, or end a use of my body? -/
structure KidneyAndViolinist (Act : Type) where
  reclaimKidney : Act
  disconnect : Act
  KillsAnInnocent : Act -> Prop
  EndsUseOfOwnBody : Act -> Prop
  Permissible : Act -> Prop
  noKillingInnocents : forall a, KillsAnInnocent a -> Not (Permissible a)
  thomson : forall a, EndsUseOfOwnBody a -> Not (KillsAnInnocent a) -> Permissible a
  reclaimKills : KillsAnInnocent reclaimKidney
  disconnectEndsUse : EndsUseOfOwnBody disconnect
  disconnectLetsDieRatherThanKills : Not (KillsAnInnocent disconnect)
  reclaimForbidden : Not (Permissible reclaimKidney)
  disconnectAllowed : Permissible disconnect

/-- The model: `true` = take the kidney back, `false` = disconnect. -/
def KS3_thomson_accepts_the_kidney_verdict : KidneyAndViolinist Bool where
  reclaimKidney := true
  disconnect := false
  KillsAnInnocent := fun a => a = true
  EndsUseOfOwnBody := fun a => a = false
  Permissible := fun a => a = false
  noKillingInnocents := by
    intro a h1 h2
    cases a with
    | false => cases h1
    | true => cases h2
  thomson := by
    intro a h1 _
    exact h1
  reclaimKills := rfl
  disconnectEndsUse := rfl
  disconnectLetsDieRatherThanKills := by intro h; cases h
  reclaimForbidden := by intro h; cases h
  disconnectAllowed := rfl

theorem TR1_rape_case_twin
    (ConsentedToTheAct ResponsibleForDependence Withdraws Permissible : Act -> Prop)
    (a : Act)
    (noConsentNoResponsibility : forall b, Not (ConsentedToTheAct b) -> Not (ResponsibleForDependence b))
    (thomson : forall b, Withdraws b -> Not (ResponsibleForDependence b) -> Permissible b)
    (rape : Not (ConsentedToTheAct a))
    (withdraws : Withdraws a) :
    Permissible a := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Thomson

namespace Phase2Rights

variable {Act : Type}

theorem V4_second_exception_covers_rape_case_twin
    (NeverTookItOn MerelyWithdrawsOwnSupport Permissible : Act -> Prop)
    (abortionAfterRape : Act)
    (secondException : forall b, NeverTookItOn b -> MerelyWithdrawsOwnSupport b -> Permissible b)
    (rape : NeverTookItOn abortionAfterRape)
    (withdraws : MerelyWithdrawsOwnSupport abortionAfterRape) :
    Permissible abortionAfterRape := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Rights

namespace Phase2Thomson

variable {Act : Type}

-- CONTROL C8.1 TR1_rape_case: drop premise "thomson"
theorem TR1_rape_case_control
    (ConsentedToTheAct ResponsibleForDependence Withdraws Permissible : Act -> Prop)
    (a : Act)
    (noConsentNoResponsibility : forall b, Not (ConsentedToTheAct b) -> Not (ResponsibleForDependence b))
    (rape : Not (ConsentedToTheAct a))
    (withdraws : Withdraws a) :
    Permissible a := by
  first | assumption | trivial | grind | simp_all | omega

-- CONTROL C8.2 KS3_thomson_accepts_the_kidney_verdict: add a premise the model violates (disconnectKills)
structure KidneyAndViolinistPlus (Act : Type) extends KidneyAndViolinist Act where
  disconnectKills : KillsAnInnocent disconnect

def KS3_thomson_accepts_the_kidney_verdict_control : KidneyAndViolinistPlus Bool :=
  { KS3_thomson_accepts_the_kidney_verdict with disconnectKills := by first | assumption | trivial | simp }

end Phase2Thomson

namespace Phase2Rights

variable {Act : Type}

-- CONTROL C8.3 V4_second_exception_covers_rape_case: drop premise "secondException"
theorem V4_second_exception_covers_rape_case_control
    (NeverTookItOn MerelyWithdrawsOwnSupport Permissible : Act -> Prop)
    (abortionAfterRape : Act)
    (rape : NeverTookItOn abortionAfterRape)
    (withdraws : MerelyWithdrawsOwnSupport abortionAfterRape) :
    Permissible abortionAfterRape := by
  first | assumption | trivial | grind | simp_all | omega

end Phase2Rights
