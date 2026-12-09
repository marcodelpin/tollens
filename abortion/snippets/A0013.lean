/-
  A0013 (was C8) - Bodily autonomy (Thomson), rape case
  Verdict: CONSISTENT

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0013.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Thomson

variable {Act : Type}

-- TR1_rape_case (VALID). One line per hypothesis, what it means:
--   noConsentNoResponsibility [moral premise]: without consent to the act there is no responsibility for the dependence
--   thomson [moral premise]: Thomson's principle: withdrawing support is permissible when one is not responsible for the dependence
--   rape [fact]: the woman did not consent to the act (rape)
--   withdraws [fact]: the abortion withdraws support
/-- TR1 (VALID) Rape: no consent to the act, hence no responsibility for the
    dependence. With Thomson's principle, disconnecting is permissible. This is the
    case most pro-life authors concede (Abortion.repairedPositionModel). -/
theorem TR1_rape_case
    (ConsentedToTheAct ResponsibleForDependence Withdraws Permissible : Act -> Prop) (a : Act)
    (noConsentNoResponsibility : forall b, Not (ConsentedToTheAct b) -> Not (ResponsibleForDependence b))
    (thomson : forall b, Withdraws b -> Not (ResponsibleForDependence b) -> Permissible b)
    (rape : Not (ConsentedToTheAct a)) (withdraws : Withdraws a) :
    Permissible a :=
  thomson a withdraws (noConsentNoResponsibility a rape)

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

-- KS3_thomson_accepts_the_kidney_verdict (MODEL). One line per field, what it means:
--   noKillingInnocents [moral premise]: killing an innocent is never permissible
--   thomson [moral premise]: ending the use of one's own body is permissible if it does not kill an innocent
--   reclaimKills [fact]: taking the kidney back kills an innocent
--   disconnectEndsUse [fact]: disconnecting ends the use of one's own body
--   disconnectLetsDieRatherThanKills [moral premise]: disconnecting lets die rather than kills (Thomson's classification, contested)
--   reclaimForbidden [moral premise]: taking the kidney back is not permissible
--   disconnectAllowed [moral premise]: disconnecting is permissible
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

end Phase2Thomson

namespace Phase2Rights

variable {Act : Type}

-- V4_second_exception_covers_rape_case (VALID). One line per hypothesis, what it means:
--   secondException [moral premise]: whoever never took on the situation may withdraw their own bodily support
--   rape [fact]: the woman never took on the situation (rape)
--   withdraws [fact]: the abortion only withdraws her own support
/-- V4 (VALID) Option (b) spelled out: a norm with a SECOND exception - who never
    voluntarily took on the situation (not even by an accepted risk) may withdraw
    their own bodily support. It covers the violinist, and by the same words the
    abortion after RAPE that only withdraws support (Thomson.KL2): permissible
    there, hence possibly a right in that case (DR1 no longer blocks it). Abortion
    after consensual sex stays excluded (Thomson.CR1: the risk was accepted). -/
theorem V4_second_exception_covers_rape_case
    (NeverTookItOn MerelyWithdrawsOwnSupport Permissible : Act -> Prop) (abortionAfterRape : Act)
    (secondException : forall b, NeverTookItOn b -> MerelyWithdrawsOwnSupport b -> Permissible b)
    (rape : NeverTookItOn abortionAfterRape)
    (withdraws : MerelyWithdrawsOwnSupport abortionAfterRape) :
    Permissible abortionAfterRape :=
  secondException abortionAfterRape rape withdraws

end Phase2Rights

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Thomson.TR1_rape_case
#print axioms Phase2Thomson.KS3_thomson_accepts_the_kidney_verdict
#print axioms Phase2Rights.V4_second_exception_covers_rape_case
