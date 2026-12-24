/-
  A0001 - The toll
  Verdict: INVALID (from the custom alone); VALID (with the bridge premise)
-/
namespace Ferry

/-- A0001 (INVALID) From the custom to the duty. -/
theorem T1_custom_countermodel : Not (forall Custom Duty : Prop, Custom -> Duty) :=
  fun h => h True False trivial

-- T1_other_way (INVALID): the theorem states that the inference does NOT hold.
/-- The other way round. -/
theorem T1_other_way : Not (forall Custom Duty : Prop, Duty -> Custom) :=
  fun h => h False True trivial

/-- A0001 (VALID) With the bridge premise. -/
theorem T1_with_bridge (Custom Daily Duty : Prop)
    -- [fact] the toll is a custom (page 12, F0001)
    (custom : Custom)
    (daily : Daily)
    (bridge : Custom -> Daily -> Duty) : Duty := bridge custom daily

/-- A0001 (VALID) The conclusion is among the premises. -/
theorem T1_restated (Custom Duty : Prop) (custom : Custom) (again :  Duty) :
    Duty := again

/-- A0001 (VALID) It lists no premise that a step could add. -/
theorem T1_unlisted (Duty : Prop) (duty : Duty) : Duty := duty

end Ferry
