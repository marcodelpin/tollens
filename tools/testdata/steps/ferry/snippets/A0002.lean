/-
  A0002 - The bridge
  Verdict: VALID (with the span); INVALID (without it)
-/
namespace Ferry

/-- A0002 (INVALID) Without the span. -/
theorem T2_no_span : Not (forall Span Open : Prop, Open) :=
  fun h => h True False

end Ferry
