/-
  PHASE 2 - what arbitrariness proves, and what it does not.
  Lean 4, core only.

  Claims examined:
   (a) a criterion with an arbitrary boundary is a position of convenience, not a
       logical one;
   (b) that an act goes unpunished, or suits me, does not make it morally right
       (theft).
-/

namespace Phase2Arbitrariness

/- ============ what arbitrariness DOES prove ============ -/

/-- Q1 (VALID) An unjustified criterion gives no support: if the conclusion rests on
    the criterion alone and the criterion is not justified, the conclusion is
    UNSUPPORTED. This is the sound core of claim (a). -/
theorem Q1_an_unjustified_criterion_supports_nothing
    (ConclusionSupported CriterionJustified : Prop)
    (onlyRoute : ConclusionSupported -> CriterionJustified)
    (arbitrary : Not CriterionJustified) :
    Not ConclusionSupported :=
  fun h => arbitrary (onlyRoute h)

/- ============ what arbitrariness does NOT prove ============ -/

/-- Q2 (INVALID) "Unsupported, so false." A conclusion with no support can still be
    true: what follows is "not shown", never "shown false". -/
theorem Q2_unsupported_is_not_false :
    Not (forall (Conclusion Supported : Prop), Not Supported -> Not Conclusion) := by
  intro h
  exact h True False (fun x => x) trivial

/-- Q3 (VALID) Arbitrariness bites only NEAR the line. Every threshold in a
    reasonable range [a, ...] gives the same verdict for a case well before `a`.
    E.g. if every developed-capacity criterion puts its line after day 14, a 3-day
    embryo falls on the same side of all of them: for clear cases the vague line
    changes nothing (as "adult at 18" is arbitrary, yet a 5-year-old is clearly not
    an adult). So arbitrariness weakens a criterion's BORDERLINE verdicts, and the
    real question stays the choice of criterion (Phase2Criteria M2 vs M5). -/
theorem Q3_clear_cases_do_not_depend_on_the_threshold
    (maturity : Nat -> Nat) (grows : forall t, maturity t = t)
    (a theta t : Nat) (reasonable : a <= theta) (early : t < a) :
    Not (theta <= maturity t) := by
  rw [grows]
  omega

/-- Q4 (INVALID) "The proponent holds it because it suits them, so it is false":
    the motive of whoever holds a claim does not decide its truth (as Abortion.E1).
    Calling a position "of convenience" describes the holder, not the argument. -/
theorem Q4_motive_does_not_decide_truth :
    Not (forall (Claim ConvenientForWhoHoldsIt : Prop), ConvenientForWhoHoldsIt -> Not Claim) := by
  intro h
  exact h True True trivial trivial

/- ============ claim (b): unpunished, or convenient, is not right ============ -/

/-- Q5 (INVALID) "It goes unpunished, so it is morally permissible." -/
theorem Q5_unpunished_is_not_permissible :
    Not (forall (Act : Type) (Unpunished Permissible : Act -> Prop) (a : Act),
      Unpunished a -> Permissible a) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial

/-- Q6 (INCONSISTENT) The principle "what suits me and goes unpunished is permissible"
    + an unpunished theft that suits the thief + "theft is wrong". Argument
    (b), proved. -/
theorem Q6_convenience_principle_and_theft
    (Act : Type) (SuitsMe Unpunished Permissible : Act -> Prop) (theft : Act)
    (principle : forall a, SuitsMe a -> Unpunished a -> Permissible a)
    (suits : SuitsMe theft) (unpunished : Unpunished theft)
    (wrong : Not (Permissible theft)) :
    False :=
  wrong (principle theft suits unpunished)

/- ============ (c) does crossing a border change right and wrong? ============ -/

/-- Q7 (INCONSISTENT) "An act is wrong exactly when the law forbids it" + "whether an
    act is wrong does not change at a border" + two countries, one forbidding theft and
    one allowing it. Example: theft stays wrong even where
    a law called it good. -/
theorem Q7_law_defines_wrong_vs_one_morality
    (Country : Type) (TheftIsWrong : Prop) (LawForbidsTheft : Country -> Prop)
    (here there : Country)
    (lawDefinesWrong : forall c, TheftIsWrong <-> LawForbidsTheft c)
    (forbiddenHere : LawForbidsTheft here) (allowedThere : Not (LawForbidsTheft there)) :
    False :=
  allowedThere ((lawDefinesWrong there).mp ((lawDefinesWrong here).mpr forbiddenHere))

/-- Q8 (CONSISTENT, model) Relativism escapes Q7 by letting wrongness depend on the
    country: theft wrong here, not wrong there. So "theft is wrong whatever the law
    says" needs the premise that morality does NOT change at a border; logic alone
    cannot force it. -/
structure Relativism (Country : Type) where
  here : Country
  there : Country
  TheftIsWrongIn : Country -> Prop
  LawForbidsTheft : Country -> Prop
  lawDefinesWrong : forall c, TheftIsWrongIn c <-> LawForbidsTheft c
  forbiddenHere : LawForbidsTheft here
  allowedThere : Not (LawForbidsTheft there)

def Q8_relativism_model : Relativism Bool where
  here := true
  there := false
  TheftIsWrongIn := fun c => c = true
  LawForbidsTheft := fun c => c = true
  lawDefinesWrong := fun _ => Iff.rfl
  forbiddenHere := rfl
  allowedThere := by intro h; cases h

/-- Q9 (INCONSISTENT) Relativism's price: slavery was legal in some places and times,
    so it was not wrong THERE; together with "slavery was wrong everywhere" it
    contradicts. Whoever grounds a "right" in what a law allows must accept that. -/
theorem Q9_relativism_and_slavery
    (Place : Type) (SlaveryWrongIn LawAllowsSlavery : Place -> Prop) (there : Place)
    (relativism : forall p, LawAllowsSlavery p -> Not (SlaveryWrongIn p))
    (allowedThere : LawAllowsSlavery there)
    (wrongEverywhere : forall p, SlaveryWrongIn p) :
    False :=
  relativism there allowedThere (wrongEverywhere there)

end Phase2Arbitrariness
