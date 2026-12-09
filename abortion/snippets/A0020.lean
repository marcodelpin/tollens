/-
  A0020 (was L7) - Double effect (death never intended as a means)
  Verdict: CONDITIONAL: no model of double effect is given; DE1 shows only that it contradicts the
  added life-saving permission (necessary to save a life => permissible) on the craniotomy case

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Abortion/*.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, one comment line says what it means.
  Check: `lean abortion/snippets/A0020.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound.
-/

namespace Phase2Additional

variable {Act Being : Type}

-- DE1_double_effect_vs_DR8_on_craniotomy (INCONSISTENT). One line per hypothesis, what it means:
--   doubleEffect [moral premise]: a death intended as a means is never permissible
--   dr8Exception [moral premise]: killing necessary to save a life is permissible (the life-saving permission added to DR8)
--   means [fact]: in a craniotomy the death is intended as a means
--   necessary [fact]: the craniotomy is necessary to save the mother's life
/-- DE1 (INCONSISTENT) Double effect (Catholic tradition, Foot 1967): a death INTENDED
    as a means is never permitted; a death foreseen as a side effect may be. Removing a
    cancerous uterus (the fetus dies as a side effect) passes; a craniotomy to save the
    mother (the death is the means) does not. DR8 alone ("killing an
    innocent only if necessary to save a life") only prohibits; the added life-saving
    permission (`dr8Exception`: necessary to save a life => permissible), which the
    qualified-norm position adopts, PERMITS the craniotomy: the two norms contradict on that case. The qualified-norm position is less strict than double effect. -/
theorem DE1_double_effect_vs_DR8_on_craniotomy
    (IntendedAsMeans NecessaryToSaveALife Permissible : Act -> Prop) (craniotomy : Act)
    (doubleEffect : forall a, IntendedAsMeans a -> Not (Permissible a))
    (dr8Exception : forall a, NecessaryToSaveALife a -> Permissible a)
    (means : IntendedAsMeans craniotomy) (necessary : NecessaryToSaveALife craniotomy) :
    False :=
  doubleEffect craniotomy means (dr8Exception craniotomy necessary)

end Phase2Additional

-- Axioms used by the declarations above (expected: none, or propext / Quot.sound):
#print axioms Phase2Additional.DE1_double_effect_vs_DR8_on_craniotomy
