/-
  A0126 - the position of the Avvocatura generale dello Stato, reconstructed: the ban is required for every person capable of deciding
  Verdict: VALID

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Rulings/Cappato.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE, nor that it is a faithful reading of the ruling: every premise is
  declared, its comment says what it means and where it is taken from (F0156 sentenza
  n. 242/2019, F0157 ordinanza n. 207/2018, F0158 art. 580 c.p., F0159 law n. 219/2017).
  Check: `lean rulings/snippets/A0126.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Rulings.Cappato

/-- A0126 (VALID) The position of the Avvocatura generale dello Stato, as 242/2019 reports it
    (Ritenuto in fatto, par. 2): the incrimination of aid is "intrinsecamente ragionevole",
    because the freedom to end one's life must be ensured "usque ad vitae supremum exitum", so
    that the execution of the decision stays with the person alone and a change of mind remains
    possible to the last instant. Formalized, as a reconstruction: for every person capable of
    deciding, and so for a person in the four conditions, the ban on aid is required. The ruling
    reports the conclusion as the ban being reasonable; reading it as the ban being required, and
    the step from the execution reserved to the person to that requirement (`rethink`), are this
    formalization's, not sentences of the ruling. -/
theorem state_position {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (ReservedToPerson BanRequired : P -> Prop)
    -- reserved [Avvocatura's premise] the execution of the decision to end one's life must stay with the person alone, for every person capable of deciding (242/2019, Ritenuto in fatto, par. 2, F0156)
    (reserved : forall p, Capable p -> ReservedToPerson p)
    -- rethink [Avvocatura's premise] [interpretive premise] a reconstruction, not a sentence of the ruling: what must stay with the person alone may not be done with the help of others, so the ban on aid is required; the ruling reports the Avvocatura's conclusion as the ban being intrinsically reasonable (242/2019, Ritenuto in fatto, par. 2, F0156)
    (rethink : forall p, ReservedToPerson p -> BanRequired p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> BanRequired p := by
  intro p _ _ _ hc
  exact rethink p (reserved p hc)

end Rulings.Cappato

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Rulings.Cappato.state_position
