/-
  A0126 - the position of the Avvocatura generale dello Stato: the ban is required in every case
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
    (Ritenuto in fatto, par. 2): the freedom to end one's life must be ensured "usque ad vitae
    supremum exitum", so the execution of the decision stays with the person alone, to keep a
    change of mind possible to the last instant; then the ban on aid is required in every case,
    the four conditions included. -/
theorem state_position {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (ReservedToPerson BanRequired : P -> Prop)
    -- reserved [Avvocatura's premise] the execution of the decision to end one's life must stay with the person alone, for every person capable of deciding (242/2019, Ritenuto in fatto, par. 2, F0156)
    (reserved : forall p, Capable p -> ReservedToPerson p)
    -- rethink [Avvocatura's premise] what must stay with the person alone may not be done with the help of others: the ban is required (242/2019, Ritenuto in fatto, par. 2, F0156)
    (rethink : forall p, ReservedToPerson p -> BanRequired p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> BanRequired p := by
  intro p _ _ _ hc
  exact rethink p (reserved p hc)

end Rulings.Cappato

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Rulings.Cappato.state_position
