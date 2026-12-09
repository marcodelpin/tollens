/-
  NEGATIVE CONTROL for A0126 - the position of the Avvocatura generale dello Stato, reconstructed: the ban is required for every person capable of deciding

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise weakened, or a
  claim that a model declared above refutes. Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

theorem state_position_twin {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (ReservedToPerson BanRequired : P -> Prop)
    -- reserved [Avvocatura's premise] the execution of the decision to end one's life must stay with the person alone, for every person capable of deciding (242/2019, Ritenuto in fatto, par. 2, F0156)
    (reserved : forall p, Capable p -> ReservedToPerson p)
    -- rethink [Avvocatura's premise] [interpretive premise] a reconstruction, not a sentence of the ruling: what must stay with the person alone may not be done with the help of others, so the ban on aid is required; the ruling reports the Avvocatura's conclusion as the ban being intrinsically reasonable (242/2019, Ritenuto in fatto, par. 2, F0156)
    (rethink : forall p, ReservedToPerson p -> BanRequired p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> BanRequired p := by
  intro p _ _ _ hc
  exact rethink p (reserved p hc)

-- CONTROL A0126.1 state_position: "rethink" weakened to a premise that says nothing (True)
theorem state_position_control {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (ReservedToPerson BanRequired : P -> Prop)
    (reserved : forall p, Capable p -> ReservedToPerson p)
    (rethink : forall p, ReservedToPerson p -> True) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> BanRequired p := by
  intro p _ _ _ hc
  exact rethink p (reserved p hc)

end Rulings.Cappato
