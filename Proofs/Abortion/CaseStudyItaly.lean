/-
  APPENDIX - a case study of ONE legal system. NOT part of the argument.
  Lean 4, core only.

  The argument (phases 1 and 2) rests on facts and declared moral premises only: a
  law can change by crossing a border, a fact cannot. This file only checks whether
  one legal system is CONSISTENT with itself, as an example of how to test any of
  them against Phase2Equality.EQ1.

  Sources (checked 2026-12-06):
  - Legge 22 maggio 1978 n. 194, art. 1: the State "tutela la vita umana dal suo
    inizio"; abortion "non e' mezzo per il controllo delle nascite".
  - Corte costituzionale, sent. 27/1975: no equivalence between the life and health of
    the mother, "che e' gia' persona", and the protection of the embryo, "che persona
    deve ancora diventare".
  - Codice civile art. 2054 (presumed fault of the driver, escaped by proving every
    possible precaution; Cass. ord. 4130/2017): see Phase2Thomson.CL2.
-/

namespace CaseStudyItaly

/-- H2 (VALID) Italian law takes the other premise: Corte cost. 27/1975 weighs the
    mother's health ABOVE the embryo's protection (no equivalence), and law 194
    protects human life "dal suo inizio" without equal weight. With weights, protection
    and permission are consistent AND the protection is real: a serious danger to the
    mother's health outweighs it, a trivial reason does not (194: abortion is "not a
    means of birth control"). So law 194 is NOT inconsistent in the sense of
    Phase2Equality.EQ1: it never proclaims EQUAL protection. Weighting does not
    contradict EQ4 (a right to life for every human being says nothing about priority
    when rights conflict); it contradicts only an EQUAL-right text (Laws.T1). The
    Court's words "persona deve ancora diventare" have the EQ3 form (acting on Person,
    not on equality). -/
theorem H2_weighted_protection_is_real_and_consistent
    (PermissibleAtStake : Nat -> Prop) (embryoWeight healthWeight trivialWeight : Nat)
    (rule : forall w, PermissibleAtStake w <-> embryoWeight < w)
    (heavier : embryoWeight < healthWeight)
    (lighter : trivialWeight <= embryoWeight) :
    PermissibleAtStake healthWeight /\ Not (PermissibleAtStake trivialWeight) := by
  refine And.intro ((rule healthWeight).mpr heavier) ?_
  intro h
  have := (rule trivialWeight).mp h
  omega

/- ============ inheritance ============
   Sources (checked 2026-12-06): c.c. art. 1 co. 2 - "i diritti che la legge riconosce a
   favore del concepito sono subordinati all'evento della nascita"; art. 462 co. 1 - "sono
   capaci di succedere tutti coloro che sono nati o concepiti al tempo dell'apertura della
   successione"; art. 462 co. 3 - by WILL, also the children not yet conceived of a person
   living at the testator's death. -/

/-- IN1 (INVALID) "The law lets it inherit, so the law recognises it as a human being
    with rights." Countermodel from the same article: a child NOT YET CONCEIVED can
    receive by will (art. 462 co. 3), and it is not a being at all. Capacity to receive
    is a reservation of property for a future birth, not a recognition of status. -/
theorem IN1_can_inherit_does_not_imply_status :
    Not (forall (Subject : Type) (CanReceive IsAHumanBeing : Subject -> Prop) (s : Subject),
      CanReceive s -> IsAHumanBeing s) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial

/-- IN2 (VALID) No contradiction inside this law: the conceived child's rights are
    CONDITIONAL on birth (art. 1 co. 2). If the pregnancy ends before birth the
    condition fails and so does the right: abortion and inheritance never collide. -/
theorem IN2_conditional_rights_never_collide
    (Born InheritsNow : Prop)
    (art1 : InheritsNow -> Born)
    (aborted : Not Born) :
    Not InheritsNow :=
  fun h => aborted (art1 h)

end CaseStudyItaly
