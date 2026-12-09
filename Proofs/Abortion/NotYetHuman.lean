import Proofs.Core.Equivocation
import Proofs.Abortion.Definitions

/-
  PHASE 1 - "it is not homicide because, at that stage, it does not yet have the
  properties of a complete human being".
  Lean 4, core only.

  `P` stands for whatever property is meant (consciousness, reasoning, viability,
  a formed brain...). The analysis does not depend on which one.
-/

namespace NotYetHuman

variable {Being Act : Type}

/- Homicide is the definition of Definitions.lean (`Definitions.Homicide`): the killing of a
   human being, here with a human being = a living human organism (`HumanOrganism`). -/
open Definitions (Homicide)

/-- N1 (VALID) Under the biological definition, lacking `P` changes nothing: it is
    homicide. Lean reports `lacksP` as UNUSED: the property plays no role in the
    definition. -/
theorem N1_lacking_P_is_irrelevant
    (Kills : Act -> Prop) (HumanOrganism P : Being -> Prop) (victim : Act -> Being) (a : Act)
    (kills : Kills a) (organism : HumanOrganism (victim a))
    (lacksP : Not (P (victim a))) :
    Homicide Kills HumanOrganism victim a :=
  And.intro kills organism

/-- N2 (INCONSISTENT) "Lacking P, it is not homicide" + the biological definition +
    the facts (it kills a human organism lacking P). -/
theorem N2_claim_vs_biological_definition
    (Kills : Act -> Prop) (HumanOrganism P : Being -> Prop) (victim : Act -> Being) (a : Act)
    (claim : forall b, Kills b -> Not (P (victim b)) -> Not (Homicide Kills HumanOrganism victim b))
    (kills : Kills a) (organism : HumanOrganism (victim a)) (lacksP : Not (P (victim a))) :
    False :=
  claim a kills lacksP (And.intro kills organism)

/-- N3 (VALID) The claim DOES follow under another definition, "a human being = a
    human organism WITH property P". So the opponent is not making a logical error:
    the difference is the definition, and P is chosen for its moral weight. The
    value judgement is inside the definition, which is what this theorem shows. -/
theorem N3_claim_follows_from_a_P_definition
    (Kills : Act -> Prop) (HumanOrganism P : Being -> Prop) (victim : Act -> Being) (a : Act)
    (lacksP : Not (P (victim a))) :
    Not (Homicide Kills (fun x => HumanOrganism x /\ P x) victim a) :=
  fun h => lacksP h.2.2

/-- N4 (INCONSISTENT) Read as a BIOLOGICAL claim ("not yet of the human species"),
    it contradicts two premises: the individual is the same throughout (the
    sameness premise) and an organism does not change species during its life. -/
theorem N4_not_yet_human_as_biology
    (Species : Type) (human : Species) (speciesAt : Being -> Nat -> Species)
    (individual : Being) (early late : Nat)
    (speciesFixed : forall x t s, speciesAt x t = speciesAt x s)
    (notYet : Not (speciesAt individual early = human))
    (laterHuman : speciesAt individual late = human) :
    False :=
  notYet ((speciesFixed individual early late).trans laterHuman)

/-- N5 (INVALID) Equivocation, mirror of Abortion.A6: "it is not yet a complete human
    being (lacks P), so it is not a human being (organism), so it is not homicide".
    Countermodel: an organism lacking P. -/
theorem N5_equivocation_invalid :
    Not (forall (Being : Type) (HumanOrganism P : Being -> Prop) (x : Being),
      Not (P x) -> Not (HumanOrganism x)) :=
  Core.Equivocation.senses_independent

/-- N6 (INCONSISTENT) "Complete" proves too much: a child also lacks properties of
    the complete adult (`P` = e.g. full rational capacity, or sexual maturity). With
    "lacking P, it is not homicide", killing a child would not be homicide either. -/
theorem N6_complete_proves_too_much
    (Kills : Act -> Prop) (HumanOrganism P : Being -> Prop) (victim : Act -> Being)
    (killingAChild : Act)
    (claim : forall b, Kills b -> Not (P (victim b)) -> Not (Homicide Kills HumanOrganism victim b))
    (kills : Kills killingAChild) (childLacksP : Not (P (victim killingAChild)))
    (childKillingIsHomicide : Homicide Kills HumanOrganism victim killingAChild) :
    False :=
  claim killingAChild kills childLacksP childKillingIsHomicide

end NotYetHuman
