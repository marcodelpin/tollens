import Proofs.Core.Equivocation

/-
  PHASE 2 - equality before the law, and the move "these humans are not persons".
  Lean 4, core only.

  Claim examined: legal does not mean moral (totalitarian regimes made
  some things legal by declaring some individuals non-persons); the law must hold for
  all and may not discriminate, else racism and other positions that are morally
  unacceptable and logically incoherent.
-/

namespace Phase2Equality

variable {Being : Type}

/-- EQ1 (INCONSISTENT) A legal order that PROCLAIMS "every human being has an equal
    right to life" and also denies it to some human beings contradicts itself. This is
    the precise sense in which discrimination is LOGICALLY incoherent: relative to an
    equality the order itself proclaims. -/
theorem EQ1_proclaimed_equality_vs_exclusion
    (HumanBeing RightToLife : Being -> Prop) (excluded : Being)
    (equality : forall x, HumanBeing x -> RightToLife x)
    (human : HumanBeing excluded) (denied : Not (RightToLife excluded)) :
    False :=
  denied (equality excluded human)

/-- EQ2 (INVALID) Without that premise, exclusion is not a contradiction: a legal order
    that never proclaims equality and excludes a class is consistent (countermodel).
    Totalitarian orders were often consistent with their own premises; what condemns
    them is the equality premise - a MORAL premise - not logic alone. -/
theorem EQ2_exclusion_alone_is_not_a_contradiction :
    Not (forall (Being : Type) (HumanBeing RightToLife : Being -> Prop) (x : Being),
      HumanBeing x -> Not (RightToLife x) -> False) := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial (fun hr => hr)

/-- EQ3 (INVALID) The gap both moves use: if equality is promised only to PERSONS,
    then whoever is declared a non-person gets no protection from it (countermodel: a
    human being, not a person, no right to life, equality for persons intact). The
    theorem is about two predicates only: any argument that acts on the definition of
    Person, not on equality, has this form, whatever CRITERION it uses. By
    Phase2AdHoc.F1 a criterion needs an independent reason for being morally relevant;
    whether a given criterion (for example a developmental one) has one is the open
    question of phase 2, and this theorem does not decide it. The form is an equivocation with no bridge, "human being" and
    "person" (Proofs/Core/Equivocation.lean). -/
theorem EQ3_equality_for_persons_protects_no_non_person :
    Not (forall (Being : Type) (HumanBeing Person RightToLife : Being -> Prop) (x : Being),
      (forall y, Person y -> RightToLife y) -> HumanBeing x -> RightToLife x) :=
  fun h => Core.Equivocation.equivocation_invalid
    (fun B S1 S2 Q x h1 principle => h B S1 S2 Q x principle h1)

/-- EQ4 (VALID) A position that closes that gap: equality promised to every
    HUMAN BEING, with phase 1 (the embryo is a living human being, Phase1Errors.P1),
    protects the embryo, and no definition of Person can take it out. -/
theorem EQ4_equality_for_every_human_being_protects_the_embryo
    (HumanBeing RightToLife : Being -> Prop) (embryo : Being)
    (equality : forall x, HumanBeing x -> RightToLife x)
    (phaseOne : HumanBeing embryo) :
    RightToLife embryo :=
  equality embryo phaseOne

end Phase2Equality
