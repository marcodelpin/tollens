/-
  A0068 (was K41) - Plato, Euthyphro 10a-11b: Socrates' argument and the Euthyphro dilemma
  Verdict: INCONSISTENT: the holy loved because holy, the god-loved not loved because god-loved, and holy IDENTICAL to god-loved (Socrates, 10d-11a); CONSISTENT with the two only coextensive; VALID: the dilemma (arbitrary or independent of God), given that will and independent standard are exhaustive; VALID: the will horn gives arbitrariness, given that the will could have chosen otherwise
  Reading: a verdict says what follows from which premises; it does not say which premises to accept, or who is right.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Euthyphro.lean of the repository (same statements, same proofs);
  the shared definitions they use are inlined from Proofs/Core/Indiscernibles.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0068.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Core.Indiscernibles

/-- `a` and `b` are indiscernible with respect to the qualities `qual q`, `q : Q`. -/
def Indiscernible {Q A : Type} (qual : Q -> A -> Prop) (a b : A) : Prop :=
  forall q, qual q a <-> qual q b

/-- Indiscernibility is reflexive. -/
theorem indiscernible_refl {Q A : Type} (qual : Q -> A -> Prop) (a : A) :
    Indiscernible qual a a :=
  fun _ => Iff.intro id id

/-- The indiscernibility of identicals: the same thing has the same qualities, for every
    family. -/
theorem identicals_indiscernible {Q A : Type} (qual : Q -> A -> Prop) {a b : A} (h : a = b) :
    Indiscernible qual a b := by
  rw [h]
  exact indiscernible_refl qual b

end Core.Indiscernibles

namespace Classics.Euthyphro

/-! ### A0068 - Socrates' argument and the dilemma

  Part (a), Socrates. `P`: properties ("holy", "dear to the gods" are two names);
  `loved_because p`: the gods love what they love BECAUSE it has p. A "because" context is
  not closed under coextension: two different properties can be true of the same things.
  Socrates' step is the indiscernibility of identicals (Proofs/Core/Indiscernibles.lean): what
  is true of a property is true of anything identical to it.
  Part (b), the dilemma. `Ground`: what makes the good good. `will`: God's will or command;
  `external`: a standard independent of God; `nature`: God's nature (A0069). -/

/-- A0068 (INCONSISTENT) Socrates (10d-11a): the holy is loved because it is holy (Euthyphro
    agrees, 10d); what is dear to the gods is not loved because it is dear to them, but dear
    because loved (10e); and Euthyphro's definition, read as an identity: the holy IS what is
    dear to the gods (9e). "If that which is holy is the same with that which is dear to God
    ... then that which is dear to God would have been loved as being dear to God" (11a). -/
theorem socrates_identity_inconsistent {P : Type} (loved_because : P -> Prop) (holy god_loved : P)
    (loved_because_holy : loved_because holy)
    (not_loved_because_god_loved : Not (loved_because god_loved))
    (definition_identity : holy = god_loved) : False :=
  not_loved_because_god_loved
    ((Core.Indiscernibles.identicals_indiscernible (fun (_ : Unit) (p : P) => loved_because p)
      definition_identity ()).mp loved_because_holy)

/-- A0068 (CONSISTENT) With the definition read only as COEXTENSION (the same things are holy
    and dear to the gods), the three claims hold together. Model: two properties, `true` the
    holy and `false` the god-loved, both true of every act (one act); the gods love because of
    the first only. Socrates' conclusion is that god-loved is an "attribute" (pathos) of the
    holy and not its essence (11a): the argument refutes the identity, not the coextension. -/
theorem socrates_coextension_consistent :
    let has := fun (_ : Bool) (_ : Unit) => True
    let loved_because := fun (p : Bool) => p = true
    (forall x, has true x <-> has false x) /\ loved_because true /\ Not (loved_because false) :=
  And.intro (fun _ => Iff.intro id id) (And.intro rfl Bool.noConfusion)

/-- What grounds goodness: God's will, a standard independent of God, or God's nature. -/
inductive Ground where
  | will
  | external
  | nature

/-- A0068 (VALID) The dilemma as a constructive dilemma: if goodness is grounded in God's will
    or in an independent standard (`exhaustive`), the first makes it arbitrary (`cost_will`),
    the second makes it independent of God (`cost_external`); so it is arbitrary or
    independent of God. -/
theorem euthyphro_dilemma_valid (ground : Ground) (arbitrary independent : Prop)
    (exhaustive : ground = Ground.will \/ ground = Ground.external)
    (cost_will : ground = Ground.will -> arbitrary)
    (cost_external : ground = Ground.external -> independent) :
    arbitrary \/ independent := by
  cases exhaustive with
  | inl h => exact Or.inl (cost_will h)
  | inr h => exact Or.inr (cost_external h)

/-- A0068 (VALID) The first cost. `W`: possible worlds, `X`: acts, `willed w x`: God wills or
    commands x in w, `good w x`: x is good in w. If goodness is whatever God wills in every
    world (`good_is_willed`) and God could have willed an act `c` (`could_will`, for example
    cruelty), then `c` is good in some world. IEP, Sec. 3: "if God commanded that we inflict
    suffering on others for fun, then doing so would be morally right"; Ockham, as reported
    there, accepts the consequence (theft and adultery would be obligatory if commanded). -/
theorem will_horn_arbitrary {W X : Type} (willed good : W -> X -> Prop) (c : X)
    (good_is_willed : forall w x, good w x <-> willed w x)
    (could_will : exists w, willed w c) : exists w, good w c := by
  cases could_will with
  | intro w hw => exact Exists.intro w ((good_is_willed w c).2 hw)

end Classics.Euthyphro

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Euthyphro.socrates_identity_inconsistent
#print axioms Classics.Euthyphro.socrates_coextension_consistent
#print axioms Classics.Euthyphro.euthyphro_dilemma_valid
#print axioms Classics.Euthyphro.will_horn_arbitrary
