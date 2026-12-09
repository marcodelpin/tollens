import Proofs.Core.Indiscernibles

/-
  Classic arguments - Plato's Euthyphro (10a-11b) and the Euthyphro dilemma.

  A0068: Socrates' question, "whether the pious or holy is beloved by the gods because it is
  holy, or holy because it is beloved of the gods" (Euthyphro 10a, tr. Jowett). (a) Socrates'
  own argument (10a-11b): if "holy" and "dear to the gods" were the SAME property, then, since
  the holy is loved because it is holy and the god-loved is not loved because it is god-loved,
  the claims are INCONSISTENT; with the two properties only COEXTENSIVE they are CONSISTENT, so
  the argument needs Euthyphro's definition read as an identity. (b) The modern dilemma (IEP
  "Divine Command Theory", Sec. 3): either the good is good because God wills it, or God wills
  it because it is good by a standard independent of God; the first horn makes morality
  arbitrary, the second makes it independent of God. Given that the two horns are exhaustive,
  the dilemma is VALID; the step from the first horn to arbitrariness is VALID with the premise
  that the will could have chosen otherwise.
  A0069: the "third way" reply (Adams 1987, Alston 1990, as reported in IEP, Sec. 4): goodness is
  grounded in God's NATURE, not in his will nor in a standard independent of him, and God's
  will follows his nature. With the nature necessary, the reply is CONSISTENT with neither cost:
  it is the premise that denies exhaustiveness. The objection that the dilemma returns for the
  nature (IEP, Sec. 4.c) is VALID once the nature could have been otherwise; necessity of the
  nature is the decisive premise.

  Neutral reading: a verdict says what follows from which premises. It does not say whether
  goodness depends on God, whether God's nature is necessary, or who is right.

  Prior formalization (calibration): Lean 4, M. Brantner, "formal-logos", files
  TruthCore/Ethics/EuthyphroDilemma.lean and TruthCore/Results/Ethics/Euthyphro/Solution.lean:
  the coverage claim of the dilemma holds only with excluded middle, distinctness of goodness
  from God and his nature, and a "dependence only through approval" premise
  (`hornsCoverFromDistinctness`); with goodness identical to God's nature neither consequence
  horn holds (`neitherHornFromIdentity`, finite models); and a contingent nature lets goodness
  vary (`contingentNature`). A0069 reaches the same verdicts from an independent and coarser
  encoding: the ground of goodness is one of three labels, not a constitutive dependence
  relation, so formal-logos's distinction between the literal and the consequence readings of
  the horns is reported in the notes, not proved. No formalization of Socrates' 10a-11b
  argument was found.
-/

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

/-! ### A0069 - The third way: goodness grounded in God's nature

  Same vocabulary as A0068. `nature w x`: x accords with God's nature, as it is in world w.
  The reply: goodness is what accords with God's nature, God wills what accords with his
  nature, and his nature is the same in every world. -/

/-- A0069 (VALID) With goodness following the nature, and the nature the same in every world (`nature_necessary`), an act that does not accord with the nature in one
    world (`c` is cruelty) is good in no world: the first cost does not arise. -/
theorem nature_not_arbitrary {W X : Type} (good nature : W -> X -> Prop) (c : X) (w0 : W)
    (good_is_nature : forall w x, good w x <-> nature w x)
    (nature_necessary : forall w v x, nature w x <-> nature v x)
    (c_against_nature : Not (nature w0 c)) : Not (exists w, good w c) := by
  intro h
  cases h with
  | intro w hw => exact c_against_nature ((nature_necessary w w0 c).1 ((good_is_nature w c).1 hw))

/-- A0069 (CONSISTENT) The third way without exhaustiveness. Model: goodness grounded in the
    nature; two worlds, two acts (`true` kindness, `false` cruelty); the nature is the same in
    both worlds and accords with kindness only; God wills, and goodness is, what accords with
    the nature. Then: the dilemma's other premises hold (the two costs, as conditionals, hold
    vacuously), will and good coincide in every world, the nature is necessary, cruelty is good
    in no world (not arbitrary), and goodness is not independent of God; exhaustiveness fails
    and so does the dilemma's conclusion. -/
theorem third_way_consistent :
    let ground := Ground.nature
    let nature := fun (_ : Bool) (x : Bool) => x = true
    let willed := nature
    let good := nature
    let arbitrary := exists w, good w false
    let independent := ground = Ground.external
    (ground = Ground.will -> arbitrary) /\ (ground = Ground.external -> independent) /\
    (forall w x, willed w x <-> good w x) /\
    (forall w v x, nature w x <-> nature v x) /\
    Not (ground = Ground.will \/ ground = Ground.external) /\
    Not (arbitrary \/ independent) := by
  refine And.intro (fun h => Ground.noConfusion h) (And.intro id (And.intro ?_ (And.intro ?_ ?_)))
  case refine_1 => exact fun _ _ => Iff.intro id id
  case refine_2 => exact fun _ _ _ => Iff.intro id id
  case refine_3 =>
    refine And.intro ?_ ?_
    case refine_1 =>
      intro h
      cases h with
      | inl h1 => exact Ground.noConfusion h1
      | inr h2 => exact Ground.noConfusion h2
    case refine_2 =>
      intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | intro w hw => exact Bool.noConfusion hw
      | inr h2 => exact Ground.noConfusion h2

/-- A0069 (VALID) The dilemma relocated (IEP, Sec. 4.c: "is not arbitrariness still present?"):
    if God's nature could have been otherwise, so that in some world it accords with cruelty
    (`nature_could_differ`), then with goodness following the nature cruelty is good in some
    world. The decisive premise is the denial of `nature_necessary` in `nature_not_arbitrary`. -/
theorem relocated_arbitrariness {W X : Type} (good nature : W -> X -> Prop) (c : X)
    (good_is_nature : forall w x, good w x <-> nature w x)
    (nature_could_differ : exists w, nature w c) : exists w, good w c := by
  cases nature_could_differ with
  | intro w hw => exact Exists.intro w ((good_is_nature w c).2 hw)

end Classics.Euthyphro
