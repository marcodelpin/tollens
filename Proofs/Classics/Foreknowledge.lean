import Proofs.Core.Modal

/-
  Classic arguments - divine foreknowledge and free will: Erasmus and Luther (1524-1525),
  Boethius, Ockham.

  A0066 (the argument): "God foreknows that I will do A; what God knows is necessarily true; so I
  necessarily do A; so I am not free". Read with the necessity over the conditional (the
  "necessity of the consequence", Box (knew -> does)) the step to "necessarily I do A" is
  INVALID: a two-world countermodel in S5 (Core `consequence_not_consequent`). It is VALID with
  the necessity on the consequent (knew -> Box does), or with a premise that makes God's
  foreknowledge itself necessary: the Principle of the Necessity of the Past ("fixity of the
  past", SEP "Foreknowledge and Free Will", Sec. 1, premise 2) or the immutability of God's
  knowledge (Luther, De servo arbitrio, Part I, Sect. X-XI), with the Transfer of Necessity
  Principle (axiom K of Core). With the Principle of Alternate Possibilities the conclusion
  "not free" then follows (SEP premises 7-10).
  A0067 (the replies): foreknowledge, infallibility and the ability to do otherwise are
  CONSISTENT together (model: in the world where the act is not done, God foreknows that
  instead; Erasmus, "Quid si mutasset? Non fuisset falsa Dei praescientia"); in every such model
  God's foreknowledge is not necessary, and fixity together with infallible foreknowledge and
  the ability to do otherwise is INCONSISTENT. Boethius's "conditioned" necessity is the
  necessity of the consequence; Ockham denies that the necessity of the past covers God's past
  beliefs.

  Mapping the authors to premises is an interpretation, reported with its sources: Erasmus
  accepts the scholastic distinction ("recipiunt necessitatem consequentiae, consequentis
  necessitatem rejiciunt", De libero arbitrio, Opera omnia IX, col. 1231); Luther calls it "a
  mere nothing" and asserts the immutability of God's will and knowledge, from which "if God
  foreknew that Judas would be a traitor, Judas necessarily became a traitor" (De servo arbitrio,
  tr. Cole 1823, Part I Sect. XI and Part IV Sect. XVIII). Luther's "necessity of immutability,
  not of compulsion" keeps willing action and gives up the ability to do otherwise; it is not a
  further formal premise here.

  Neutral reading: a verdict says what follows from which premises. It does not say whether
  God's knowledge is fixed, whether freedom requires alternatives, or who is right.

  Prior formalization (calibration): Lean 4, SituationistAI "philosophy", file
  lean/Philosophy/REL/REL_05.lean ("Foreknowledge Without Fatalism"): the fatalist argument is
  valid under a fatalist premise that holds God's knowledge fixed across the agent's open
  alternatives (Proposition 3.1), and with the agent's ability and two options that premise is
  false (Corollary 3.3). K39's `fixity_valid` and K40's `fixity_inconsistent_with_alternatives`
  reach the same two verdicts from an independent encoding (worlds and accessibility of Core,
  premises as hypotheses, not `axiom` declarations). REL_05 does not state the scope fallacy.
-/

namespace Classics.Foreknowledge

/-! ### A0066 - The argument from foreknowledge

  `W`: possible worlds; `R w v`: v is possible from w (what can still be otherwise, at the time
  of the act). `knew w`: God foreknew that I would do A (in world w). `does w`: I do A. `free w`:
  I do A freely. Necessity is `Box R` (Proofs/Core/Modal.lean). Infallibility, "it is not
  possible that God believes p and p is false" (SEP, Sec. 1), is `Box R (knew -> does)`: the
  necessity of the consequence. -/

open Core.Modal (MProp Box Dia box_k consequence_not_consequent)

/-- A0066 (INVALID) From infallibility read as the necessity of the consequence, and from God's
    foreknowledge, "necessarily I do A" does NOT follow, even in S5 (every world sees every
    world). Countermodel (Core `consequence_not_consequent`): two worlds; at `true` I do A and
    God foreknew it; at `false` I do not, and God did not foreknow it. Erasmus, De libero
    arbitrio (Opera omnia IX, col. 1231): "What if Judas had changed his will? God's
    foreknowledge would not have been false, since He would have foreknown exactly that". -/
theorem consequence_reading_invalid :
    Not (forall (knew does : MProp Bool) (w : Bool),
      Box (fun (_ _ : Bool) => True) (fun v => knew v -> does v) w -> knew w ->
        Box (fun (_ _ : Bool) => True) does w) :=
  consequence_not_consequent

/-- A0066 (VALID) With the necessity on the consequent ("if God foreknew it, then necessarily I
    do A") the step is modus ponens. This is the reading the scholastics, as Erasmus reports
    them, reject ("consequentis necessitatem rejiciunt"). -/
theorem consequent_reading_valid {W : Type} (R : W -> W -> Prop) (knew does : MProp W) (w : W)
    (foreknowledge : knew w)
    (necessity_of_consequent : knew w -> Box R does w) : Box R does w :=
  necessity_of_consequent foreknowledge

/-- A0066 (VALID) Luther's route: God's knowledge is "eternal and immutable, for it is part of
    his nature", so it is itself necessary (`immutable_knowledge`); with infallibility as the
    necessity of the consequence, axiom K (the Transfer of Necessity Principle, SEP premise 5)
    gives "necessarily I do A". -/
theorem immutability_valid {W : Type} (R : W -> W -> Prop) (knew does : MProp W) (w : W)
    (immutable_knowledge : Box R knew w)
    (infallible : Box R (fun v => knew v -> does v) w) : Box R does w :=
  box_k R knew does w infallible immutable_knowledge

/-- A0066 (VALID) The SEP's Basic Argument, steps 1-6: God foreknew (1); what is past is now
    necessary (2, the Principle of the Necessity of the Past, applied to God's past belief:
    `fixity`); so it is now necessary that God foreknew (3); infallibility (4); transfer of
    necessity (5, axiom K); so it is now necessary that I do A (6). -/
theorem fixity_valid {W : Type} (R : W -> W -> Prop) (knew does : MProp W) (w : W)
    (foreknowledge : knew w)
    (fixity : knew w -> Box R knew w)
    (infallible : Box R (fun v => knew v -> does v) w) : Box R does w :=
  immutability_valid R knew does w (fixity foreknowledge) infallible

/-- A0066 (VALID) The whole Basic Argument, steps 1-10: with the Principle of Alternate
    Possibilities (9: acting freely requires that not doing A be possible, `pap`), I do not
    do A freely. Every premise is used. -/
theorem theological_fatalism_valid {W : Type} (R : W -> W -> Prop) (knew does free : MProp W)
    (w : W)
    (foreknowledge : knew w)
    (fixity : knew w -> Box R knew w)
    (infallible : Box R (fun v => knew v -> does v) w)
    (pap : free w -> Dia R (fun v => Not (does v)) w) : Not (free w) := by
  intro hfree
  have hnec : Box R does w := fixity_valid R knew does w foreknowledge fixity infallible
  cases pap hfree with
  | intro v hv => exact hv.2 (hnec v hv.1)

/-! ### A0067 - The replies: Boethius, Ockham, Erasmus

  Same vocabulary as A0066. The replies keep foreknowledge and infallibility and deny that God's
  foreknowledge is itself necessary: Boethius's "conditioned" necessity is the necessity of the
  consequence; Ockham restricts the necessity of the past ("accidental necessity") so that it
  does not cover God's past beliefs about the future (SEP, Sec. 1 and 3.1); Erasmus's Judas
  could have changed his will, and God would have foreknown that. -/

open Core.Modal (MProp Box Dia UniversalFrame consequence_not_consequent)

/-- A0067 (INVALID) Boethius, Consolation V, prose 6: "if you know that someone is walking, he
    must necessarily be walking" (the "conditioned" necessity) does not carry "that other
    simple necessity". In modal terms: "necessarily (if known, then walking)" and "known" do
    not give "necessarily walking"; same countermodel as A0066. -/
theorem boethius_conditioned_not_simple :
    Not (forall (known walking : MProp Bool) (w : Bool),
      Box (fun (_ _ : Bool) => True) (fun v => known v -> walking v) w -> known w ->
        Box (fun (_ _ : Bool) => True) walking w) :=
  consequence_not_consequent

/-- A0067 (CONSISTENT) Foreknowledge, infallibility, omniscience and the ability to do otherwise
    hold together. Model: two worlds, each possible from each (S5); I do A only at `true`, and
    God foreknows exactly what I do in each world. At `true`: God foreknew, I do A, the
    conditional "if God foreknew, I do A" is necessary, God foreknows whatever I do in every
    world, and not doing A is possible. -/
theorem foreknowledge_and_alternatives_consistent :
    let R := fun (_ _ : Bool) => True
    let knew := fun (v : Bool) => v = true
    let does := fun (v : Bool) => v = true
    UniversalFrame R /\ knew true /\ does true /\
    Box R (fun v => knew v -> does v) true /\
    (forall v, does v -> knew v) /\
    Dia R (fun v => Not (does v)) true :=
  And.intro (fun _ _ => trivial)
    (And.intro rfl
      (And.intro rfl
        (And.intro (fun _ _ h => h)
          (And.intro (fun _ h => h)
            (Exists.intro false (And.intro trivial Bool.noConfusion))))))

/-- A0067 (CONSISTENT, the cost) In that model God's foreknowledge is NOT itself necessary: at
    `false`, where I do not do A, God did not foreknow it. This is the premise Ockham denies
    (the necessity of the past does not cover God's past beliefs about the future) and the one
    Luther asserts (God's knowledge is immutable). -/
theorem foreknowledge_not_necessary_in_model :
    let R := fun (_ _ : Bool) => True
    let knew := fun (v : Bool) => v = true
    knew true /\ Not (Box R knew true) :=
  And.intro rfl (fun h => Bool.noConfusion (h false trivial))

/-- A0067 (INCONSISTENT) Fixity of God's past belief, infallibility, foreknowledge and the
    ability not to do A cannot all hold: one of them must go. The incompatibilist answers
    drop the ability (Luther) or infallible foreknowledge; Ockham and Erasmus keep both and
    drop fixity for God's beliefs; Boethius drops "God foreknew" as a fact located in the past
    (SEP, Sec. 2.3). -/
theorem fixity_inconsistent_with_alternatives {W : Type} (R : W -> W -> Prop)
    (knew does : MProp W) (w : W)
    (foreknowledge : knew w)
    (fixity : knew w -> Box R knew w)
    (infallible : Box R (fun v => knew v -> does v) w)
    (can_do_otherwise : Dia R (fun v => Not (does v)) w) : False := by
  cases can_do_otherwise with
  | intro v hv => exact hv.2 (infallible v hv.1 (fixity foreknowledge v hv.1))

end Classics.Foreknowledge
