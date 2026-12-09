import Proofs.Core.Sufficiency

/-
  Classic arguments - Turing's imitation game (1950) and Searle's room (1980).

  Not a historical exchange: Turing died in 1954, and Searle's article of 1980 is aimed at
  "strong AI" and, in its own words, at "the adequacy of the Turing test" (p. 419). The
  pairing is the SEP's ("The Turing Test", Sec. 6; "The Chinese Room Argument", Sec. 2.2).

  A0078: Turing, "Computing Machinery and Intelligence" (Mind 59, 1950, pp. 433-460) replaces
  "Can machines think?", which he believes "to be too meaningless to deserve discussion"
  (p. 442), with the imitation game: whether a machine can "play satisfactorily the part of A
  in the imitation game" (p. 442). Read as a SUFFICIENT criterion (passing the game is
  sufficient for thinking; one of the readings the SEP lists, "logically sufficient
  conditions"), it is INCONSISTENT with Searle's room (the room passes the game and the man
  does not understand Chinese; thinking in Chinese requires understanding it). Each side keeps
  a different premise: a CONSISTENT model of the criterion in which the room understands
  (Turing's "polite convention that everyone thinks", p. 446), and a CONSISTENT model of the
  room in which the criterion fails. On the defeasible or nomic reading the SEP also lists
  (sufficient for systems that are physically realizable), the criterion and the room are
  CONSISTENT. Turing's replies: to Jefferson's "argument from consciousness" ("the only way by
  which one could be sure that a machine thinks is to be the machine", p. 446), that the same
  standard makes every other mind unknowable, "the solipsist point of view": VALID; to "Lady
  Lovelace's objection" ("The Analytical Engine has no pretensions to originate anything. It
  can do whatever we know how to order it to perform", p. 450), that the same premise applied
  to a person shaped by teaching gives the same verdict ("Who can be certain that 'original
  work' that he has done was not simply the growth of the seed planted in him by teaching",
  p. 450): VALID.

  Neutral reading: a verdict says what follows from which premises. It does not say whether a
  machine thinks, whether the imitation game is a good test, or what any current program does.

  Prior formalization: no machine-checked formalization of Turing's criterion or of its clash
  with Searle's room was found (searches in classics/README.md). The closest is formal-logos (Lean 4,
  TruthCore/Alternatives/ChineseRoom.lean), whose behaviourist variant "understanding is fixed
  by behaviour" implies the program variant (`behaviourFixes_programFixes`); K51's criterion is
  a sufficiency claim on one system, not a supervenience claim on pairs.
-/

namespace Classics.Turing

open Core.Sufficiency

/-! ### A0078 - Turing's criterion, Searle's room, Jefferson and Lovelace

  `S`: systems that can take the part of A in the imitation game (machines, people, the man
  in the Chinese room). `passes x`: x plays the game satisfactorily, an average interrogator
  does no better than chance at telling it from a person. `thinks x`: x thinks (in the
  game's language). `understands x`: x understands the questions it answers. -/

/-- A0078 (INCONSISTENT) Turing's criterion against Searle's room. `criterion`: passing is
    sufficient for thinking (the "logically sufficient" reading, SEP Sec. 4.2);
    `thinking_needs_understanding`: to think in Chinese, answering Chinese questions, is to
    understand them; `room_passes`: "I have a program and I can pass the Turing test; I can
    fool native Chinese speakers" (Searle 1980, p. 419); `room_verdict`: the man does not
    understand Chinese. Together: False (Core `case_refutes_sufficient`). -/
theorem turing_room_inconsistent {S : Type} (passes thinks understands : S -> Prop) (room : S)
    (criterion : Sufficient passes thinks)
    (thinking_needs_understanding : Sufficient thinks understands)
    (room_passes : passes room) (room_verdict : Not (understands room)) : False :=
  case_refutes_sufficient room room_passes room_verdict
    (sufficient_trans criterion thinking_needs_understanding)

/-- A0078 (CONSISTENT) Turing's side: the criterion, "thinking needs understanding" and "the
    room passes" hold, and the room understands. What fails is Searle's room verdict, which
    the other minds reply denies (SEP, Sec. 4.4: "This position is close to Turing's own").
    One system, the room, that passes, thinks and understands. -/
theorem turing_model :
    let passes := fun (_ : Unit) => True
    let thinks := fun (_ : Unit) => True
    let understands := fun (_ : Unit) => True
    Sufficient passes thinks /\ Sufficient thinks understands /\ passes () /\
    understands () :=
  And.intro (fun _ _ => trivial) (And.intro (fun _ _ => trivial) (And.intro trivial trivial))

/-- A0078 (CONSISTENT) Searle's side: "thinking needs understanding", the room passes, the man
    does not understand; Turing's criterion fails: "there could be two 'systems,' both of
    which pass the Turing test, but only one of which understands" (Searle 1980, p. 419).
    Two systems: a person (`true`) who passes and understands, the room (`false`) that
    passes and does not. -/
theorem searle_model :
    let passes := fun (_ : Bool) => True
    let thinks := fun (x : Bool) => x = true
    let understands := fun (x : Bool) => x = true
    Sufficient thinks understands /\ passes false /\ Not (understands false) /\
    passes true /\ understands true /\ Not (Sufficient passes thinks) :=
  And.intro (fun _ h => h) (And.intro trivial (And.intro Bool.noConfusion (And.intro trivial
    (And.intro rfl (case_refutes_sufficient false trivial Bool.noConfusion)))))

/-- A0078 (CONSISTENT) The nomic reading (SEP Sec. 6: "it may be that it is not nomically
    possible to provide any 'hand simulation' of intelligence"). `criterion_normal`: passing
    is sufficient for thinking in physically realizable systems (`normal`); the hand-simulated
    room is not one. Then the criterion so read, "thinking needs understanding", the room
    passing and the room verdict all hold: the inconsistency above needs the logically
    sufficient reading. -/
theorem nomic_reading_model :
    let normal := fun (x : Bool) => x = true
    let passes := fun (_ : Bool) => True
    let thinks := fun (x : Bool) => x = true
    let understands := fun (x : Bool) => x = true
    Sufficient (fun x => normal x /\ passes x) thinks /\ Sufficient thinks understands /\
    passes false /\ Not (understands false) :=
  And.intro (fun _ h => h.1) (And.intro (fun _ h => h) (And.intro trivial Bool.noConfusion))

/-- A0078 (VALID) Turing's reply to the argument from consciousness (p. 446). `only_by_being`:
    one is entitled to say that x thinks only if one knows that x feels, and "the only way by
    which one could be sure that a machine thinks is to be the machine and to feel oneself
    thinking"; `privacy`: of no one other than oneself does one know that they feel. Then of
    no one other than oneself is one entitled to say that they think: "It is in fact the
    solipsist point of view". -/
theorem jefferson_solipsism {S : Type} (entitled known_to_feel : S -> Prop) (me : S)
    (only_by_being : Sufficient entitled known_to_feel)
    (privacy : forall x, Not (x = me) -> Not (known_to_feel x)) :
    forall x, Not (x = me) -> Not (entitled x) :=
  fun x hx he => privacy x hx (only_by_being x he)

/-- A0078 (VALID) Turing's reply to Lady Lovelace's objection (p. 450). `lovelace`: whatever
    does only what it was ordered (or taught) to do does not originate anything;
    `taught`: everything a person does is "the growth of the seed planted in him by
    teaching, or the effect of following well-known general principles". Then that person
    originates nothing either: the objection applies to people as much as to machines, so with
    "people originate" it is inconsistent. -/
theorem lovelace_parity {S O : Type} (does ordered : S -> O -> Prop) (originates : S -> Prop)
    (person : S)
    (lovelace : forall x, (forall o, does x o -> ordered x o) -> Not (originates x))
    (taught : forall o, does person o -> ordered person o) :
    Not (originates person) :=
  lovelace person taught

end Classics.Turing
