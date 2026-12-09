import Proofs.Core.Sufficiency

/-
  Classic arguments - Searle's Chinese room (1980) and the replies.

  A0076: Searle, "Minds, brains, and programs" (Behavioral and Brain Sciences 3, 1980,
  pp. 417-457): following English rules for Chinese symbols, "I have inputs and outputs that
  are indistinguishable from those of the native Chinese speaker, and I can have any formal
  program you like, but I still understand nothing" (p. 418). The narrow argument (SEP's
  reconstruction): if strong AI is true, running the program is sufficient for understanding
  Chinese; Searle runs it without understanding: INCONSISTENT. The syllogism of Minds, Brains
  and Science (1984, ch. 2): "Syntax is not sufficient for semantics"; "Computer programs are
  entirely defined by their formal, or syntactical, structure"; "Minds have mental contents;
  specifically, they have semantic contents"; so "No computer program by itself is sufficient
  to give a system a mind": VALID (Core: sufficiency is transitive). Searle's answer to the
  systems reply ("let the individual internalize all of these elements of the system ... If he
  doesn't understand, then there is no way the system could understand because the system is
  just a part of him", p. 419): INCONSISTENT with strong AI. His answer to the robot reply
  (put him inside the robot's head: "the robot has no intentional states at all", p. 420):
  VALID, neither the program nor the program with a robot body is sufficient.
  A0077: the replies. The systems reply ("understanding is not being ascribed to the mere
  individual; rather it is being ascribed to this whole system of which he is a part", p. 419),
  pressed by Dennett ("Searle has confused different levels of explanation (and attribution).
  I understand English; my brain doesn't", BBS 3, 1980, p. 429) and Hofstadter: a CONSISTENT
  model of strong AI and the room verdict, in which the person in the room is not the subject
  that runs the program; it rejects that premise, and with it the syllogism's premise that
  syntax is not sufficient for semantics. The virtual mind reply (Cole 1991, SEP) to the
  internalized room: a CONSISTENT model rejecting Searle's inheritance premise. The robot reply
  (Yale; endorsed in versions by Dennett, Boden, Fodor, Harnad, SEP): a CONSISTENT model of all
  three premises of Searle's syllogism and its conclusion, in which the program with causal
  grounding is sufficient; it rejects only Searle's premise that the robot case is the room
  case.

  Neutral reading: a verdict says what follows from which premises. It does not say whether
  any program, machine or language model understands anything.

  Prior formalization (calibration): Lean 4, M. Brantner, "formal-logos",
  TruthCore/Alternatives/ChineseRoom.lean with its Solution.lean: the room constraint is
  exactly the negation of "the program fixes understanding" (`roomConstraint_iff`); with the
  man identified as the bearer of the program, or with internalization and inheritance, the
  room refutes the computational-functionalist rival
  (`roomRefutesComputationalRivalByIdentification`, `...ByInheritance`); a joint model of the
  systems reply has internalization true and inheritance and bearer identification false.
  A0076 and A0077 agree on every shared verdict; the syllogism and the robot reply are not in that
  module.
-/

namespace Classics.ChineseRoom

open Core.Sufficiency

/-! ### A0076 - Searle: the room and the syllogism

  `S`: systems, anything that can run a program (a computer, a man in a room, a man who has
  memorized the rules, a robot). `runs x`: x runs the Chinese program. `formal x`: x has the
  formal (syntactic) structure the program specifies. `semantics x`: x has semantic contents,
  states about what the Chinese symbols mean. `mind x`: x understands Chinese. -/

/-- A0076 (VALID) Searle's syllogism (1984). `programs_formal`: a program is "entirely defined
    by its formal, or syntactical, structure", so whatever has that structure runs it;
    `minds_semantic`: "Minds have mental contents; specifically, they have semantic
    contents"; `syntax_not_semantics`: "Syntax is not sufficient for semantics". Conclusion:
    running the program is not sufficient for a mind (Core `sufficient_trans`). -/
theorem searle_syllogism {S : Type} (formal runs mind semantics : S -> Prop)
    (programs_formal : Sufficient formal runs)
    (minds_semantic : Sufficient mind semantics)
    (syntax_not_semantics : Not (Sufficient formal semantics)) :
    Not (Sufficient runs mind) :=
  fun h => syntax_not_semantics
    (sufficient_trans (sufficient_trans programs_formal h) minds_semantic)

/-- A0076 (INCONSISTENT) The narrow argument (SEP, Sec. 3). `strong_ai`: running the program is
    sufficient for understanding Chinese; `room_runs`: Searle in the room runs it ("For the
    purposes of the Chinese, I am simply an instantiation of the computer program", p. 418);
    `room_verdict`: he does not understand. Core `case_refutes_sufficient`. -/
theorem strong_ai_room_inconsistent {S : Type} (runs mind : S -> Prop) (searle : S)
    (strong_ai : Sufficient runs mind)
    (room_runs : runs searle) (room_verdict : Not (mind searle)) : False :=
  case_refutes_sufficient searle room_runs room_verdict strong_ai

/-- A0076 (INCONSISTENT) Searle's answer to the systems reply (p. 419). `system_runs`: the
    system runs the program; `internalized`: Searle "memorizes the rules ... the system is
    just a part of him"; `inherit`: what a part of a man understands, the man understands
    ("If he doesn't understand, then there is no way the system could understand");
    `room_verdict`: he does not understand. With strong AI: False. -/
theorem searle_internalized_inconsistent {S : Type} (runs mind : S -> Prop)
    (part_of : S -> S -> Prop) (searle system : S)
    (strong_ai : Sufficient runs mind)
    (system_runs : runs system) (internalized : part_of system searle)
    (inherit : forall x y, part_of x y -> mind x -> mind y)
    (room_verdict : Not (mind searle)) : False :=
  room_verdict (inherit system searle internalized (strong_ai system system_runs))

/-- A0076 (VALID) Searle's answer to the robot reply (p. 420). `robot_runs`, `robot_grounded`:
    the program runs in a robot whose symbols come from cameras and move its limbs ("I am the
    robot's homunculus"); `robot_verdict`: "the robot has no intentional states at all".
    Then the program with a robot body is not sufficient for understanding, and so the
    program alone is not either (Core `insufficient_weaken`). -/
theorem searle_robot_room {S : Type} (runs grounded mind : S -> Prop) (robot : S)
    (robot_runs : runs robot) (robot_grounded : grounded robot)
    (robot_verdict : Not (mind robot)) :
    Not (Sufficient (fun x => runs x /\ grounded x) mind) /\ Not (Sufficient runs mind) :=
  have h := case_refutes_sufficient (P := fun x => runs x /\ grounded x) robot
    (And.intro robot_runs robot_grounded) robot_verdict
  And.intro h (insufficient_weaken grounded h)

/-! ### A0077 - the replies: systems (Dennett, Hofstadter), virtual mind, robot

  The models below have two systems, `Bool`. In the systems reply `false` is the man in the
  room and `true` the whole system (man, ledger, scratch paper, data banks); in the robot
  reply `false` is the program in the room and `true` the program in a robot body. -/

/-- A0077 (CONSISTENT) The systems reply. The program is run by the whole system (`true`), of
    which the man (`false`) is "merely part": the whole system understands, the man does not.
    In the model: strong AI holds, the room verdict holds (the man does not understand), and
    Searle's premise that the man is the subject that runs the program (`room_runs`) fails.
    Reading `formal` as `runs` and `semantics` as `mind`, the first two premises of the
    syllogism hold and the third fails: the reply rejects "syntax is not sufficient for
    semantics" as well, as it must, since the syllogism is valid. -/
theorem systems_reply_model :
    let runs := fun (x : Bool) => x = true
    let mind := fun (x : Bool) => x = true
    Sufficient runs mind /\ Not (mind false) /\ Not (runs false) /\
    Sufficient runs runs /\ Sufficient mind mind /\ Sufficient runs mind :=
  And.intro (fun _ h => h) (And.intro Bool.noConfusion (And.intro Bool.noConfusion
    (And.intro (fun _ h => h) (And.intro (fun _ h => h) (fun _ h => h)))))

/-- A0077 (CONSISTENT) The virtual mind reply to the internalized room (Cole 1991, SEP Sec.
    4.1.1: "Searle's failure to understand Chinese in the room does not show that there is no
    understanding being created"). The internalized system (`true`) is part of the man
    (`false`), runs the program and understands; the man does not. Strong AI, internalization
    and the room verdict hold; Searle's inheritance premise fails: attribution at one level
    does not pass to another (Dennett's "different levels of explanation (and attribution)"). -/
theorem virtual_mind_model :
    let runs := fun (x : Bool) => x = true
    let mind := fun (x : Bool) => x = true
    let part_of := fun (x y : Bool) => x = true /\ y = false
    Sufficient runs mind /\ runs true /\ part_of true false /\ Not (mind false) /\
    Not (forall x y, part_of x y -> mind x -> mind y) := by
  refine And.intro (fun _ h => h) (And.intro rfl (And.intro (And.intro rfl rfl)
    (And.intro Bool.noConfusion ?_)))
  intro h
  exact Bool.noConfusion (h true false (And.intro rfl rfl) rfl)

/-- A0077 (CONSISTENT) The robot reply. The program runs in the room (`false`) and in a robot
    (`true`); only the robot is causally grounded (cameras, motors), and only the robot
    understands. Searle's three premises hold (reading `formal` as `runs`, `semantics` as
    `mind`): programs are formal, minds are semantic, the formal structure is not sufficient
    for semantics; so does his conclusion, the program alone is not sufficient for a mind; and
    the room verdict holds. The reply's principle holds too: the program WITH causal grounding
    is sufficient. What fails is Searle's premise that the robot is no different from the room
    (`robot_verdict`). The SEP: the reply "can agree with Searle that syntax and internal
    connections in isolation from the world are insufficient for semantics". -/
theorem robot_reply_model :
    let runs := fun (_ : Bool) => True
    let grounded := fun (x : Bool) => x = true
    let mind := fun (x : Bool) => x = true
    Sufficient runs runs /\ Sufficient mind mind /\ Not (Sufficient runs mind) /\
    Not (mind false) /\ Sufficient (fun x => runs x /\ grounded x) mind /\
    runs true /\ grounded true /\ mind true := by
  refine And.intro (fun _ h => h) (And.intro (fun _ h => h) (And.intro ?_
    (And.intro Bool.noConfusion (And.intro (fun _ h => h.2)
    (And.intro trivial (And.intro rfl rfl))))))
  exact case_refutes_sufficient false trivial Bool.noConfusion

end Classics.ChineseRoom
