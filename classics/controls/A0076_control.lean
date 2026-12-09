/-
  NEGATIVE CONTROL for A0076 (was K49) - Searle (1980, 1984): the Chinese room and the syllogism against strong AI

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): searle_syllogism without "syntax_not_semantics" (systems_reply_model, A0077, is a countermodel), strong_ai_room_inconsistent without "room_runs" (systems_reply_model), searle_internalized_inconsistent without "inherit" (virtual_mind_model), searle_robot_room without "robot_verdict" (robot_reply_model); same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Sufficiency

/-- `P` is sufficient for `Q`: whatever has `P` has `Q`. -/
def Sufficient {A : Type} (P Q : A -> Prop) : Prop := forall x, P x -> Q x

/-- Sufficiency is transitive: if P suffices for Q and Q for R, then P suffices for R. -/
theorem sufficient_trans {A : Type} {P Q R : A -> Prop}
    (hpq : Sufficient P Q) (hqr : Sufficient Q R) : Sufficient P R :=
  fun x hp => hqr x (hpq x hp)

/-- One case with P and without Q refutes "P is sufficient for Q". -/
theorem case_refutes_sufficient {A : Type} {P Q : A -> Prop} (x : A)
    (hp : P x) (hq : Not (Q x)) : Not (Sufficient P Q) :=
  fun h => hq (h x hp)

/-- A sufficient condition stays sufficient when another condition is added to it. -/
theorem sufficient_strengthen {A : Type} {P Q : A -> Prop} (R : A -> Prop)
    (h : Sufficient P Q) : Sufficient (fun x => P x /\ R x) Q :=
  fun x hx => h x hx.1

/-- So if "P and R" is not sufficient for Q, P alone is not sufficient for Q. -/
theorem insufficient_weaken {A : Type} {P Q : A -> Prop} (R : A -> Prop)
    (h : Not (Sufficient (fun x => P x /\ R x) Q)) : Not (Sufficient P Q) :=
  fun hp => h (sufficient_strengthen R hp)

end Core.Sufficiency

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

theorem searle_syllogism_twin {S : Type} (formal runs mind semantics : S -> Prop)
    (programs_formal : Sufficient formal runs)
    (minds_semantic : Sufficient mind semantics)
    (syntax_not_semantics : Not (Sufficient formal semantics)) :
    Not (Sufficient runs mind) := by
  first | assumption | trivial | grind | solve_by_elim [searle_syllogism] | (apply searle_syllogism <;> assumption)

theorem strong_ai_room_inconsistent_twin {S : Type} (runs mind : S -> Prop) (searle : S)
    (strong_ai : Sufficient runs mind)
    (room_runs : runs searle) (room_verdict : Not (mind searle)) : False := by
  first | assumption | trivial | grind | solve_by_elim [strong_ai_room_inconsistent] | (apply strong_ai_room_inconsistent <;> assumption)

theorem searle_internalized_inconsistent_twin {S : Type} (runs mind : S -> Prop)
    (part_of : S -> S -> Prop) (searle system : S)
    (strong_ai : Sufficient runs mind)
    (system_runs : runs system) (internalized : part_of system searle)
    (inherit : forall x y, part_of x y -> mind x -> mind y)
    (room_verdict : Not (mind searle)) : False := by
  first | assumption | trivial | grind | solve_by_elim [searle_internalized_inconsistent] | (apply searle_internalized_inconsistent <;> assumption)

theorem searle_robot_room_twin {S : Type} (runs grounded mind : S -> Prop) (robot : S)
    (robot_runs : runs robot) (robot_grounded : grounded robot)
    (robot_verdict : Not (mind robot)) :
    Not (Sufficient (fun x => runs x /\ grounded x) mind) /\ Not (Sufficient runs mind) := by
  first | assumption | trivial | grind | solve_by_elim [searle_robot_room] | (apply searle_robot_room <;> assumption)

-- CONTROL A0076.1 searle_syllogism: drop premise "syntax_not_semantics" (systems_reply_model, A0077, is a countermodel)
theorem syntax_not_semantics_control {S : Type} (formal runs mind semantics : S -> Prop)
    (programs_formal : Sufficient formal runs)
    (minds_semantic : Sufficient mind semantics) :
    Not (Sufficient runs mind) := by
  first | assumption | trivial | grind | solve_by_elim [searle_syllogism] | (apply searle_syllogism <;> assumption)

-- CONTROL A0076.2 strong_ai_room_inconsistent: drop premise "room_runs" (systems_reply_model, A0077, is a model)
theorem room_runs_control {S : Type} (runs mind : S -> Prop) (searle : S)
    (strong_ai : Sufficient runs mind)
    (room_verdict : Not (mind searle)) : False := by
  first | assumption | trivial | grind | solve_by_elim [strong_ai_room_inconsistent] | (apply strong_ai_room_inconsistent <;> assumption)

-- CONTROL A0076.3 searle_internalized_inconsistent: drop premise "inherit" (virtual_mind_model, A0077, is a model)
theorem inherit_control {S : Type} (runs mind : S -> Prop)
    (part_of : S -> S -> Prop) (searle system : S)
    (strong_ai : Sufficient runs mind)
    (system_runs : runs system) (internalized : part_of system searle)
    (room_verdict : Not (mind searle)) : False := by
  first | assumption | trivial | grind | solve_by_elim [searle_internalized_inconsistent] | (apply searle_internalized_inconsistent <;> assumption)

-- CONTROL A0076.4 searle_robot_room: drop premise "robot_verdict" (robot_reply_model, A0077, is a model)
theorem robot_verdict_control {S : Type} (runs grounded mind : S -> Prop) (robot : S)
    (robot_runs : runs robot) (robot_grounded : grounded robot) :
    Not (Sufficient (fun x => runs x /\ grounded x) mind) /\ Not (Sufficient runs mind) := by
  first | assumption | trivial | grind | solve_by_elim [searle_robot_room] | (apply searle_robot_room <;> assumption)

end Classics.ChineseRoom
