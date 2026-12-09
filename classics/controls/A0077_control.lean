/-
  NEGATIVE CONTROL for A0077 (was K50) - The replies to the Chinese room: systems (Dennett, Hofstadter), virtual mind, robot

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): in each model, the premise of Searle that the reply rejects: the man runs the program (systems_reply_model), inheritance (virtual_mind_model), the robot does not understand and strong AI (robot_reply_model); same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Core.Sufficiency

/-- `P` is sufficient for `Q`: whatever has `P` has `Q`. -/
def Sufficient {A : Type} (P Q : A -> Prop) : Prop := forall x, P x -> Q x

/-- One case with P and without Q refutes "P is sufficient for Q". -/
theorem case_refutes_sufficient {A : Type} {P Q : A -> Prop} (x : A)
    (hp : P x) (hq : Not (Q x)) : Not (Sufficient P Q) :=
  fun h => hq (h x hp)

end Core.Sufficiency

namespace Classics.ChineseRoom

open Core.Sufficiency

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

theorem systems_reply_model_twin :
    let runs := fun (x : Bool) => x = true
    let mind := fun (x : Bool) => x = true
    Sufficient runs mind /\ Not (mind false) /\ Not (runs false) /\
    Sufficient runs runs /\ Sufficient mind mind /\ Sufficient runs mind := by
  first | assumption | trivial | grind | solve_by_elim [systems_reply_model] | (apply systems_reply_model <;> assumption)

theorem virtual_mind_model_twin :
    let runs := fun (x : Bool) => x = true
    let mind := fun (x : Bool) => x = true
    let part_of := fun (x y : Bool) => x = true /\ y = false
    Sufficient runs mind /\ runs true /\ part_of true false /\ Not (mind false) /\
    Not (forall x y, part_of x y -> mind x -> mind y) := by
  first | assumption | trivial | grind | solve_by_elim [virtual_mind_model] | (apply virtual_mind_model <;> assumption)

theorem robot_reply_model_twin :
    let runs := fun (_ : Bool) => True
    let grounded := fun (x : Bool) => x = true
    let mind := fun (x : Bool) => x = true
    Sufficient runs runs /\ Sufficient mind mind /\ Not (Sufficient runs mind) /\
    Not (mind false) /\ Sufficient (fun x => runs x /\ grounded x) mind /\
    runs true /\ grounded true /\ mind true := by
  first | assumption | trivial | grind | solve_by_elim [robot_reply_model] | (apply robot_reply_model <;> assumption)

-- CONTROL A0077.1 the man runs the program, in the model of systems_reply_model
theorem man_runs_control :
    let runs := fun (x : Bool) => x = true
    runs false := by
  first | assumption | trivial | grind | solve_by_elim [systems_reply_model] | (apply systems_reply_model <;> assumption)

-- CONTROL A0077.2 Searle's inheritance premise, in the model of virtual_mind_model
theorem inherit_in_model_control :
    let mind := fun (x : Bool) => x = true
    let part_of := fun (x y : Bool) => x = true /\ y = false
    forall x y, part_of x y -> mind x -> mind y := by
  first | assumption | trivial | grind | solve_by_elim [virtual_mind_model] | (apply virtual_mind_model <;> assumption)

-- CONTROL A0077.3 Searle's robot verdict, in the model of robot_reply_model
theorem robot_verdict_in_model_control :
    let mind := fun (x : Bool) => x = true
    Not (mind true) := by
  first | assumption | trivial | grind | solve_by_elim [robot_reply_model] | (apply robot_reply_model <;> assumption)

-- CONTROL A0077.4 strong AI (the program alone sufficient), in the model of robot_reply_model
theorem strong_ai_in_robot_model_control :
    let runs := fun (_ : Bool) => True
    let mind := fun (x : Bool) => x = true
    Sufficient runs mind := by
  first | assumption | trivial | grind | solve_by_elim [robot_reply_model] | (apply robot_reply_model <;> assumption)

end Classics.ChineseRoom
