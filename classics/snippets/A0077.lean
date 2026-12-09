/-
  A0077 (was K50) - The replies to the Chinese room: systems (Dennett, Hofstadter), virtual mind, robot
  Verdict: CONSISTENT: the systems reply, strong AI with the room verdict, where the man in the room is not the subject that runs the program (it rejects that premise and, with it, "syntax is not sufficient for semantics"); CONSISTENT: the virtual mind reply to the internalized room, rejecting "what a part of a man understands, the man understands"; CONSISTENT: the robot reply, all three premises and the conclusion of Searle's syllogism with the program plus causal grounding sufficient, rejecting only that the robot case is the room case
  Reading: a verdict says what follows from which premises; it does not say which premises to accept, or who is right.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/ChineseRoom.lean of the repository (same statements, same proofs);
  the Core declarations they use are inlined from Proofs/Core/Sufficiency.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0077.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Classics.ChineseRoom

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.ChineseRoom.systems_reply_model
#print axioms Classics.ChineseRoom.virtual_mind_model
#print axioms Classics.ChineseRoom.robot_reply_model
