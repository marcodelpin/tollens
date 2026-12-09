/-
  NEGATIVE CONTROL for A0078 (was K51) - Turing (1950) and Searle (1980): the imitation game as a sufficient criterion and the Chinese room

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): turing_room_inconsistent without "criterion" (searle_model) and without "room_verdict" (turing_model), the sufficient criterion in the model of nomic_reading_model, jefferson_solipsism without "privacy", lovelace_parity without "taught"; same generic proof.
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

end Core.Sufficiency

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

theorem turing_room_inconsistent_twin {S : Type} (passes thinks understands : S -> Prop) (room : S)
    (criterion : Sufficient passes thinks)
    (thinking_needs_understanding : Sufficient thinks understands)
    (room_passes : passes room) (room_verdict : Not (understands room)) : False := by
  first | assumption | trivial | grind | solve_by_elim [turing_room_inconsistent] | (apply turing_room_inconsistent <;> assumption)

theorem jefferson_solipsism_twin {S : Type} (entitled known_to_feel : S -> Prop) (me : S)
    (only_by_being : Sufficient entitled known_to_feel)
    (privacy : forall x, Not (x = me) -> Not (known_to_feel x)) :
    forall x, Not (x = me) -> Not (entitled x) := by
  first | assumption | trivial | grind | solve_by_elim [jefferson_solipsism] | (apply jefferson_solipsism <;> assumption)

theorem lovelace_parity_twin {S O : Type} (does ordered : S -> O -> Prop) (originates : S -> Prop)
    (person : S)
    (lovelace : forall x, (forall o, does x o -> ordered x o) -> Not (originates x))
    (taught : forall o, does person o -> ordered person o) :
    Not (originates person) := by
  first | assumption | trivial | grind | solve_by_elim [lovelace_parity] | (apply lovelace_parity <;> assumption)

-- CONTROL A0078.1 turing_room_inconsistent: drop premise "criterion" (searle_model is a model)
theorem criterion_control {S : Type} (passes thinks understands : S -> Prop) (room : S)
    (thinking_needs_understanding : Sufficient thinks understands)
    (room_passes : passes room) (room_verdict : Not (understands room)) : False := by
  first | assumption | trivial | grind | solve_by_elim [turing_room_inconsistent] | (apply turing_room_inconsistent <;> assumption)

-- CONTROL A0078.2 turing_room_inconsistent: drop premise "room_verdict" (turing_model is a model)
theorem room_verdict_control {S : Type} (passes thinks understands : S -> Prop) (room : S)
    (criterion : Sufficient passes thinks)
    (thinking_needs_understanding : Sufficient thinks understands)
    (room_passes : passes room) : False := by
  first | assumption | trivial | grind | solve_by_elim [turing_room_inconsistent] | (apply turing_room_inconsistent <;> assumption)

-- CONTROL A0078.3 the logically sufficient criterion, in the model of nomic_reading_model
theorem sufficient_in_nomic_model_control :
    let passes := fun (_ : Bool) => True
    let thinks := fun (x : Bool) => x = true
    Sufficient passes thinks := by
  first | assumption | trivial | grind | solve_by_elim [nomic_reading_model] | (apply nomic_reading_model <;> assumption)

-- CONTROL A0078.4 jefferson_solipsism: drop premise "privacy" (one may know that others feel)
theorem privacy_control {S : Type} (entitled known_to_feel : S -> Prop) (me : S)
    (only_by_being : Sufficient entitled known_to_feel) :
    forall x, Not (x = me) -> Not (entitled x) := by
  first | assumption | trivial | grind | solve_by_elim [jefferson_solipsism] | (apply jefferson_solipsism <;> assumption)

-- CONTROL A0078.5 lovelace_parity: drop premise "taught" (a person who does what no one taught)
theorem taught_control {S O : Type} (does ordered : S -> O -> Prop) (originates : S -> Prop)
    (person : S)
    (lovelace : forall x, (forall o, does x o -> ordered x o) -> Not (originates x)) :
    Not (originates person) := by
  first | assumption | trivial | grind | solve_by_elim [lovelace_parity] | (apply lovelace_parity <;> assumption)

end Classics.Turing
