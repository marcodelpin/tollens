/-
  NEGATIVE CONTROL for A0159 - Descartes's reply: what is perceived now and what is remembered

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with a premise removed or replaced.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Knowledge.Classics

/-- Three claims: that God exists and is no deceiver; the rule that whatever is clearly and distinctly
    perceived is true; and a third one, a theorem of geometry. -/
inductive Truth where
  | god
  | rule
  | triangle

-- KN4_present_without_rule (VALID). One line per hypothesis, what it means:
--   presentSure [Descartes's premise]: whoever clearly perceives something, while attending to it, is sure of it (Second Replies, F0194: "we cannot then be in doubt about them"; Fourth Replies, F0194)
--   attended [fact, stipulated]: at stage s the meditator attends to the proofs that God exists (Fourth Replies, F0194: "we have attended to the proofs that established this fact")
--   ruleNotYet [fact, stipulated]: before stage s the meditator is not sure of the rule (the situation Arnauld describes, F0193)
/-- A0159 (VALID) Descartes's reply to Arnauld, first half: the meditator is sure that God exists while
    attending to the proofs, and Arnauld's step, that certainty by clear perception needs the rule
    first, fails for what is perceived now. -/
theorem KN4_present_without_rule (Sure Attends : Nat -> Truth -> Prop) (s : Nat)
    (presentSure : forall t c, Attends t c -> Sure t c)
    (attended : Attends s Truth.god)
    (ruleNotYet : forall r, r < s -> Not (Sure r Truth.rule)) :
    Sure s Truth.god /\
      Not (forall t c, Attends t c -> Sure t c -> exists r, r < t /\ Sure r Truth.rule) := by
  have presentSure : forall t c, Attends t c -> Sure t c := by assumption
  have sure : Sure s Truth.god := presentSure s Truth.god attended
  exact And.intro sure (fun step => (step s Truth.god attended sure).elim
    (fun r h => ruleNotYet r h.1 h.2))

-- KN4_remembered_after_god (VALID). One line per hypothesis, what it means:
--   presentSure [Descartes's premise]: as in KN4_present_without_rule (Second and Fourth Replies, F0194)
--   rememberedSure [Descartes's premise]: whoever remembers having clearly perceived something, and has at an earlier stage been sure that God exists, is sure of it (Fourth Replies, F0194: "it is enough for us to remember that we have perceived something clearly"; that being sure of God once, earlier, suffices is RECONSTRUCTED from "after I have recognised that there is a God", Meditation V, F0192)
--   attended [fact, stipulated]: at stage s the meditator attends to the proofs that God exists (Fourth Replies, F0194)
--   later [fact, stipulated]: stage t comes after stage s ("afterwards", Fourth Replies, F0194)
--   recalled [fact, stipulated]: at t the meditator remembers having clearly perceived c (Fourth Replies, F0194)
/-- A0159 (VALID) Descartes's reply to Arnauld, second half: after the proof of God, what is remembered as
    clearly perceived is certain, without attending to its proof again. -/
theorem KN4_remembered_after_god (Sure Attends Recalls : Nat -> Truth -> Prop) (s t : Nat) (c : Truth)
    (presentSure : forall t c, Attends t c -> Sure t c)
    (rememberedSure : forall t c, Recalls t c -> (exists r, r < t /\ Sure r Truth.god) -> Sure t c)
    (attended : Attends s Truth.god)
    (later : s < t)
    (recalled : Recalls t c) :
    Sure t c := by
  have rememberedSure : forall t c, Recalls t c -> (exists r, r < t /\ Sure r Truth.god) -> Sure t c := by
    assumption
  exact rememberedSure t c recalled
    (Exists.intro s (And.intro later (presentSure s Truth.god attended)))

/-- A0159 (INVALID) The same conclusion when memory needs a certainty of God that holds at that very
    moment. Stage 0: God and the theorem are both perceived. Stage 1: both are only remembered, and the
    meditator is sure of neither. -/
theorem KN4_remembered_now_countermodel :
    exists (Sure Attends Recalls : Nat -> Truth -> Prop),
      (forall t c, Attends t c -> Sure t c) /\
      (forall t c, Recalls t c -> Sure t Truth.god -> Sure t c) /\
      (Attends 0 Truth.god /\ Attends 0 Truth.triangle) /\
      (Recalls 1 Truth.god /\ Recalls 1 Truth.triangle) /\
      Not (Sure 1 Truth.triangle) :=
  Exists.intro (fun t _ => t = 0) (Exists.intro (fun t _ => t = 0) (Exists.intro (fun t _ => t = 1)
    (And.intro (fun _ _ h => h) (And.intro (fun _ _ _ h => h)
      (And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl) (fun h => nomatch h)))))))

/-- A0159 (INVALID) From being sure to being true: present perception makes sure, memory after God makes sure, God (if
    he exists) makes every clear perception true, the proofs are attended to; and God does not exist. -/
theorem KN4_sure_not_true_countermodel :
    exists (Sure Attends Recalls : Nat -> Truth -> Prop) (Holds : Truth -> Prop),
      (forall t c, Attends t c -> Sure t c) /\
      (forall t c, Recalls t c -> (exists r, r < t /\ Sure r Truth.god) -> Sure t c) /\
      (Holds Truth.god -> forall t c, Attends t c -> Holds c) /\
      Attends 0 Truth.god /\
      Not (Holds Truth.god) :=
  Exists.intro (fun _ _ => True) (Exists.intro (fun _ _ => True) (Exists.intro (fun _ _ => True)
    (Exists.intro (fun _ => False)
      (And.intro (fun _ _ _ => trivial) (And.intro (fun _ _ _ _ => trivial)
        (And.intro (fun h => h.elim) (And.intro trivial (fun h => h))))))))

-- KN4_true_with_rule (VALID). One line per hypothesis, what it means:
--   clearTrue [Descartes's premise]: whatever is clearly and distinctly perceived is true (Meditation III, F0192: "all things which I perceive very clearly and very distinctly are true")
--   attended [fact, stipulated]: at stage s the meditator attends to the proofs that God exists (Fourth Replies, F0194)
/-- A0159 (VALID) With the rule itself as a premise, and not only the certainty of the one who perceives, it
    follows that God exists. -/
theorem KN4_true_with_rule (Attends : Nat -> Truth -> Prop) (Holds : Truth -> Prop) (s : Nat)
    (clearTrue : forall t c, Attends t c -> Holds c)
    (attended : Attends s Truth.god) :
    Holds Truth.god := by
  have clearTrue : forall t c, Attends t c -> Holds c := by assumption
  exact clearTrue s Truth.god attended

/-- The order of the reply: the theorem is perceived at stage 0, God at stage 1. -/
def Perceived : Nat -> Truth -> Prop
  | 0, Truth.triangle => True
  | 1, Truth.god => True
  | _, _ => False

/-- Remembered: the theorem after stage 0, God after stage 1. -/
def Remembered : Nat -> Truth -> Prop
  | 1, Truth.triangle => True
  | _ + 2, Truth.triangle => True
  | _ + 2, Truth.god => True
  | _, _ => False

/-- Certain: what is perceived now, and everything from stage 2 on. -/
def Certain : Nat -> Truth -> Prop
  | 0, Truth.triangle => True
  | 1, Truth.god => True
  | _ + 2, _ => True
  | _, _ => False

/-- A0159 (CONSISTENT) Witness: the premises of the three VALID theorems hold together (s = 1, t = 2). At
    stage 1, before God has been known, the theorem is only remembered and is not certain; at stage 2 it is, and
    so is the rule. -/
theorem KN4_reply_model :
    (forall t c, Perceived t c -> Certain t c) /\
    (forall t c, Remembered t c -> (exists r, r < t /\ Certain r Truth.god) -> Certain t c) /\
    (forall t c, Perceived t c -> (fun _ : Truth => True) c) /\
    Perceived 1 Truth.god /\
    (forall r, r < 1 -> Not (Certain r Truth.rule)) /\
    Remembered 2 Truth.triangle /\
    (Remembered 1 Truth.triangle /\ Not (Certain 1 Truth.triangle)) /\
    (Certain 2 Truth.triangle /\ Certain 2 Truth.rule) := by
  refine And.intro ?_ (And.intro ?_ (And.intro (fun _ _ _ => trivial) (And.intro trivial
    (And.intro ?_ (And.intro trivial (And.intro (And.intro trivial (fun h => h))
      (And.intro trivial trivial)))))))
  . intro t c h
    match t, c, h with
    | 0, Truth.triangle, _ => exact trivial
    | 1, Truth.god, _ => exact trivial
  . intro t c h k
    match t, c, h, k with
    | 1, Truth.triangle, _, Exists.intro 0 k => exact k.2.elim
    | 1, Truth.triangle, _, Exists.intro (r + 1) k => exact absurd k.1 (by omega)
    | _ + 2, _, _, _ => exact trivial
  . intro r h k
    match r, h, k with
    | 0, _, k => exact k

theorem KN4_present_without_rule_twin (Sure Attends : Nat -> Truth -> Prop) (s : Nat)
    (presentSure : forall t c, Attends t c -> Sure t c)
    (attended : Attends s Truth.god)
    (ruleNotYet : forall r, r < s -> Not (Sure r Truth.rule)) :
    Sure s Truth.god /\
      Not (forall t c, Attends t c -> Sure t c -> exists r, r < t /\ Sure r Truth.rule) := by
  have presentSure : forall t c, Attends t c -> Sure t c := by assumption
  have sure : Sure s Truth.god := presentSure s Truth.god attended
  exact And.intro sure (fun step => (step s Truth.god attended sure).elim
    (fun r h => ruleNotYet r h.1 h.2))

theorem KN4_remembered_after_god_twin (Sure Attends Recalls : Nat -> Truth -> Prop) (s t : Nat) (c : Truth)
    (presentSure : forall t c, Attends t c -> Sure t c)
    (rememberedSure : forall t c, Recalls t c -> (exists r, r < t /\ Sure r Truth.god) -> Sure t c)
    (attended : Attends s Truth.god)
    (later : s < t)
    (recalled : Recalls t c) :
    Sure t c := by
  have rememberedSure : forall t c, Recalls t c -> (exists r, r < t /\ Sure r Truth.god) -> Sure t c := by
    assumption
  exact rememberedSure t c recalled
    (Exists.intro s (And.intro later (presentSure s Truth.god attended)))

theorem KN4_true_with_rule_twin (Attends : Nat -> Truth -> Prop) (Holds : Truth -> Prop) (s : Nat)
    (clearTrue : forall t c, Attends t c -> Holds c)
    (attended : Attends s Truth.god) :
    Holds Truth.god := by
  have clearTrue : forall t c, Attends t c -> Holds c := by assumption
  exact clearTrue s Truth.god attended

-- CONTROL A0159.1 KN4_present_without_rule: the premise on present perception removed
theorem KN4_present_without_rule_control (Sure Attends : Nat -> Truth -> Prop) (s : Nat)
    (attended : Attends s Truth.god)
    (ruleNotYet : forall r, r < s -> Not (Sure r Truth.rule)) :
    Sure s Truth.god /\
      Not (forall t c, Attends t c -> Sure t c -> exists r, r < t /\ Sure r Truth.rule) := by
  have presentSure : forall t c, Attends t c -> Sure t c := by assumption
  have sure : Sure s Truth.god := presentSure s Truth.god attended
  exact And.intro sure (fun step => (step s Truth.god attended sure).elim
    (fun r h => ruleNotYet r h.1 h.2))

-- CONTROL A0159.2 KN4_remembered_after_god: the premise on memory removed
theorem KN4_remembered_after_god_control (Sure Attends Recalls : Nat -> Truth -> Prop) (s t : Nat) (c : Truth)
    (presentSure : forall t c, Attends t c -> Sure t c)
    (attended : Attends s Truth.god)
    (later : s < t)
    (recalled : Recalls t c) :
    Sure t c := by
  have rememberedSure : forall t c, Recalls t c -> (exists r, r < t /\ Sure r Truth.god) -> Sure t c := by
    assumption
  exact rememberedSure t c recalled
    (Exists.intro s (And.intro later (presentSure s Truth.god attended)))

-- CONTROL A0159.3 KN4_true_with_rule: the rule removed; KN4_sure_not_true_countermodel satisfies the other premise
theorem KN4_true_with_rule_control (Attends : Nat -> Truth -> Prop) (Holds : Truth -> Prop) (s : Nat)
    (attended : Attends s Truth.god) :
    Holds Truth.god := by
  have clearTrue : forall t c, Attends t c -> Holds c := by assumption
  exact clearTrue s Truth.god attended

end Knowledge.Classics
