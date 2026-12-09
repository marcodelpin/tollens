import Proofs.Core.Modal
import Proofs.Classics.Condorcet

/-
  Examples: three small first experiments, kept as an appendix. They define nothing of their
  own that the library already has: knowledge is the box of Proofs/Core/Modal.lean with one
  accessibility relation per agent, and the voting profile is the one of
  Proofs/Classics/Condorcet.lean (A0030).
-/

/-- A Kripke model for knowledge: one accessibility relation per agent. -/
structure KripkeModel (Agent World : Type) where
  rel : Agent -> World -> World -> Prop

/-- Agent `a` knows `p` at a world: the box of Core.Modal over the agent's relation. -/
def Knows {Agent World} (M : KripkeModel Agent World) (a : Agent)
    (p : World -> Prop) : World -> Prop :=
  Core.Modal.Box (M.rel a) p

theorem knows_and {Agent World} (M : KripkeModel Agent World) (a : Agent)
    (p q : World -> Prop) (w : World) :
    Knows M a (fun v => p v /\ q v) w <-> (Knows M a p w /\ Knows M a q w) := by
  constructor
  . intro h
    exact And.intro (fun w' hw => (h w' hw).1) (fun w' hw => (h w' hw).2)
  . intro h w' hw
    exact And.intro (h.1 w' hw) (h.2 w' hw)

open Classics.Condorcet (Cand majority condorcet_cycle)

/-- The Condorcet cycle on the profile of Classics/Condorcet.lean (theorem `condorcet_cycle`). -/
theorem condorcet : majority .A .B /\ majority .B .C /\ majority .C .A :=
  condorcet_cycle

section Abortion
variable {Being Act : Type} (victim : Act -> Being) (abortion : Act)
variable (HumanOrganism Person Innocent Sentient : Being -> Prop)
variable (Kills Permissible Consent WithdrawsBodilySupport : Act -> Prop)

theorem pro_life
    (P1 : forall x, HumanOrganism x -> Person x)
    (P2 : HumanOrganism (victim abortion))
    (P3 : Innocent (victim abortion))
    (P4 : Kills abortion)
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a)) :
    Not (Permissible abortion) :=
  P5 abortion P4 (P1 _ P2) P3

theorem pro_choice_personhood
    (Q1 : forall x, Person x -> Sentient x)
    (Q2 : Not (Sentient (victim abortion)))
    (Q3 : forall a, Not (Person (victim a)) -> Consent a -> Permissible a)
    (Q4 : Consent abortion) :
    Permissible abortion :=
  Q3 abortion (fun hp => Q2 (Q1 _ hp)) Q4

theorem thomson
    (T1 : Person (victim abortion))
    (T2 : forall a, WithdrawsBodilySupport a -> Consent a -> Permissible a)
    (T3 : WithdrawsBodilySupport abortion)
    (T4 : Consent abortion) :
    Permissible abortion :=
  T2 abortion T3 T4

theorem inconsistent
    (P5 : forall a, Kills a -> Person (victim a) -> Innocent (victim a) -> Not (Permissible a))
    (hK : Kills abortion) (hP : Person (victim abortion)) (hI : Innocent (victim abortion))
    (T2 : forall a, WithdrawsBodilySupport a -> Consent a -> Permissible a)
    (hW : WithdrawsBodilySupport abortion) (hC : Consent abortion) :
    False :=
  P5 abortion hK hP hI (T2 abortion hW hC)
end Abortion
