/-
  Core - sufficient conditions.

  "P is sufficient for Q", over a domain of things: whatever has P has Q. Several classic claims
  have exactly this shape: "syntax is not sufficient for semantics" and "programs are not
  sufficient for minds" (Searle, A0076), "running the program together with a robot body is
  sufficient for understanding" (the robot reply, A0077), "passing the imitation game is
  sufficient for thinking" (Turing's criterion, A0078). Three facts about the shape do the work:

  - sufficiency is transitive (`sufficient_trans`): this is the logical form of Searle's
    syllogism;
  - one case with P and without Q refutes the claim that P is sufficient for Q
    (`case_refutes_sufficient`): this is the role of a thought experiment such as the room;
  - a sufficient condition stays sufficient when something is added to it
    (`sufficient_strengthen`), so if "P and R" is not sufficient for Q, P alone is not either
    (`insufficient_weaken`).

  Nothing here says which conditions are sufficient for what: each such claim is a premise of
  the argument that uses it.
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
