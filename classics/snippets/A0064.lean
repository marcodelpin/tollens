/-
  A0064 (was K37) - Hilbert: the excluded middle (tertium non datur) and what it gives
  Verdict: VALID with the excluded middle: double negation elimination and existence by cases (in Lean they use Classical.choice; in the object calculus NK they use the rule lem); CONSISTENT: NK, intuitionistic rules plus the excluded middle, does not derive falsum
  Reading: a verdict says what follows from which premises; it does not say which premises, or which logic, to accept. Hilbert's side takes the excluded middle as a law of logic; A0065 gives Brouwer's side.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Intuitionism.lean of the repository (same statements, same proofs);
  they use no definition from Proofs/Core/.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0064.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Classics.Intuitionism

/-! ### The object calculus and the three-element chain

  Formulas: atoms `var n`, falsum, conjunction, disjunction, implication; negation is
  "implies falsum". `Derives cl G a`: a is derivable from the list of assumptions G by the
  rules of natural deduction; the rule `lem` (excluded middle) is available only when
  `cl = true`. Values: the chain zero < half < one, with meet, join and the Heyting
  implication (a -> b is one if a <= b, otherwise b). On the two-node Kripke frame k < k'
  the values are the up-sets: zero = none, half = {k'}, one = {k, k'}. -/

/-- Propositional formulas. -/
inductive Form where
  | var : Nat -> Form
  | bot : Form
  | conj : Form -> Form -> Form
  | disj : Form -> Form -> Form
  | imp : Form -> Form -> Form

/-- Negation: "a implies falsum". -/
def Form.neg (a : Form) : Form := Form.imp a Form.bot

/-- Natural deduction. `cl = false`: intuitionistic (NJ); `cl = true`: classical (NK). -/
inductive Derives (cl : Bool) : List Form -> Form -> Prop where
  | hyp {G a} : List.Mem a G -> Derives cl G a
  | botE {G a} : Derives cl G Form.bot -> Derives cl G a
  | conjI {G a b} : Derives cl G a -> Derives cl G b -> Derives cl G (Form.conj a b)
  | conjE1 {G a b} : Derives cl G (Form.conj a b) -> Derives cl G a
  | conjE2 {G a b} : Derives cl G (Form.conj a b) -> Derives cl G b
  | disjI1 {G a b} : Derives cl G a -> Derives cl G (Form.disj a b)
  | disjI2 {G a b} : Derives cl G b -> Derives cl G (Form.disj a b)
  | disjE {G a b c} : Derives cl G (Form.disj a b) -> Derives cl (a :: G) c ->
      Derives cl (b :: G) c -> Derives cl G c
  | impI {G a b} : Derives cl (a :: G) b -> Derives cl G (Form.imp a b)
  | impE {G a b} : Derives cl G (Form.imp a b) -> Derives cl G a -> Derives cl G b
  | lem {G a} : cl = true -> Derives cl G (Form.disj a (Form.neg a))

/-- The three values. -/
inductive V3 where
  | zero
  | half
  | one
  deriving DecidableEq

/-- The order zero < half < one. -/
def V3.le : V3 -> V3 -> Bool
  | V3.zero, _ => true
  | V3.half, V3.zero => false
  | V3.half, _ => true
  | V3.one, V3.one => true
  | V3.one, _ => false

/-- Meet. -/
def V3.meet (a b : V3) : V3 := if a.le b = true then a else b
/-- Join. -/
def V3.join (a b : V3) : V3 := if a.le b = true then b else a
/-- Heyting implication. -/
def V3.himp (a b : V3) : V3 := if a.le b = true then V3.one else b

/-- The value of a formula, given values of the atoms. -/
def eval (v : Nat -> V3) : Form -> V3
  | Form.var n => v n
  | Form.bot => V3.zero
  | Form.conj a b => V3.meet (eval v a) (eval v b)
  | Form.disj a b => V3.join (eval v a) (eval v b)
  | Form.imp a b => V3.himp (eval v a) (eval v b)

/-- The value of a list of assumptions: the meet of their values (one if empty). -/
def cval (v : Nat -> V3) : List Form -> V3
  | [] => V3.one
  | a :: G => V3.meet (eval v a) (cval v G)

theorem le_trans3 : forall a b c : V3, a.le b = true -> b.le c = true -> a.le c = true := by
  intro a b c; cases a <;> cases b <;> cases c <;> decide

theorem meet_le_left : forall a b : V3, (V3.meet a b).le a = true := by
  intro a b; cases a <;> cases b <;> decide

theorem meet_le_right : forall a b : V3, (V3.meet a b).le b = true := by
  intro a b; cases a <;> cases b <;> decide

theorem le_meet : forall c a b : V3, c.le a = true -> c.le b = true -> c.le (V3.meet a b) = true := by
  intro c a b; cases c <;> cases a <;> cases b <;> decide

theorem le_zero : forall c d : V3, c.le V3.zero = true -> c.le d = true := by
  intro c d; cases c <;> cases d <;> decide

theorem le_join_left : forall c a b : V3, c.le a = true -> c.le (V3.join a b) = true := by
  intro c a b; cases c <;> cases a <;> cases b <;> decide

theorem le_join_right : forall c a b : V3, c.le b = true -> c.le (V3.join a b) = true := by
  intro c a b; cases c <;> cases a <;> cases b <;> decide

theorem join_elim : forall c a b d : V3, c.le (V3.join a b) = true ->
    (V3.meet a c).le d = true -> (V3.meet b c).le d = true -> c.le d = true := by
  intro c a b d; cases c <;> cases a <;> cases b <;> cases d <;> decide

theorem himp_intro : forall c a b : V3, (V3.meet a c).le b = true -> c.le (V3.himp a b) = true := by
  intro c a b; cases c <;> cases a <;> cases b <;> decide

theorem himp_elim : forall c a b : V3, c.le (V3.himp a b) = true -> c.le a = true -> c.le b = true := by
  intro c a b; cases c <;> cases a <;> cases b <;> decide

theorem cval_mem (v : Nat -> V3) : forall {a : Form} {G : List Form},
    List.Mem a G -> (cval v G).le (eval v a) = true
  | _, _, List.Mem.head _ => meet_le_left _ _
  | _, _, List.Mem.tail _ h => le_trans3 _ _ _ (meet_le_right _ _) (cval_mem v h)

/-! ### A0064 - Hilbert: the excluded middle and what it gives

  In Lean: `Classical.em` and the theorems below use the axiom `Classical.choice`. In the object
  calculus: NK derives the excluded middle and double negation elimination, and is sound for the
  two classical values zero and one, so NK does not derive falsum. -/

/-- A0064 (VALID, uses Classical.choice) The excluded middle, in Lean. -/
theorem lem_lean (p : Prop) : p \/ Not p := Classical.em p

/-- A0064 (VALID, uses Classical.choice) Double negation elimination, in Lean. -/
theorem dne_lean (p : Prop) (h : Not (Not p)) : p := Classical.byContradiction h

/-- A0064 (VALID, uses Classical.choice) An existence proof by cases on an undecided proposition
    Q: if Q gives a witness a and not-Q gives a witness b, some witness exists, though the proof
    does not say which. This is the shape of the classic proof that some irrational a, b have
    a^b rational (Q: "sqrt 2 ^ sqrt 2 is rational"), not formalized here (core Lean has no reals). -/
theorem exists_by_cases_lean {X : Type} (P : X -> Prop) (Q : Prop) (a b : X)
    (if_Q : Q -> P a) (if_not_Q : Not Q -> P b) : exists x, P x :=
  match Classical.em Q with
  | Or.inl hq => Exists.intro a (if_Q hq)
  | Or.inr hn => Exists.intro b (if_not_Q hn)

/-- A0064 (VALID in NK) The excluded middle is a rule of NK. -/
theorem nk_lem (a : Form) : Derives true [] (Form.disj a (Form.neg a)) :=
  Derives.lem rfl

/-- A0064 (VALID in NK) Double negation elimination is derivable in NK: from not-not-a, by cases
    on "a or not a"; in the second case not-not-a and not-a give falsum. -/
theorem nk_dne (a : Form) : Derives true [] (Form.imp (Form.neg (Form.neg a)) a) :=
  Derives.impI (Derives.disjE (Derives.lem rfl)
    (Derives.hyp (List.Mem.head _))
    (Derives.botE (Derives.impE (Derives.hyp (List.Mem.tail _ (List.Mem.head _)))
      (Derives.hyp (List.Mem.head _)))))

/-- Classical valuations take only the values zero and one. -/
def Classical2 (v : Nat -> V3) : Prop := forall n, Not (v n = V3.half)

theorem eval_classical (v : Nat -> V3) (hv : Classical2 v) : forall a : Form, Not (eval v a = V3.half)
  | Form.var n => hv n
  | Form.bot => fun h => V3.noConfusion h
  | Form.conj a b => by
      have ha := eval_classical v hv a
      have hb := eval_classical v hv b
      show Not (V3.meet (eval v a) (eval v b) = V3.half)
      revert ha hb; cases eval v a <;> cases eval v b <;> decide
  | Form.disj a b => by
      have ha := eval_classical v hv a
      have hb := eval_classical v hv b
      show Not (V3.join (eval v a) (eval v b) = V3.half)
      revert ha hb; cases eval v a <;> cases eval v b <;> decide
  | Form.imp a b => by
      have ha := eval_classical v hv a
      have hb := eval_classical v hv b
      show Not (V3.himp (eval v a) (eval v b) = V3.half)
      revert ha hb; cases eval v a <;> cases eval v b <;> decide

theorem lem_value : forall c a : V3, Not (a = V3.half) -> c.le (V3.join a (V3.himp a V3.zero)) = true := by
  intro c a; cases c <;> cases a <;> decide

/-- A0064 Soundness of NK for the classical values: every derivable formula has at least the value
    of its assumptions under every valuation into zero and one. -/
theorem nk_sound_bool {G : List Form} {a : Form} (d : Derives true G a) :
    forall v, Classical2 v -> (cval v G).le (eval v a) = true := by
  intro v hv
  induction d with
  | hyp h => exact cval_mem v h
  | botE _ ih => exact le_zero _ _ ih
  | conjI _ _ iha ihb => exact le_meet _ _ _ iha ihb
  | conjE1 _ ih => exact le_trans3 _ _ _ ih (meet_le_left _ _)
  | conjE2 _ ih => exact le_trans3 _ _ _ ih (meet_le_right _ _)
  | disjI1 _ ih => exact le_join_left _ _ _ ih
  | disjI2 _ ih => exact le_join_right _ _ _ ih
  | disjE _ _ _ ih ih1 ih2 => exact join_elim _ _ _ _ ih ih1 ih2
  | impI _ ih => exact himp_intro _ _ _ ih
  | impE _ _ ih1 ih2 => exact himp_elim _ _ _ ih1 ih2
  | lem _ => exact lem_value _ _ (eval_classical v hv _)

/-- A0064 (CONSISTENT) Adding the excluded middle yields no contradiction: NK does not derive
    falsum from no assumptions. Model: every atom has the value one. -/
theorem nk_consistent : Not (Derives true [] Form.bot) := fun d =>
  absurd (nk_sound_bool d (fun _ => V3.one) (fun _ h => V3.noConfusion h)) (by decide)

end Classics.Intuitionism

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Intuitionism.lem_lean
#print axioms Classics.Intuitionism.dne_lean
#print axioms Classics.Intuitionism.exists_by_cases_lean
#print axioms Classics.Intuitionism.nk_lem
#print axioms Classics.Intuitionism.nk_dne
#print axioms Classics.Intuitionism.eval_classical
#print axioms Classics.Intuitionism.lem_value
#print axioms Classics.Intuitionism.nk_sound_bool
#print axioms Classics.Intuitionism.nk_consistent
