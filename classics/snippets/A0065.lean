/-
  A0065 (was K38) - Brouwer: the excluded middle not valid, and not false
  Verdict: INVALID in intuitionistic natural deduction (NJ): the excluded middle, double negation elimination and the proof by cases (countermodel: three-element Heyting chain, the atom at half); VALID in NJ and in Lean without any classical axiom: not not (p or not p), and existence by cases once Q is decided
  Reading: a verdict says what follows from which premises; it does not say which premises, or which logic, to accept. Brouwer's side reads "A or not A" as a claim to a proof of A or of not-A; A0064 gives Hilbert's side.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Intuitionism.lean of the repository (same statements, same proofs);
  they use no definition from Proofs/Core/.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0065.lean` (or paste the file in https://live.lean-lang.org).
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

/-! ### A0065 - Brouwer: what intuitionistic logic does not derive, and what it does

  NJ is sound for the three-element chain under EVERY valuation. With the atom at half, the
  excluded middle, double negation elimination and the proof by cases take the value half, not
  one: they are not derivable in NJ. "not not (a or not a)" is derivable in NJ. -/

/-- A0065 Soundness of NJ for the three-element chain, under every valuation. -/
theorem nj_sound {G : List Form} {a : Form} (d : Derives false G a) :
    forall v, (cval v G).le (eval v a) = true := by
  intro v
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
  | lem h => exact Bool.noConfusion h

/-- A0065 (INVALID in NJ) The excluded middle is not derivable without its rule. Countermodel:
    the atom has the value half; "p or not p" then has the value half, not one. Brouwer 1908,
    p. 157, says it of infinite systems: there the principle "is as yet not reliable". -/
theorem nj_not_lem : Not (Derives false [] (Form.disj (Form.var 0) (Form.neg (Form.var 0)))) :=
  fun d => absurd (nj_sound d (fun _ => V3.half)) (by decide)

/-- A0065 (INVALID in NJ) Double negation elimination is not derivable. Same countermodel:
    not-not-p has the value one, p the value half. Brouwer 1908 does not state this law; that
    intuitionistic logic is without it is said in SEP "Intuitionistic Logic", Sec. 1. -/
theorem nj_not_dne : Not (Derives false [] (Form.imp (Form.neg (Form.neg (Form.var 0))) (Form.var 0))) :=
  fun d => absurd (nj_sound d (fun _ => V3.half)) (by decide)

/-- A0065 (INVALID in NJ) The proof by cases of A0064, as a formula: (q -> a) -> (not q -> b) ->
    (a or b), with a := q and b := falsum. Countermodel: q at half. -/
theorem nj_not_by_cases :
    Not (Derives false [] (Form.imp (Form.imp (Form.var 0) (Form.var 0))
      (Form.imp (Form.imp (Form.neg (Form.var 0)) Form.bot)
        (Form.disj (Form.var 0) Form.bot)))) :=
  fun d => absurd (nj_sound d (fun _ => V3.half)) (by decide)

/-- A0065 (VALID in NJ) "not not (p or not p)": the excluded middle is never refuted.
    Brouwer 1908, p. 157: "one can never, in unjustified application, be blocked by a
    contradiction"; the formula is van Atten's (SEP Sec. 2.4). -/
theorem nj_not_not_lem (a : Form) :
    Derives false [] (Form.neg (Form.neg (Form.disj a (Form.neg a)))) :=
  Derives.impI (Derives.impE (Derives.hyp (List.Mem.head _))
    (Derives.disjI2 (Derives.impI (Derives.impE (Derives.hyp (List.Mem.tail _ (List.Mem.head _)))
      (Derives.disjI1 (Derives.hyp (List.Mem.head _)))))))

/-- A0065 (VALID, no axiom) The same in Lean, without Classical.choice. -/
theorem not_not_em_lean (p : Prop) : Not (Not (p \/ Not p)) :=
  fun h => h (Or.inr (fun hp => h (Or.inl hp)))

/-- A0065 (VALID, no axiom) A constructive witness: when Q is DECIDED (a proof of Q or a proof of
    not-Q is given, `decided`), the proof by cases names its witness. What A0064 adds is exactly
    the premise `decided` for every Q. -/
theorem exists_of_decided_lean {X : Type} (P : X -> Prop) (Q : Prop) (a b : X)
    (decided : Q \/ Not Q) (if_Q : Q -> P a) (if_not_Q : Not Q -> P b) : exists x, P x :=
  match decided with
  | Or.inl hq => Exists.intro a (if_Q hq)
  | Or.inr hn => Exists.intro b (if_not_Q hn)

end Classics.Intuitionism

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Intuitionism.nj_sound
#print axioms Classics.Intuitionism.nj_not_lem
#print axioms Classics.Intuitionism.nj_not_dne
#print axioms Classics.Intuitionism.nj_not_by_cases
#print axioms Classics.Intuitionism.nj_not_not_lem
#print axioms Classics.Intuitionism.not_not_em_lean
#print axioms Classics.Intuitionism.exists_of_decided_lean
