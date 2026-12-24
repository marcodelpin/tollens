/-
  Classic arguments - Hilbert and Brouwer on the excluded middle (tertium non datur).

  A0064 (Hilbert): with the excluded middle, double negation elimination and existence proofs by
  cases are VALID, and adding the excluded middle to intuitionistic logic yields no
  contradiction (CONSISTENT). Hilbert (1928): "Dieses Tertium non datur dem Mathematiker zu
  nehmen, waere etwa, wie wenn man dem Astronomen das Fernrohr oder dem Boxer den Gebrauch der
  Faeuste untersagen wollte."
  A0065 (Brouwer): without it, the excluded middle, double negation elimination and the proof by
  cases are NOT derivable (countermodel in the three-element Heyting chain, i.e. the two-node
  Kripke model of the SEP), while "not not (A or not A)" IS derivable. Brouwer (1908,
  p. 157) says that the principle is "as yet not reliable" in infinite systems, and that its
  unjustified use never meets a contradiction.

  Two levels are kept apart. (1) Lean itself: its logic is intuitionistic until the axiom
  `Classical.choice` is used (`Classical.em` is derived from it, Diaconescu's argument); the
  `#print axioms` lines show which theorems use it. (2) A small object calculus: propositional
  formulas, natural deduction without (`Derives false`, NJ) and with (`Derives true`, NK) the
  rule of excluded middle, and a soundness proof for each against a model. Level (2) is what
  shows that a formula is NOT derivable: Lean cannot state "not provable in Lean" about itself.

  Neutral reading: neither verdict says which logic is right. Hilbert's side accepts the
  excluded middle as a law of logic and asks for consistency; Brouwer's side reads "A or not A"
  as a claim to have a proof of A or a refutation of A, and does not assert it for an open
  problem. A0064 and A0065 show what each set of rules derives, and that both are consistent.

  Prior formalization: a machine-checked Kripke countermodel to the excluded middle exists in
  Lean 3 with mathlib (B. Bentzen, D. Chen, H. Guo, "ipl", soundness and completeness of
  intuitionistic propositional logic for Kripke models, file src/completeness/nolem.lean, read:
  two worlds ff below tt, the atom true only at tt, lemma `no_lem`). A0065 reproduces the same
  verdict from an independent encoding (a three-element Heyting chain, whose values are the
  up-sets of that two-world frame), and extends it to double negation elimination and to the
  proof by cases. Searches in classics/README.md.

  Sources (checked 2026-12-07):
  - D. Hilbert, Die Grundlagen der Mathematik, Hamburger Mathematische Einzelschriften 5 (1928),
    Internet Archive, https://archive.org/details/hilbert-1928-die-grundlagen-der-mathematik
    (the passage on the Tertium non datur, quoted above)
  - L. E. J. Brouwer, "De onbetrouwbaarheid der logische principes", Tijdschrift voor
    Wijsbegeerte 2 (1908) 152-158, Dutch text with the English translation of M. van Atten and
    G. Sundholm, https://arxiv.org/abs/1511.01113 (read 2026-12-24; p. 156: the principle demands
    that for every supposed fitting of systems "either the termination or the blockage by
    impossibility, can be constructed"; p. 157: "Zoodat in oneindige systemen het principium
    tertii exclusi vooralsnog niet betrouwbaar is", "in infinite systems the principium tertii
    exclusi is as yet not reliable"; note 9: the method of indirect proof does not depend
    on the principle of contradiction alone). The paper has no formula and does not state double
    negation elimination as a law
  - M. van Atten, "The Development of Intuitionistic Logic", Stanford Encyclopedia of
    Philosophy, Sec. 2.4, https://plato.stanford.edu/entries/intuitionistic-logic-development/
    (on Brouwer 1908; the words "the fact that PEM is not valid does not mean that it is false"
    and the formula "not not (A or not A)" are van Atten's)
  - R. Iemhoff, "Intuitionism in the Philosophy of Mathematics", SEP, Sec. 1 and 3.1-3.2,
    https://plato.stanford.edu/entries/intuitionism/ (BHK interpretation; the excluded middle
    "is no longer valid")
  - J. Moschovakis, "Intuitionistic Logic", SEP, Sec. 1 and 5.1,
    https://plato.stanford.edu/entries/logic-intuitionistic/ (intuitionistic logic as classical
    logic without LEM and DNE; "the Kripke model with K = {k, k', k''}, k < k' and k < k'', and
    with P true only at k', shows that both P or not P and not P or not not P are unprovable")

  Main declarations: A0064 lem_lean, dne_lean, exists_by_cases_lean (VALID, with
  Classical.choice), nk_lem, nk_dne (VALID in NK), nk_sound_bool, nk_consistent (CONSISTENT);
  A0065 nj_sound, nj_not_lem, nj_not_dne, nj_not_by_cases (INVALID, countermodel), nj_not_not_lem
  and not_not_em_lean (VALID, no axiom), exists_of_decided_lean (VALID, no axiom).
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
