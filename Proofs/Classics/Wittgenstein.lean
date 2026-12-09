import Proofs.Core.Verdicts
import Proofs.Core.Sufficiency
import Proofs.Core.SelfApplication
import Proofs.Core.Paraconsistent

/-
  Classic arguments - Wittgenstein: the Tractatus and its ladder (1921), the 1939 lectures with
  Turing on contradiction, rule-following as Kripke reads it (1982), the private language
  argument (Philosophical Investigations, 1953).

  INTERPRETIVE CAVEAT. Wittgenstein rarely writes premise-conclusion arguments; the later work
  says it does not advance theses at all. Only the reconstructions that the secondary
  literature itself gives are formalized here, each is cited, and each is an interpretive
  choice: other readings exist and are named.
  - A0079-A0080 follow the SEP account of the "traditional" and "resolute" readings of the
    Tractatus (SEP "Ludwig Wittgenstein", Sec. 2.4) and Diamond's "Throwing Away the Ladder"
    (1988) as quoted by Boongaling (2020). The self-application objection is the shape that
    discussion gives 6.54; Wittgenstein's text states the premises (4.003, 4.06, 4.12, 6.53,
    6.54) and the Preface states that "the truth of the thoughts communicated here seems to
    me unassailable and definitive".
  - A0081-A0082 follow the reconstructions of the 1939 exchange by Berg Matthiasson (2020) and
    Vanrie (2024), which quote the lecture notes (ed. Diamond, 1976). The notes are students'
    notes, not Wittgenstein's or Turing's own text.
  - A0083-A0084 formalize Kripke's sceptical argument as Kripke states it (1982, ch. 2). Whether it
    is Wittgenstein's argument is disputed (SEP "Ludwig Wittgenstein", Sec. 3.5; SEP "Private
    Language", Sec. 4): Kripke presents it as "Wittgenstein's argument as it struck Kripke".
  - A0085-A0086 formalize the reading SEP "Private Language" (Sec. 3.3) calls Orthodox, summarized
    there through Kenny: "where correction is impossible, talk of correctness is out of
    place". The authors of that entry reject the Orthodox reading; Kenny and others read the
    argument as being about meaning, not memory.

  Neutral reading: a verdict says what follows from which premises. It does not say which
  reading of Wittgenstein is right, whether there are true contradictions, whether anyone
  means plus, or whether a private language is possible.
-/

namespace Classics.Wittgenstein

open Core.Sufficiency
open Core.Paraconsistent

/-! ### A0079 - The Tractatus by its own criterion of sense

  `C`: sentences. `pictures c`: c is a picture of a possible state of affairs (4.01, 4.06).
  `sensical c`: c has sense. `true_ c`: c is true, in the sense of 4.06. `in_book c`: c is one
  of the propositions of the Tractatus. `crit`: the book's own statement of the criterion of
  sense (4.06), which is one of its propositions. -/

/-- A0079 (VALID) 6.54 from the book's premises. `criterion`: a proposition has sense only if it
    is a picture of a possible state of affairs ("A proposition can be true or false only in
    virtue of being a picture of reality", 4.06; 4.003, 6.53); `book_not_pictures`: the book's
    propositions picture no state of affairs, they speak of the logical form that
    propositions "cannot represent" (4.12) and of the world as a whole. Then every
    proposition of the book is nonsensical: "anyone who understands me eventually recognizes
    them as nonsensical" (6.54). -/
theorem book_nonsensical {C : Type} (sensical pictures in_book : C -> Prop)
    (criterion : forall c, sensical c -> pictures c)
    (book_not_pictures : forall c, in_book c -> Not (pictures c)) :
    forall c, in_book c -> Not (sensical c) :=
  fun c hb hs => book_not_pictures c hb (criterion c hs)

/-- A0079 (INCONSISTENT) The doctrinal reading. Add: `truth_needs_sense` (4.06: only a picture,
    so only a proposition with sense, is true or false); `crit_in_book`: the criterion is one
    of the book's propositions; `crit_true`: the criterion is a truth ("the truth of the
    thoughts communicated here seems to me unassailable and definitive", Preface). The
    criterion, applied to itself, is nonsensical, so not true: False (Core
    `self_application`, the pattern of A0061). -/
theorem doctrinal_reading_inconsistent {C : Type} (sensical pictures in_book true_ : C -> Prop)
    (crit : C)
    (criterion : forall c, sensical c -> pictures c)
    (book_not_pictures : forall c, in_book c -> Not (pictures c))
    (truth_needs_sense : forall c, true_ c -> sensical c)
    (crit_in_book : in_book crit) (crit_true : true_ crit) : False :=
  Core.SelfApplication.self_application in_book sensical crit
    (book_nonsensical sensical pictures in_book criterion book_not_pictures)
    crit_in_book (truth_needs_sense crit crit_true)

/-! ### A0080 - The ladder: the resolute and the traditional readings

  Same vocabulary. `elucidates c`: c is used as a step, to be recognized as nonsense ("My
  propositions serve as elucidations", 6.54). `shows c`: c shows something that cannot be
  said (4.1212, 6.522). Two sentences in the models: `true` (a proposition of natural
  science, 6.53) and `false` (the criterion, a proposition of the book). -/

/-- A0080 (CONSISTENT) The resolute reading (Diamond 1988, Conant): the book's propositions are
    elucidations, recognized as nonsense, and no truth is claimed for them; "to throw the
    ladder away is ... to be taken to be real nonsense" (Diamond, via Boongaling 2020). The
    criterion, "the book does not picture", "truth needs sense", the criterion in the book
    all hold; the criterion elucidates and is not true; a proposition of natural science is
    true. What fails is `crit_true`. -/
theorem resolute_model :
    let pictures := fun (x : Bool) => x = true
    let sensical := fun (x : Bool) => x = true
    let true_ := fun (x : Bool) => x = true
    let in_book := fun (x : Bool) => x = false
    let elucidates := fun (x : Bool) => x = false
    (forall c, sensical c -> pictures c) /\ (forall c, in_book c -> Not (pictures c)) /\
    (forall c, true_ c -> sensical c) /\ in_book false /\ elucidates false /\
    Not (true_ false) /\ true_ true :=
  And.intro (fun _ h => h) (And.intro (fun _ hb hp => Bool.noConfusion (hb.symm.trans hp))
    (And.intro (fun _ h => h) (And.intro rfl (And.intro rfl (And.intro Bool.noConfusion rfl)))))

/-- A0080 (CONSISTENT) The traditional reading (SEP Sec. 2.4: the book's nonsense points at
    "the unsayable"): the book's propositions are nonsensical and show what cannot be said;
    "what can be shown, cannot be said" (4.1212). Kept apart from truth in the sense of 4.06,
    showing is consistent with the criterion. -/
theorem traditional_model :
    let pictures := fun (x : Bool) => x = true
    let sensical := fun (x : Bool) => x = true
    let true_ := fun (x : Bool) => x = true
    let in_book := fun (x : Bool) => x = false
    let shows := fun (x : Bool) => x = false
    (forall c, sensical c -> pictures c) /\ (forall c, in_book c -> Not (pictures c)) /\
    (forall c, true_ c -> sensical c) /\ (forall c, shows c -> Not (sensical c)) /\
    in_book false /\ shows false :=
  And.intro (fun _ h => h) (And.intro (fun _ hb hp => Bool.noConfusion (hb.symm.trans hp))
    (And.intro (fun _ h => h) (And.intro (fun _ hs hp => Bool.noConfusion (hs.symm.trans hp))
      (And.intro rfl rfl))))

/-- A0080 (INCONSISTENT) What is shown cannot be a truth in the sense of 4.06. `shown_true`:
    some sentence shows and is true; `truth_needs_sense` (4.06) and `shown_unsayable`
    (4.1212) exclude it. This is the step Diamond calls "chickening out" when the reading
    keeps "something out there in reality that we gesture at". -/
theorem ineffable_truth_inconsistent {C : Type} (sensical true_ shows : C -> Prop)
    (truth_needs_sense : forall c, true_ c -> sensical c)
    (shown_unsayable : forall c, shows c -> Not (sensical c))
    (shown_true : exists c, shows c /\ true_ c) : False := by
  cases shown_true with
  | intro c h => exact shown_unsayable c h.1 (truth_needs_sense c h.2)

/-! ### A0081 - Turing: the bridge and the hidden contradiction (1939)

  `S`: sentences of a calculus; `D s`: s is derivable in it; `neg`: negation; `or_`:
  disjunction; `holds s`: s is true of the world the calculus is applied to (the bridge). -/

/-- A0081 (VALID) Classical explosion: from p and not p, any q, "the bridge stands" included
    (Core `inconsistent_entails`). "From a contradiction everything would follow" (LFM 209,
    as Wittgenstein states the objection). -/
theorem turing_explosion (p bridge : Prop) (hp : p) (hnp : Not p) : bridge :=
  Core.Verdicts.inconsistent_entails (claims := p /\ Not p) (fun h => h.2 h.1) bridge
    (And.intro hp hnp)

/-- A0081 (VALID) Turing's objection that the ex falso rule cannot simply be dropped (LFM 220,
    as reported by Berg Matthiasson 2020): with disjunction introduction (`or_intro`) and
    disjunctive syllogism (`ds`), any q is derivable from p and not p. The derivation is C. I.
    Lewis's. -/
theorem lewis_explosion {S : Type} (D : S -> Prop) (neg : S -> S) (or_ : S -> S -> S)
    (or_intro : forall p q, D p -> D (or_ p q))
    (ds : forall p q, D (or_ p q) -> D (neg p) -> D q) :
    forall p q, D p -> D (neg p) -> D q :=
  fun p q hp hnp => ds p q (or_intro p q hp) hnp

/-- A0081 (VALID) The bridge (LFM 211: "The real harm will not come in unless there is an
    application, in which case a bridge may fall down"). `explosive`: the calculus derives
    anything from a sentence and its negation; `hidden`: it derives some c and not c, whether
    or not anyone has noticed; `wrong`: some sentence about the bridge is false. Then the
    calculus derives a falsehood: whoever builds on everything derivable builds on it. -/
theorem hidden_contradiction_unsound {S : Type} (D holds : S -> Prop) (neg : S -> S)
    (explosive : forall p q, D p -> D (neg p) -> D q)
    (c : S) (hidden : D c /\ D (neg c))
    (wrong : S) (wrong_false : Not (holds wrong)) :
    exists q, D q /\ Not (holds q) :=
  Exists.intro wrong (And.intro (explosive c wrong hidden.1 hidden.2) wrong_false)

/-! ### A0082 - Wittgenstein: "don't draw any conclusions from a contradiction"

  The calculus read in LP (Core): `D s` is "s is designated". A sentence about the
  contradiction gets the value `b`; the false sentence about the bridge gets `f`. -/

/-- A0082 (CONSISTENT) "Well then, don't draw any conclusions from a contradiction; make that a
    rule" (LFM 209). In LP a sentence and its negation are designated and the false bridge
    sentence is not: the explosive premise of A0081 fails (Core `glut_without_explosion`). -/
theorem contradiction_without_triviality :
    LP.designated LP.b /\ LP.designated (LP.neg LP.b) /\ Not (LP.designated LP.f) /\
    Not (forall p q : LP, LP.designated p -> LP.designated (LP.neg p) -> LP.designated q) :=
  And.intro glut_without_explosion.1 (And.intro glut_without_explosion.2.1
    (And.intro glut_without_explosion.2.2
      (fun h => glut_without_explosion.2.2
        (h LP.b LP.f glut_without_explosion.1 glut_without_explosion.2.1))))

/-- A0082 (CONSISTENT) Lewis's route is blocked in LP: disjunction introduction holds and
    disjunctive syllogism fails (Core `disj_intro`, `disjunctive_syllogism_fails`). The
    "standard response" to Turing's first objection, "the possibility of paraconsistent logics
    that are well-behaved in this respect" (Berg Matthiasson 2020). -/
theorem lewis_route_blocked :
    (forall p q : LP, LP.designated p -> LP.designated (LP.disj p q)) /\
    Not (forall p q : LP, LP.designated (LP.disj p q) -> LP.designated (LP.neg p) ->
      LP.designated q) :=
  And.intro disj_intro
    (fun h => disjunctive_syllogism_fails.2.2
      (h LP.b LP.f disjunctive_syllogism_fails.1 disjunctive_syllogism_fails.2.1))

/-- A0082 (VALID) Where there is no contradiction, nothing changes: a sentence that is not `b`
    is never designated together with its negation (Core `no_glut_no_contradiction`). -/
theorem classical_where_consistent (p : LP) (no_glut : Not (p = LP.b))
    (hp : LP.designated p) (hnp : LP.designated (LP.neg p)) : False :=
  no_glut_no_contradiction p no_glut hp hnp

/-! ### A0083 - Kripke's sceptic: plus and quus

  A function on numbers is `Nat -> Nat -> Nat`. A record of past use is a finite list of
  computations `(x, y, z)`: asked "x + y", the answer was z. `Fits f r`: f gives every answer
  of r. `means f`: by "plus" the speaker means f. -/

/-- Kripke's quus: "x quus y = x + y, if x, y < 57; = 5 otherwise" (1982, p. 9). -/
def quus (x y : Nat) : Nat := if x < 57 /\ y < 57 then x + y else 5

/-- f gives every answer of the record. -/
def Fits (f : Nat -> Nat -> Nat) : List (Prod Nat (Prod Nat Nat)) -> Prop
  | [] => True
  | (x, y, z) :: rest => f x y = z /\ Fits f rest

/-- A number above every argument in the record. -/
def bound : List (Prod Nat (Prod Nat Nat)) -> Nat
  | [] => 0
  | (x, y, _) :: rest => x + y + 1 + bound rest

/-- The quus-like deviant of f: f below n, something else from n on. -/
def deviant (f : Nat -> Nat -> Nat) (n : Nat) : Nat -> Nat -> Nat :=
  fun x y => if x < n /\ y < n then f x y else f x y + 1

/-- A0083 (VALID) Plus and quus agree on every computation with numbers below 57 ("All, we
    have supposed, involved numbers smaller than 57", p. 8). -/
theorem plus_quus_agree (x y : Nat) (hx : x < 57) (hy : y < 57) : x + y = quus x y := by
  unfold quus
  split
  next => rfl
  next h => exact absurd (And.intro hx hy) h

/-- A0083 (VALID) They differ on 68 + 57: 125 against 5. -/
theorem plus_quus_differ : 68 + 57 = 125 /\ quus 68 57 = 5 := by decide

/-- The deviant fits every record that f fits, if the bound is not exceeded. -/
theorem fits_deviant (f : Nat -> Nat -> Nat) (n : Nat) :
    forall r : List (Prod Nat (Prod Nat Nat)), bound r <= n -> Fits f r -> Fits (deviant f n) r
  | [], _, _ => trivial
  | (x, y, z) :: rest, hb, hf => by
    have hb' : x + y + 1 + bound rest <= n := hb
    have hx : x < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right x y))
      (Nat.le_trans (Nat.le_add_right _ _) hb')
    have hy : y < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left y x))
      (Nat.le_trans (Nat.le_add_right _ _) hb')
    have hr : bound rest <= n := Nat.le_trans (Nat.le_add_left _ _) hb'
    refine And.intro ?_ (fits_deviant f n rest hr hf.2)
    show (if x < n /\ y < n then f x y else f x y + 1) = z
    split
    next => exact hf.1
    next h => exact absurd (And.intro hx hy) h

/-- A0083 (VALID) Every finite record of past use that fits a function fits two functions that differ beyond it:
    for every f that fits r there is a g that fits r and differs from f. "In the past I gave
    myself only a finite number of examples instantiating this function" (p. 8). -/
theorem finite_record_underdetermines (f : Nat -> Nat -> Nat) (r : List (Prod Nat (Prod Nat Nat)))
    (hf : Fits f r) :
    exists g : Nat -> Nat -> Nat, Fits g r /\ Not (g (bound r) (bound r) = f (bound r) (bound r)) :=
  Exists.intro (deviant f (bound r)) (And.intro (fits_deviant f (bound r) r (Nat.le_refl _) hf)
    (by
      show Not ((if bound r < bound r /\ bound r < bound r then f (bound r) (bound r)
        else f (bound r) (bound r) + 1) = f (bound r) (bound r))
      split
      next h => exact absurd h.1 (Nat.lt_irrefl _)
      next => exact Nat.succ_ne_self _))

/-- A0083 (VALID) The sceptical conclusion, with the premise it needs named. `fidelity`: what
    the speaker means fits the record of past use (Kripke grants that past computations were
    accurate, p. 11); `reduction`: meaning is fixed by that record, so whatever fits the
    record equally well is equally meant (the premise that meaning facts reduce to past use;
    with dispositions, see A0084); `uniqueness`: by "plus" one means at most one function. Then
    the speaker means no function: "There can be no fact as to what I mean by 'plus'"
    (p. 21). -/
theorem sceptical_conclusion (means : (Nat -> Nat -> Nat) -> Prop) (r : List (Prod Nat (Prod Nat Nat)))
    (fidelity : forall f, means f -> Fits f r)
    (reduction : forall f g, means f -> Fits g r -> means g)
    (uniqueness : forall f g, means f -> means g -> forall x y, f x y = g x y) :
    forall f, Not (means f) := by
  intro f hf
  cases finite_record_underdetermines f r (fidelity f hf) with
  | intro g hg => exact hg.2 (uniqueness g f (reduction f g hf hg.1) hf _ _)

/-! ### A0084 - Replies to the sceptic

  The record is Kripke's: only small numbers, here the single computation 2 + 3 = 5. -/

/-- A0084 (CONSISTENT) Meaning as a fact of its own, not reduced to the record ("a state even
    more sui generis", which Kripke considers and finds "desperate", p. 51): the speaker
    means plus, fidelity and uniqueness hold, quus fits the record and is not meant. What
    fails is `reduction`. -/
theorem primitive_meaning_model :
    let means := fun (f : Nat -> Nat -> Nat) => forall x y, f x y = x + y
    (forall f, means f -> Fits f [(2, 3, 5)]) /\
    (forall f g, means f -> means g -> forall x y, f x y = g x y) /\
    means (fun x y => x + y) /\ Fits quus [(2, 3, 5)] /\ Not (means quus) :=
  And.intro (fun _ hf => And.intro (hf 2 3) trivial)
    (And.intro (fun _ _ hf hg x y => (hf x y).trans (hg x y).symm)
      (And.intro (fun _ _ => rfl) (And.intro (And.intro rfl trivial)
        (fun h => absurd (h 68 57) (by decide)))))

/-- A0084 (CONSISTENT) The dispositional reply (pp. 22-26): meaning reduces to a disposition
    that answers every query, here the total disposition `x + y`. Reduction to the
    disposition, fidelity and uniqueness hold and plus is meant. Kripke's answer, "not only my
    actual performance, but also the totality of my dispositions, is finite" (p. 26), turns
    the disposition back into a finite record, and A0083 applies again. -/
theorem dispositional_model :
    let means := fun (f : Nat -> Nat -> Nat) => forall x y, f x y = x + y
    (forall f g, means f -> (forall x y, g x y = x + y) -> means g) /\
    (forall f, means f -> Fits f [(2, 3, 5)]) /\
    (forall f g, means f -> means g -> forall x y, f x y = g x y) /\
    means (fun x y => x + y) :=
  And.intro (fun _ _ _ hg => hg)
    (And.intro (fun _ hf => And.intro (hf 2 3) trivial)
      (And.intro (fun _ _ hf hg x y => (hf x y).trans (hg x y).symm) (fun _ _ => rfl)))

/-! ### A0085 - The private language argument, Orthodox reading

  `R`: candidate rules for the use of a sign; `private_ r`: r governs a sign for "what only the
  speaker can know - to his immediate private sensations" (PI 243); `check r`: there is a way
  to check one's following of r that is independent of the impression of following it;
  `S`: occasions of use; `seems r s`: on s it seems to the speaker that she follows r;
  `follows r s`: she does. -/

/-- A0085 (VALID) The argument with the criterion of correctness. `needs_check`: a rule needs a
    possible check independent of the impression of following it ("justification consists in
    appealing to an independent authority", PI 265); `diary`: a private sensation diary offers
    none ("in the present case, I have no criterion of correctness", PI 258). Then no private
    rule. Core `Sufficient`. -/
theorem private_language_argument {R : Type} (rule private_ check : R -> Prop)
    (needs_check : Sufficient rule check)
    (diary : forall r, private_ r -> Not (check r)) :
    forall r, private_ r -> Not (rule r) :=
  fun r hp hr => diary r hp (needs_check r hr)

/-- A0085 (VALID) The same with PI 202. `distinction`: for a rule there can be an occasion on
    which it seems to one that one follows it and one does not ("to think one is following a
    rule is not to follow a rule"); `whatever_seems`: in the private case "whatever is going
    to seem correct to me is correct" (PI 258). Then no private rule: "otherwise, thinking
    one was following a rule would be the same thing as following it" (PI 202). -/
theorem pi202_no_private_rule {R S : Type} (rule private_ : R -> Prop)
    (seems follows : R -> S -> Prop)
    (distinction : forall r, rule r -> exists s, seems r s /\ Not (follows r s))
    (whatever_seems : forall r, private_ r -> forall s, seems r s -> follows r s) :
    forall r, private_ r -> Not (rule r) := by
  intro r hp hr
  cases distinction r hr with
  | intro s hs => exact hs.2 (whatever_seems r hp s hs.1)

/-! ### A0086 - The Cartesian reply

  One rule, private (the diary sign), one occasion. -/

/-- A0086 (CONSISTENT) The Cartesian reply: "I can infallibly avoid error if I confine my
    judgments to my immediate sensations" (SEP "Private Language", Sec. 2, on Descartes,
    Principles I, 9). A private rule with no independent check, where seeming to follow is
    following: `diary` and `whatever_seems` hold; `needs_check` and `distinction` fail, and
    the rule is a rule. The cogito pages (A0053) rest on the same first-person access. -/
theorem cartesian_model :
    let rule := fun (_ : Unit) => True
    let private_ := fun (_ : Unit) => True
    let check := fun (_ : Unit) => False
    let seems := fun (_ _ : Unit) => True
    let follows := fun (_ _ : Unit) => True
    (forall r, private_ r -> Not (check r)) /\
    (forall r, private_ r -> forall s, seems r s -> follows r s) /\
    private_ () /\ rule () :=
  And.intro (fun _ _ h => h) (And.intro (fun _ _ _ _ => trivial) (And.intro trivial trivial))

/-- A0086 (CONSISTENT) The other critics' route (Kenny, reported in SEP Sec. 3.3: "sought to show
    that checking is possible in the private case too"): a private rule with a check, for
    instance a second memory. `needs_check` holds, `diary` fails. PI 265 answers that such a
    check "must now actually call forth the correct memory" ("As if someone were to buy
    several copies of today's morning paper"); that answer is not formalized. -/
theorem private_check_model :
    let rule := fun (_ : Unit) => True
    let private_ := fun (_ : Unit) => True
    let check := fun (_ : Unit) => True
    Sufficient rule check /\ private_ () /\ rule () :=
  And.intro (fun _ _ => trivial) (And.intro trivial trivial)

end Classics.Wittgenstein
