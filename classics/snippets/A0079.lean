/-
  A0079 (was K52) - Tractatus 6.54: the book by its own criterion of sense
  Verdict: VALID: from the criterion of sense (a proposition has sense only as a picture, 4.06) and "the book's propositions picture nothing" (4.12), every proposition of the book is nonsensical (6.54); INCONSISTENT: with the criterion itself one of the book's propositions and held to be a truth (Preface: "unassailable and definitive"), the self-application pattern of A0061
  Interpretive caveat: Wittgenstein rarely writes premise-conclusion arguments; this is a reconstruction the secondary literature itself gives (SEP "Ludwig Wittgenstein", Sec. 2.4; Diamond 1988; Conant), an interpretive choice, and other readings exist.
  Reading: a verdict says what follows from which premises; it does not say which premises to accept, or who is right.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Wittgenstein.lean of the repository (same statements, same proofs);
  the Core declarations they use are inlined from Proofs/Core/SelfApplication.lean.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0079.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Core.SelfApplication

/-- A thesis in its own scope that claims the status it denies to its scope: False. `norm`:
    no member of `scope` has `status`; `in_scope`: the thesis is a member; `has_status`:
    the thesis has the status. -/
theorem self_application {C : Type} (scope status : C -> Prop) (self : C)
    (norm : forall c, scope c -> Not (status c))
    (in_scope : scope self) (has_status : status self) : False :=
  norm self in_scope has_status

end Core.SelfApplication

namespace Classics.Wittgenstein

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

end Classics.Wittgenstein

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Wittgenstein.book_nonsensical
#print axioms Classics.Wittgenstein.doctrinal_reading_inconsistent
