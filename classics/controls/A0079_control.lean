/-
  NEGATIVE CONTROL for A0079 (was K52) - Tractatus 6.54: the book by its own criterion of sense

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): doctrinal_reading_inconsistent without "crit_true" (resolute_model, A0080, is a model) and without "book_not_pictures"; book_nonsensical without "criterion"; same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

theorem book_nonsensical_twin {C : Type} (sensical pictures in_book : C -> Prop)
    (criterion : forall c, sensical c -> pictures c)
    (book_not_pictures : forall c, in_book c -> Not (pictures c)) :
    forall c, in_book c -> Not (sensical c) := by
  first | assumption | trivial | grind | solve_by_elim [book_nonsensical] | (apply book_nonsensical <;> assumption)

theorem doctrinal_reading_inconsistent_twin {C : Type} (sensical pictures in_book true_ : C -> Prop)
    (crit : C)
    (criterion : forall c, sensical c -> pictures c)
    (book_not_pictures : forall c, in_book c -> Not (pictures c))
    (truth_needs_sense : forall c, true_ c -> sensical c)
    (crit_in_book : in_book crit) (crit_true : true_ crit) : False := by
  first | assumption | trivial | grind | solve_by_elim [doctrinal_reading_inconsistent] | (apply doctrinal_reading_inconsistent <;> assumption)

-- CONTROL A0079.1 doctrinal_reading_inconsistent: drop premise "crit_true" (resolute_model, A0080, is a model)
theorem crit_true_control {C : Type} (sensical pictures in_book true_ : C -> Prop)
    (crit : C)
    (criterion : forall c, sensical c -> pictures c)
    (book_not_pictures : forall c, in_book c -> Not (pictures c))
    (truth_needs_sense : forall c, true_ c -> sensical c)
    (crit_in_book : in_book crit) : False := by
  first | assumption | trivial | grind | solve_by_elim [doctrinal_reading_inconsistent] | (apply doctrinal_reading_inconsistent <;> assumption)

-- CONTROL A0079.2 doctrinal_reading_inconsistent: drop premise "book_not_pictures" (the criterion could picture)
theorem book_not_pictures_control {C : Type} (sensical pictures in_book true_ : C -> Prop)
    (crit : C)
    (criterion : forall c, sensical c -> pictures c)
    (truth_needs_sense : forall c, true_ c -> sensical c)
    (crit_in_book : in_book crit) (crit_true : true_ crit) : False := by
  first | assumption | trivial | grind | solve_by_elim [doctrinal_reading_inconsistent] | (apply doctrinal_reading_inconsistent <;> assumption)

-- CONTROL A0079.3 book_nonsensical: drop premise "criterion" (sense without picturing)
theorem criterion_control {C : Type} (sensical pictures in_book : C -> Prop)
    (book_not_pictures : forall c, in_book c -> Not (pictures c)) :
    forall c, in_book c -> Not (sensical c) := by
  first | assumption | trivial | grind | solve_by_elim [book_nonsensical] | (apply book_nonsensical <;> assumption)

end Classics.Wittgenstein
