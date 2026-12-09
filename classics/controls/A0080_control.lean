/-
  NEGATIVE CONTROL for A0080 (was K53) - Tractatus 6.54: the ladder, resolute and traditional readings

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): in the resolute model, the criterion true ("crit_true", the doctrinal premise); in the traditional model, the shown sentence with sense; ineffable_truth_inconsistent without "shown_unsayable" and without "truth_needs_sense"; same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Classics.Wittgenstein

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

theorem resolute_model_twin :
    let pictures := fun (x : Bool) => x = true
    let sensical := fun (x : Bool) => x = true
    let true_ := fun (x : Bool) => x = true
    let in_book := fun (x : Bool) => x = false
    let elucidates := fun (x : Bool) => x = false
    (forall c, sensical c -> pictures c) /\ (forall c, in_book c -> Not (pictures c)) /\
    (forall c, true_ c -> sensical c) /\ in_book false /\ elucidates false /\
    Not (true_ false) /\ true_ true := by
  first | assumption | trivial | grind | solve_by_elim [resolute_model] | (apply resolute_model <;> assumption)

theorem traditional_model_twin :
    let pictures := fun (x : Bool) => x = true
    let sensical := fun (x : Bool) => x = true
    let true_ := fun (x : Bool) => x = true
    let in_book := fun (x : Bool) => x = false
    let shows := fun (x : Bool) => x = false
    (forall c, sensical c -> pictures c) /\ (forall c, in_book c -> Not (pictures c)) /\
    (forall c, true_ c -> sensical c) /\ (forall c, shows c -> Not (sensical c)) /\
    in_book false /\ shows false := by
  first | assumption | trivial | grind | solve_by_elim [traditional_model] | (apply traditional_model <;> assumption)

theorem ineffable_truth_inconsistent_twin {C : Type} (sensical true_ shows : C -> Prop)
    (truth_needs_sense : forall c, true_ c -> sensical c)
    (shown_unsayable : forall c, shows c -> Not (sensical c))
    (shown_true : exists c, shows c /\ true_ c) : False := by
  first | assumption | trivial | grind | solve_by_elim [ineffable_truth_inconsistent] | (apply ineffable_truth_inconsistent <;> assumption)

-- CONTROL A0080.1 the doctrinal premise "crit_true", in the model of resolute_model
theorem crit_true_in_resolute_model_control :
    let true_ := fun (x : Bool) => x = true
    true_ false := by
  first | assumption | trivial | grind | solve_by_elim [resolute_model] | (apply resolute_model <;> assumption)

-- CONTROL A0080.2 the shown sentence has sense, in the model of traditional_model
theorem shown_sensical_control :
    let sensical := fun (x : Bool) => x = true
    sensical false := by
  first | assumption | trivial | grind | solve_by_elim [traditional_model] | (apply traditional_model <;> assumption)

-- CONTROL A0080.3 ineffable_truth_inconsistent: drop premise "shown_unsayable" (4.1212)
theorem shown_unsayable_control {C : Type} (sensical true_ shows : C -> Prop)
    (truth_needs_sense : forall c, true_ c -> sensical c)
    (shown_true : exists c, shows c /\ true_ c) : False := by
  first | assumption | trivial | grind | solve_by_elim [ineffable_truth_inconsistent] | (apply ineffable_truth_inconsistent <;> assumption)

-- CONTROL A0080.4 ineffable_truth_inconsistent: drop premise "truth_needs_sense" (4.06)
theorem truth_needs_sense_control {C : Type} (sensical true_ shows : C -> Prop)
    (shown_unsayable : forall c, shows c -> Not (sensical c))
    (shown_true : exists c, shows c /\ true_ c) : False := by
  first | assumption | trivial | grind | solve_by_elim [ineffable_truth_inconsistent] | (apply ineffable_truth_inconsistent <;> assumption)

end Classics.Wittgenstein
