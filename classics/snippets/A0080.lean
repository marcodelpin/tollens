/-
  A0080 (was K53) - Tractatus 6.54: the ladder, resolute and traditional readings
  Verdict: CONSISTENT: the resolute reading (Diamond, Conant): the book's propositions are elucidations recognized as nonsense and no truth is claimed for them; CONSISTENT: the traditional reading, nonsense that shows what cannot be said, with showing kept apart from truth; INCONSISTENT: what is shown counted as a truth in the sense of 4.06, with 4.06 and 4.1212
  Interpretive caveat: Wittgenstein rarely writes premise-conclusion arguments; this is a reconstruction the secondary literature itself gives (SEP "Ludwig Wittgenstein", Sec. 2.4; Diamond 1988; Conant), an interpretive choice, and other readings exist.
  Reading: a verdict says what follows from which premises; it does not say which premises to accept, or who is right.

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Wittgenstein.lean of the repository (same statements, same proofs);
  they use no definition from Proofs/Core/.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0080.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Classics.Wittgenstein

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Wittgenstein.resolute_model
#print axioms Classics.Wittgenstein.traditional_model
#print axioms Classics.Wittgenstein.ineffable_truth_inconsistent
