/-
  A0056 (was K29) - Hintikka, the performative reading: "I do not exist" is false whenever uttered
  Verdict: VALID: with "whoever utters exists", the sentence "I do not exist" is false in every context of utterance; CONSISTENT: the sentence is true in a context where nobody utters it (not false for logic alone) and the premises have a model with an utterance; INVALID to "the utterer is a substance" (countermodel)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Classics/Cogito.lean of the repository (same statements, same proofs);
  they use no definition from Proofs/Core/.
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE: every premise is declared, its doc comment says what it means.
  Check: `lean classics/snippets/A0056.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
-/

namespace Classics.Cogito

/-! ### A0056 - Hintikka: the performative reading

  `C`: contexts of utterance; `speaker c`: who speaks in c; `E c x`: x exists in the world of
  c (existence is a predicate here, as in A0039 and in the free logic of A0053); `uttered c`: in
  c the speaker asserts the sentence "I do not exist". The sentence uttered in c is true
  iff the speaker of c does not exist in c. -/

/-- The sentence "I do not exist", evaluated in the context c. -/
def IDoNotExist {C B : Type} (E : C -> B -> Prop) (speaker : C -> B) (c : C) : Prop :=
  Not (E c (speaker c))

/-- A0056 (VALID) Premise `utterer_exists`: whoever utters a sentence in a context exists in it
    (Meditation II: "I am, I exist" is "necessarily true whenever it is put forward by me").
    Conclusion: "I do not exist" is false in every context in which it is uttered.
    Hintikka (1962, Sec. 6): uttering it is "existentially inconsistent", the inconsistency is
    "of performatory (performative) character". -/
theorem hintikka_self_defeating {C B : Type} (E : C -> B -> Prop) (speaker : C -> B)
    (uttered : C -> Prop) (utterer_exists : forall c, uttered c -> E c (speaker c)) :
    forall c, uttered c -> Not (IDoNotExist E speaker c) :=
  fun c hc hn => hn (utterer_exists c hc)

/-- A0056 (CONSISTENT) The sentence is not false for logical reasons alone: with the premise in
    force, there is a context in which nobody utters it and it is TRUE (the speaker of that
    context does not exist). Hintikka: "None of them is false for logical reasons alone";
    what is inconsistent is the attempt "to use one of these sentences to make a statement". -/
theorem hintikka_not_logically_false :
    (forall c : Unit, (fun _ => False) c -> (fun (_ : Unit) (_ : Unit) => False) c ((fun _ => ()) c)) /\
    Not ((fun _ => False) ()) /\
    IDoNotExist (fun (_ : Unit) (_ : Unit) => False) (fun _ => ()) () := by
  exact And.intro (fun _ h => h) (And.intro (fun h => h) (fun h => h))

/-- A0056 (CONSISTENT) The premise and an actual utterance have a model: one context, the
    sentence is uttered, the speaker exists. The premise is not satisfied only vacuously. -/
theorem hintikka_premises_consistent :
    (forall c : Unit, (fun _ => True) c -> (fun (_ : Unit) (_ : Unit) => True) c ((fun _ => ()) c)) /\
    (fun _ => True) () := by
  exact And.intro (fun _ _ => trivial) trivial

/-- A0056 (INVALID, to substance) The performance shows that the utterer EXISTS, not that it is
    a substance (link with A0055). Countermodel: one context, the sentence is uttered, the
    speaker exists, and is not a substance; the premise holds and "the speaker is a
    substance" fails. -/
theorem hintikka_not_substance :
    (forall c : Unit, (fun _ => True) c -> (fun (_ : Unit) (_ : Unit) => True) c ((fun _ => ()) c)) /\
    (fun _ => True) () /\
    (fun (_ : Unit) (_ : Unit) => True) () ((fun _ => ()) ()) /\
    Not ((fun (_ : Unit) => False) ((fun _ => ()) ())) := by
  exact And.intro (fun _ _ => trivial) (And.intro trivial (And.intro trivial (fun h => h)))

end Classics.Cogito

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Classics.Cogito.hintikka_self_defeating
#print axioms Classics.Cogito.hintikka_not_logically_false
#print axioms Classics.Cogito.hintikka_premises_consistent
#print axioms Classics.Cogito.hintikka_not_substance
