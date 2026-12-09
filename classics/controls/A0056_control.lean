/-
  NEGATIVE CONTROL for A0056 (was K29) - Hintikka, the performative reading: "I do not exist" is false whenever uttered

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): "I do not exist" false whenever uttered, without the premise "utterer_exists"; false in every context, uttered or not; the utterer a substance; each has a model or countermodel in the file, same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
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

theorem hintikka_self_defeating_twin {C B : Type} (E : C -> B -> Prop) (speaker : C -> B)
    (uttered : C -> Prop) (utterer_exists : forall c, uttered c -> E c (speaker c)) :
    forall c, uttered c -> Not (IDoNotExist E speaker c) := by
  first | assumption | trivial | grind | solve_by_elim [hintikka_self_defeating] | (apply hintikka_self_defeating <;> assumption)

-- CONTROL A0056.1 hintikka_self_defeating: drop premise "utterer_exists" (hintikka_not_logically_false is a model)
theorem hintikka_control {C B : Type} (E : C -> B -> Prop) (speaker : C -> B)
    (uttered : C -> Prop) :
    forall c, uttered c -> Not (IDoNotExist E speaker c) := by
  first | assumption | trivial | grind | solve_by_elim [hintikka_self_defeating] | (apply hintikka_self_defeating <;> assumption)

-- CONTROL A0056.2 "I do not exist" false in EVERY context, uttered or not (hintikka_not_logically_false is a model)
theorem hintikka_every_context_control {C B : Type} (E : C -> B -> Prop) (speaker : C -> B)
    (uttered : C -> Prop) (utterer_exists : forall c, uttered c -> E c (speaker c)) :
    forall c, Not (IDoNotExist E speaker c) := by
  first | assumption | trivial | grind | solve_by_elim [hintikka_self_defeating] | (apply hintikka_self_defeating <;> assumption)

-- CONTROL A0056.3 the utterer is a substance (hintikka_not_substance is a countermodel)
theorem hintikka_substance_control {C B : Type} (E : C -> B -> Prop) (speaker : C -> B)
    (uttered : C -> Prop) (Substance : B -> Prop)
    (utterer_exists : forall c, uttered c -> E c (speaker c)) :
    forall c, uttered c -> Substance (speaker c) := by
  first | assumption | trivial | grind | solve_by_elim [hintikka_self_defeating] | (apply hintikka_self_defeating <;> assumption)

end Classics.Cogito
