import Proofs.Core.SelfApplication

/-
  Classic arguments - Nietzsche: the eternal recurrence as a cosmological argument (Nachlass
  1881-1888, The Will to Power par. 1066) and Simmel's counterexample (1907); the genealogy
  of morals and the genetic fallacy; perspectivism ("there are no facts, only
  interpretations", Nachlass 1886-87, The Will to Power par. 481) and the self-refutation
  objection.

  INTERPRETIVE CAVEAT. Most of Nietzsche is not written as premise-conclusion arguments, and
  much of it is deliberately not. Only claims that the secondary literature itself
  reconstructs as arguments are formalized here, in the shape that literature gives them;
  each reconstruction is an interpretive choice and other readings exist:
  - A0059: the cosmological reading of the recurrence is the reading of the notes (WP 1066) and
    of the early reception (Simmel, Heidegger, Loewith); since Nehamas (1985) many commentators
    read it instead as a practical thought experiment (Gay Science 341 is a hypothesis: "What
    if a demon ..."), to which no verdict here applies (SEP "Friedrich Nietzsche", Sec. 6.3).
  - A0060: whether the Genealogy argues from origin to invalidity at all is contested, and no
    text read here gives it that step. Nietzsche himself finds the step in earlier historians
    of morality and says the origin does not settle the worth (Gay Science 345); Leiter
    (2002) reads origin as evidence of a morality's effects; Kail (2011) as undermining the
    reliability of moral beliefs; Geuss (1994) and Srinivasan (2019) give readings on which
    no such inference is intended.
  - A0061: whether Nietzsche held the strong thesis is contested (Clark 1990 argues he gave up
    the denial of truth; Hales and Welshon 2000 exempt some of his claims; Nehamas reads
    perspectivism as the claim that any view might be false). A0061 shows only which reading is
    self-refuting.

  Prior formalization: A0059 has a machine-checked predecessor. D. Arrowood,
  "nietzsche-lean-eternal-return" (Lean 4 with Mathlib, GitHub, commits of 5-6 December 2026,
  https://github.com/drewarrowood/nietzsche-lean-eternal-return) proves that on a finite type
  every orbit of a map is eventually periodic, and gives `Nat.succ` and the constant map on
  Bool as countermodels when finiteness or reversibility is dropped. The encoding here is
  independent (core Lean, no Mathlib, an explicit pigeonhole proof) and agrees on both
  verdicts. A later one, MARKUS-LEARNING/eternal-recurrence (Lean 4 with Mathlib, first commit
  of 12 December 2026, https://github.com/MARKUS-LEARNING/eternal-recurrence, read on
  2026-12-22), takes time without beginning or end and derives that every state returns. No
  machine-checked formalization of A0060 or A0061 was found (searches in classics/README.md).

  Sources (checked 2026-12-07):
  - F. Nietzsche, The Joyful Wisdom (Die froehliche Wissenschaft, 1882/1887), par. 341 ("The
    Heaviest Burden") and par. 345 ("Morality as a Problem"), tr. T. Common, Project Gutenberg
    eBook 52881, https://www.gutenberg.org/ebooks/52881
  - F. Nietzsche, The Will to Power, Books III and IV, par. 481 and par. 1066 (notes of
    1886-1888), tr. A. M. Ludovici, Project Gutenberg eBook 52915,
    https://www.gutenberg.org/ebooks/52915 (481: "facts are precisely what is lacking, all
    that exists consists of interpretations"; 1066: "a calculable number of combinations ...
    every possible combination must once have been realised ... an infinite number of times")
  - F. Nietzsche, Beyond Good and Evil (1886), par. 22, tr. H. Zimmern, Project Gutenberg
    eBook 4363, https://www.gutenberg.org/ebooks/4363 ("Granted that this also is only
    interpretation ... well, so much the better")
  - F. Nietzsche, The Genealogy of Morals (1887), preface, par. 6, tr. H. B. Samuel, Project
    Gutenberg eBook 52319, https://www.gutenberg.org/ebooks/52319
  - G. Simmel, Schopenhauer und Nietzsche (Leipzig 1907), pp. 250-251 and note, Internet
    Archive, https://archive.org/details/schopenhauerundn00simm (three equal wheels, the second
    twice as fast as the first, the third at 1/pi of its speed: "die Lage der drei Punkte, von
    der die Bewegung angehoben hat, kann in alle Ewigkeit nicht wiederkehren")
  - W. Kaufmann, Nietzsche: Philosopher, Psychologist, Antichrist (4th ed. 1974), ch. 11,
    p. 327, Internet Archive, https://archive.org/details/nietzschephiloso00kauf ("Simmel has
    offered a very elegant refutation of Nietzsche's attempted proof")
  - R. L. Anderson, "Friedrich Nietzsche", Stanford Encyclopedia of Philosophy, Sec. 6.2-6.3,
    https://plato.stanford.edu/entries/nietzsche/
  - M. Clark, Nietzsche on Truth and Philosophy (Cambridge 1990), pp. 3 and 151-158 (the
    problem of self-reference), https://doi.org/10.1017/CBO9780511624728
  - A. Srinivasan, "Genealogy, Epistemology and Worldmaking", Proceedings of the Aristotelian
    Society 119 (2019) 127-156, https://doi.org/10.1093/arisoc/aoz009; read on
    2026-12-24 in the accepted manuscript, whose section numbers are used here,
    https://ora.ox.ac.uk/objects/uuid:9c45952e-b00f-4da7-8059-3893116bf999 (Sec. 1, the genetic
    fallacy, on Xenophanes; Sec. 5, Kail's and Geuss's readings of the Genealogy)
  - B. Leiter, Nietzsche on Morality (2002), pp. 177-178, as quoted in J. Metzger, Nature and
    the Moral Evolution of Humanity in Nietzsche's "On the Genealogy of Morals" (thesis,
    University of Toronto, 2010), p. 15,
    https://utoronto.scholaris.ca/bitstreams/4f745c9c-9f13-490d-aefb-1ac26324f356/download

  Main declarations: A0059 pigeonhole, recurrence (VALID), recurrence_forever (VALID),
  infinite_states_no_recurrence (INVALID), simmel_three_wheels (INVALID),
  present_need_not_return (INVALID); A0060 genealogy_invalid (countermodel),
  genealogy_valid_with_bridge, genealogy_valid_via_effects, genealogy_epistemic (VALID),
  debunked_may_be_valid (countermodel); A0061 strong_perspectivism_inconsistent
  (INCONSISTENT), strong_without_truth_claim (model), weak_perspectivism_consistent (CONSISTENT),
  weak_claimed_absolutely_inconsistent (INCONSISTENT).
-/

namespace Classics.Nietzsche

/-! ### A0059 - The eternal recurrence: finitely many states, infinite time

  The note WP 1066: if the universe is "a definite quantity of energy, a definite number of
  centres of energy", it must go through "a calculable number of combinations"; in infinite
  time every combination recurs, and since "every one of these combinations would determine
  the whole series in the same order", the series is circular. Encoding: `S` the states of
  the world, `f` the deterministic law (the next state), `orbit f x n` the state after n
  steps from x. Time is the natural numbers: infinitely many steps. -/

/-- The state after n steps from x under the law f. -/
def orbit {S : Type} (f : S -> S) (x : S) : Nat -> S
  | 0 => x
  | n + 1 => f (orbit f x n)

/-- Finitely many states: an injective code of the states into {0, ..., n - 1}. -/
def FinitelyManyStates (S : Type) : Prop :=
  exists (n : Nat) (code : S -> Nat), (forall s, code s < n) /\ (forall s t, code s = code t -> s = t)

/-- Bounded search: either some i <= n has g i = v, or none does. -/
theorem bounded_search (g : Nat -> Nat) (v : Nat) :
    forall n, (exists i, i <= n /\ g i = v) \/ (forall i, i <= n -> Not (g i = v))
  | 0 =>
    if h : g 0 = v then Or.inl (Exists.intro 0 (And.intro (Nat.le_refl 0) h))
    else Or.inr (fun i hi he => by
      have h0 : i = 0 := by omega
      rw [h0] at he
      exact h he)
  | n + 1 =>
    match bounded_search g v n with
    | Or.inl h =>
      match h with
      | Exists.intro i hi => Or.inl (Exists.intro i (And.intro (by omega) hi.2))
    | Or.inr hno =>
      if h : g (n + 1) = v then Or.inl (Exists.intro (n + 1) (And.intro (Nat.le_refl _) h))
      else Or.inr (fun i hi he => by
        cases Nat.lt_or_ge i (n + 1) with
        | inl hlt => exact hno i (by omega) he
        | inr hge =>
          have h1 : i = n + 1 := by omega
          rw [h1] at he
          exact h he)

/-- The pigeonhole principle: n + 1 values below n, two of them equal. Proof by induction on
    n: if the last value repeats an earlier one, done; otherwise squeeze the others below n. -/
theorem pigeonhole : forall (n : Nat) (g : Nat -> Nat), (forall k, k <= n -> g k < n) ->
    exists i j, i < j /\ j <= n /\ g i = g j
  | 0, g, hg => False.elim (Nat.not_lt_zero _ (hg 0 (Nat.le_refl 0)))
  | n + 1, g, hg => by
    cases bounded_search g (g (n + 1)) n with
    | inl h =>
      cases h with
      | intro i hi =>
        exact Exists.intro i (Exists.intro (n + 1)
          (And.intro (by omega) (And.intro (Nat.le_refl _) hi.2)))
    | inr hno =>
      have hv : g (n + 1) < n + 1 := hg (n + 1) (Nat.le_refl _)
      have hb : forall k, k <= n ->
          (fun k => if g k < g (n + 1) then g k else g k - 1) k < n := by
        intro k hk
        have hk1 : g k < n + 1 := hg k (by omega)
        have hne : Not (g k = g (n + 1)) := hno k hk
        show (if g k < g (n + 1) then g k else g k - 1) < n
        split <;> omega
      cases pigeonhole n (fun k => if g k < g (n + 1) then g k else g k - 1) hb with
      | intro i hij =>
        cases hij with
        | intro j h =>
          have hi : Not (g i = g (n + 1)) := hno i (by omega)
          have hj : Not (g j = g (n + 1)) := hno j (by omega)
          have he := h.2.2
          refine Exists.intro i (Exists.intro j (And.intro h.1 (And.intro (by omega) ?_)))
          revert he
          show (if g i < g (n + 1) then g i else g i - 1) =
              (if g j < g (n + 1) then g j else g j - 1) -> g i = g j
          split <;> split <;> omega

/-- A0059 (VALID) Finitely many states, infinite time, a deterministic law: some state recurs.
    Premise `finite_states` (WP 1066: "a definite number of centres of energy", read as
    finitely many states); the law `f` and the infinity of time are built into `orbit`. -/
theorem recurrence {S : Type} (f : S -> S) (x : S) (finite_states : FinitelyManyStates S) :
    exists i j, i < j /\ orbit f x i = orbit f x j := by
  cases finite_states with
  | intro n h =>
    cases h with
    | intro code hc =>
      cases pigeonhole n (fun k => code (orbit f x k)) (fun k _ => hc.1 _) with
      | intro i hij =>
        cases hij with
        | intro j h => exact Exists.intro i (Exists.intro j (And.intro h.1 (hc.2 _ _ h.2.2)))

/-- Once a state recurs, the whole series after it recurs in the same order, for ever: WP 1066,
    "every one of these combinations would determine the whole series in the same order". -/
theorem orbit_shift {S : Type} (f : S -> S) (x : S) (i j : Nat)
    (h : orbit f x i = orbit f x j) : forall m, orbit f x (i + m) = orbit f x (j + m)
  | 0 => h
  | m + 1 => congrArg f (orbit_shift f x i j h m)

/-- A0059 (VALID) From some time i on, the history repeats with period j - i, for ever. Time
    starts at 0 here, so this is FUTURE repetition only. That the circular movement "has already
    repeated itself an infinite number of times" (WP 1066) is a claim about the past, and it is
    not shown here. -/
theorem recurrence_forever {S : Type} (f : S -> S) (x : S) (finite_states : FinitelyManyStates S) :
    exists i j, i < j /\ forall m, orbit f x (i + m) = orbit f x (j + m) := by
  cases recurrence f x finite_states with
  | intro i hij =>
    cases hij with
    | intro j h => exact Exists.intro i (Exists.intro j (And.intro h.1 (orbit_shift f x i j h.2)))

/-- The successor law on the natural numbers: after k steps from x the state is x + k. -/
theorem orbit_succ (x : Nat) : forall k, orbit Nat.succ x k = x + k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (orbit_succ x k)

/-- A0059 (INVALID without finitely many states) Countermodel: infinitely many states (the natural
    numbers), the law "next state" is deterministic and even injective (reversible), and no
    state ever recurs. This is the abstract form of Simmel's counterexample. -/
theorem infinite_states_no_recurrence :
    (forall s t : Nat, Nat.succ s = Nat.succ t -> s = t) /\
    Not (exists i j, i < j /\ orbit Nat.succ 0 i = orbit Nat.succ 0 j) := by
  refine And.intro (fun s t h => Nat.succ.inj h) ?_
  intro h
  cases h with
  | intro i hij =>
    cases hij with
    | intro j h =>
      have he := h.2
      rw [orbit_succ, orbit_succ] at he
      omega

/-- Simmel's three wheels on one axis, each with a marked point. -/
inductive Wheel where
  | first
  | second
  | third

/-- A configuration, observed each time the first wheel completes a whole turn: for each wheel,
    the index of the position of its mark. The first wheel is back at the thread; the second,
    twice as fast, is back too; the third turns at 1/pi of the first's speed, and after k whole
    turns of the first its mark is at the k-th of infinitely many distinct positions (k / pi
    is never a whole number). The irrationality of pi is not proved here: it is what the
    index k stands for. -/
def wheelStep (c : Wheel -> Nat) : Wheel -> Nat
  | Wheel.first => 0
  | Wheel.second => 0
  | Wheel.third => c Wheel.third + 1

/-- The starting configuration: the three marks lined up under the thread. -/
def aligned : Wheel -> Nat := fun _ => 0

/-- The third wheel's index after k steps is k. -/
theorem wheels_third (k : Nat) : orbit wheelStep aligned k Wheel.third = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

/-- A0059 (INVALID, Simmel 1907) Finitely many ELEMENTS (three wheels) do not give finitely many
    STATES: the elements are finite (`FinitelyManyStates Wheel`), and no configuration of the
    three wheels ever recurs, in particular not the aligned one. "Die Endlichkeit in der Zahl
    der Elemente bewirkt also ... durchaus nicht mit Notwendigkeit, dass die Situation
    irgendeines Momentes sich unveraendert wiederhole." -/
theorem simmel_three_wheels :
    FinitelyManyStates Wheel /\
    Not (exists i j, i < j /\ orbit wheelStep aligned i = orbit wheelStep aligned j) := by
  refine And.intro ?_ ?_
  . refine Exists.intro 3 (Exists.intro
      (fun w => match w with | Wheel.first => 0 | Wheel.second => 1 | Wheel.third => 2) ?_)
    refine And.intro ?_ ?_
    . intro s
      cases s <;> decide
    . intro s t h
      cases s <;> cases t <;> first | rfl | exact absurd h (by decide)
  . intro h
    cases h with
    | intro i hij =>
      cases hij with
      | intro j h =>
        have he := congrFun h.2 Wheel.third
        rw [wheels_third, wheels_third] at he
        omega

/-- A0059 (INVALID, the present moment) Finitely many states and a deterministic law make SOME
    state recur, not necessarily THIS one (Gay Science 341: "this moment" must come again).
    Countermodel: two states, the constant law "false"; the starting state `true` never
    returns. A repair premise is reversibility (an injective law), as in Arrowood's
    `all_periodic`. Another is an infinite past, which Nietzsche states in the same note (WP
    1066: the universe "never began to develop"): with no first state, the present one already
    lies on the cycle (`loop_of_finite_range` in MARKUS-LEARNING/eternal-recurrence, Lean 4).
    Neither is formalized here. -/
theorem present_need_not_return :
    FinitelyManyStates Bool /\
    (forall k, 0 < k -> Not (orbit (fun _ => false) true k = true)) := by
  refine And.intro ?_ ?_
  . refine Exists.intro 2 (Exists.intro (fun b => if b then 1 else 0) (And.intro ?_ ?_))
    . intro s
      cases s <;> decide
    . intro s t h
      cases s <;> cases t <;> first | rfl | exact absurd h (by decide)
  . intro k hk
    cases k with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ k => exact Bool.noConfusion

/-! ### A0060 - Genealogy and the genetic fallacy

  `V`: values (moral precepts). `from_M v`: v originated from the motive M (in the Genealogy,
  for instance, the ressentiment of the weak, First Essay, par. 10); `valid v`: v is valid
  (has the worth or authority it claims). The step "v originated from M, therefore v is not
  valid" is the one Nietzsche finds in "the more subtle" of the earlier historians of morality:
  "they think that just by so doing they have criticised the morality itself" (Gay Science 345).
  For beliefs and their truth it is called the genetic fallacy: "to falsely suppose that there is
  a general entailment from a belief's origin to its truth-value" (Srinivasan 2019, Sec. 1, on
  Xenophanes' account of the Greek gods). No text read here gives the step to the Genealogy. -/

/-- A0060 (INVALID) From origin to invalidity, with no further premise. Countermodel: one value,
    which originated from M and is valid. Nietzsche himself, Gay Science 345: "A morality
    could even have grown out of an error: but with this knowledge the problem of its worth
    would not even be touched." -/
theorem genealogy_invalid :
    (fun (_ : Unit) => True) () /\ Not (Not ((fun (_ : Unit) => True) ())) :=
  And.intro trivial (fun h => h trivial)

/-- A0060 (VALID with the bridge) With `origin_defeats_validity` (whatever originates from M is not
    valid) the step is valid; the bridge then carries all the weight, and Gay Science 345
    denies it for at least one kind of origin (error). -/
theorem genealogy_valid_with_bridge {V : Type} (from_M valid : V -> Prop)
    (origin_defeats_validity : forall v, from_M v -> Not (valid v)) (v : V) (origin : from_M v) :
    Not (valid v) :=
  origin_defeats_validity v origin

/-- A0060 (VALID, Leiter's reading) Leiter (2002, pp. 177-178): the origin of a morality "has a
    special evidential status as to the effects (or causal powers) of that morality, for
    example, as to whether morality obstructs or promotes human flourishing". Two premises:
    `origin_reveals_effects` (what originates from M has harmful effects, e.g. it obstructs
    the flourishing of the highest types) and `harm_defeats_value` (a value with those
    effects lacks the worth it claims, by Nietzsche's own standard of evaluation). The
    origin is then evidence, not a ground. -/
theorem genealogy_valid_via_effects {V : Type} (from_M harmful valid : V -> Prop)
    (origin_reveals_effects : forall v, from_M v -> harmful v)
    (harm_defeats_value : forall v, harmful v -> Not (valid v)) (v : V) (origin : from_M v) :
    Not (valid v) :=
  harm_defeats_value v (origin_reveals_effects v origin)

/-- A0060 (VALID, the epistemic reading) Kail (2011), as reported by Srinivasan (2019, Sec. 5): the
    origin "calls into question" the beliefs' ability to track moral reality. Premise
    `origin_not_truth_tracking` (beliefs from M are formed by a process insensitive to their
    truth) and `tracking_needed` (a belief so formed is not justified). Conclusion: belief in
    v is not JUSTIFIED, which is weaker than "v is not valid". -/
theorem genealogy_epistemic {V : Type} (from_M tracks justified : V -> Prop)
    (origin_not_truth_tracking : forall v, from_M v -> Not (tracks v))
    (tracking_needed : forall v, justified v -> tracks v) (v : V) (origin : from_M v) :
    Not (justified v) :=
  fun hj => origin_not_truth_tracking v origin (tracking_needed v hj)

/-- A0060 (INVALID) From "belief in v is unjustified" to "v is not valid". Countermodel: one value,
    unjustified and valid. Srinivasan (2019, Sec. 1), on Xenophanes: his genealogy of Greek
    theology "does not entail" that the theology is false. -/
theorem debunked_may_be_valid :
    Not ((fun (_ : Unit) => False) ()) /\ Not (Not ((fun (_ : Unit) => True) ())) :=
  And.intro (fun h => h) (fun h => h trivial)

/-! ### A0061 - Perspectivism and self-refutation

  WP 481: "facts are precisely what is lacking, all that exists consists of
  interpretations". The objection (Clark 1990, p. 3): "If it is supposed to be true that
  there is no truth, then there is apparently a truth after all". `C`: claims; `interp c`:
  c is an interpretation; `true_ c`: c is true (without qualification); `thesis`: the claim
  of perspectivism itself, which is one of the claims. -/

/-- A0061 (INCONSISTENT) The strong reading: every claim is an interpretation, no interpretation is
    true, and the thesis itself is claimed to be true. Applied to itself, the thesis is an
    interpretation, hence not true (Core `self_application`, the same pattern as A0079). -/
theorem strong_perspectivism_inconsistent {C : Type} (interp true_ : C -> Prop) (thesis : C)
    (every_claim_interp : forall c, interp c)
    (no_interp_true : forall c, interp c -> Not (true_ c))
    (claims_truth : true_ thesis) : False :=
  Core.SelfApplication.self_application interp true_ thesis no_interp_true
    (every_claim_interp thesis) claims_truth

/-- `claims_truth` is decisive. Model: one claim, the thesis; it is an interpretation and not
    true. Without the claim to truth the strong thesis is consistent, at the price Clark
    names: "if it is not supposed to be true, it seems that we have no reason to take it
    seriously" (not formalized). Beyond Good and Evil 22: "Granted that this also is only
    interpretation ... well, so much the better." -/
theorem strong_without_truth_claim :
    (forall c : Unit, (fun (_ : Unit) => True) c) /\
    (forall c : Unit, (fun (_ : Unit) => True) c -> Not ((fun (_ : Unit) => False) c)) :=
  And.intro (fun _ => trivial) (fun _ _ h => h)

/-- A0061 (CONSISTENT) The weaker reading: no claim is true independently of a perspective. `Q`:
    perspectives; `holds q c`: c is true from perspective q. Thesis: for every claim, some
    perspective from which it does not hold. Model: two perspectives, one claim (the thesis
    itself); it holds from `true`, not from `false`. The thesis holds of every claim,
    including itself, and is true from a perspective: no self-refutation. Clark (1990, p.
    158): "Perspectivism is, of course, a perspectival truth, but this does not imply that
    any competing claim is also true." -/
theorem weak_perspectivism_consistent :
    (forall c : Unit, exists q : Bool, Not ((fun (q : Bool) (_ : Unit) => q = true) q c)) /\
    (exists q : Bool, (fun (q : Bool) (_ : Unit) => q = true) q ()) :=
  And.intro (fun _ => Exists.intro false Bool.noConfusion) (Exists.intro true rfl)

/-- A0061 (INCONSISTENT) The weaker thesis cannot be claimed true from EVERY perspective: applied to
    itself, some perspective rejects it. The line between the two readings is exactly the
    claim to perspective-independent truth. -/
theorem weak_claimed_absolutely_inconsistent {C Q : Type} (holds : Q -> C -> Prop) (thesis : C)
    (no_claim_absolute : forall c, exists q, Not (holds q c))
    (thesis_absolute : forall q, holds q thesis) : False := by
  cases no_claim_absolute thesis with
  | intro q hq => exact hq (thesis_absolute q)

end Classics.Nietzsche
