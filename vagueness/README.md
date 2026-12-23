**English** | [Italiano](README.it.md)

# Vagueness - the sorites paradox

Status of the analysis: depth 3: 5 rows, 2: 4 (criteria met on their own, of 9 rows: every premise sourced 9, objections and replies 5, calibrated against a published result 1); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root. Lean: `Proofs/Vagueness/Sorites.lean`, one block per row (A0110-A0118);
each row has a standalone snippet `vagueness/snippets/<id>.lean` and a negative control
`vagueness/controls/<id>_control.lean`.

The paradox of the heap: one grain of wheat is not a heap; adding a single grain never turns a
non-heap into a heap; so no number of grains is a heap. The predicate is vague ("heap", "bald",
"tall"): its boundary is blurred, and the step from one value to the next is too small to matter
(the TOLERANCE of the predicate). Here the paradox is first written as the classical premise set,
which Lean shows to be INCONSISTENT; then each main response is written as an ALTERNATIVE premise
set, with its verdict, and with the objection it faces written as a premise set too. The map of
responses follows the Stanford Encyclopedia of Philosophy (SEP) entry "Sorites Paradox" (Hyde and
Raffman, substantive revision of 26 August 2025, read for this page). A verdict says what follows
from which premises; it never says which response is right.

## Numbers and scale

`n` counts grains (a natural number); 10000 grains stand for "clearly a heap". The cutoffs (5000),
borderline regions and contexts used in the models are illustrative, not data: every general claim
is proved for any values satisfying the stated conditions, and the numbers appear only in
countermodels. Degrees of truth (A0114, A0118) are whole numbers on a scale 0..D, D meaning "wholly
true", because Lean 4 core has no real numbers (see "What core Lean cannot express" below).

## The premise sets

| id | premise set | verdicts | premise that decides |
|----|-------------|----------|----------------------|
| A0110 (was V1) | Classical: base (10000 grains are a heap), tolerance (if n + 1 grains are a heap, so are n), "a single grain is not a heap" | INCONSISTENT in the conditional form (9999 premises, one per step), the inductive form (one universal premise) and the negative form ("if n grains are not a heap, neither are n + 1"); CONSISTENT: every two of the three claims (minimally inconsistent) | none: logic says one claim must go, not which; each response below keeps two |
| A0111 (was V2) | Line-drawing form: base and "a single grain is not a heap" only | VALID: there is an n with n grains not a heap and n + 1 grains a heap; VALID: tolerance is false | bivalence: the line follows from deciding each case (`line_of_decidable`, no `Classical.choice`); for an arbitrary predicate it needs excluded middle (`Classical.choice` in the axiom report); rejecting tolerance needs no excluded middle |
| A0112 (was V3) | Epistemicism: a sharp cutoff c exists (2 <= c <= 10000), whose place we do not know; knowledge has a margin for error e >= 1 | CONSISTENT: base, single grain and tolerance at every n except n = c - 1; VALID: "if n + 1 grains are KNOWN to be a heap, n grains are a heap" (a true tolerance principle about knowledge); VALID: the cutoff is never known; INCONSISTENT (the objection): meaning supervenes on use + use never distinguishes n from n + 1 + base + single grain | the margin for error (e >= 1; with e = 0 the cutoff could be known); against the objection: whether use does distinguish some n from n + 1 |
| A0113 (was V4) | Supervaluationism: a claim is true when true on every admissible sharpening (cutoffs lo..hi, 2 <= lo < hi <= 10000) | VALID: modus ponens preserves super-truth (validity stays classical); CONSISTENT, for every such region: base and single grain super-true, universal tolerance super-false, "there is a last non-heap" super-true, yet no instance of it super-true, no single tolerance conditional super-false, borderline n neither super-true nor super-false a heap; INCONSISTENT (the objection): + "a true existential has a true instance"; VALID: "definitely a heap" has a sharp line of its own (hi - 1 / hi) | the region has more than one point (lo < hi); against the objection: the witness property for super-truth |
| A0114 (was V5) | Degrees of truth: Lukasiewicz implication min(D, D - a + b), negation D - a, disjunction max, degree of "n grains are a heap" min(n - 1, D) | computed for every D >= 2: D + 1 grains wholly a heap and a single grain wholly not a heap (the degree model puts its base at D + 1 grains, not at the fixed 10000 grains of the classical sorites: on the scale D = 10000, 10000 grains have degree 9999), every tolerance conditional has degree at least D - 1, exactly D - 1 at one grain; VALID: with only D designated, modus ponens preserves it (the sorites is valid and unsound); VALID: the conclusion of modus ponens loses at most what the conditional lacks; INVALID with validity as "preserve the lowest premise degree" (countermodel, D = 100); computed (the objection): excluded middle has degree 50 of 100 at 51 grains | the definition of validity (designated value against lowest premise degree) |
| A0115 (was V6) | Contextualism: "heap" is evaluated in a context (a cutoff), each tolerance premise in its own context, the pair n, n + 1 considered together | VALID: every tolerance instance is true in some admissible context; INVALID: the argument with shifting contexts (countermodel: base, every premise true in its context, conclusion false); INCONSISTENT (Stanley's objection): one context for the whole chain restores the paradox | whether one context governs the whole chain (Stanley 2003 says yes, Raffman 2005 says no) |
| A0116 (was V7) | Nihilism: the negative sorites is sound, "heap" applies to nothing | VALID: from the single grain and upward tolerance, no number of grains from 1 on is a heap; CONSISTENT: the empty predicate satisfies tolerance both ways and the single grain, and falsifies the base; INCONSISTENT: accepting the positive and the negative sorites together | the base (10000 grains are a heap), which nihilism rejects |
| A0117 (was V8) | Calibration, general form: supervenience (an attribute pi on a set X), tolerance (every element has a vicinity on which pi is constant), connectedness (finite chains of overlapping vicinities), pi a different from pi b | INCONSISTENT: Theorem 1.3 of Dzhafarov 2019 (connectedness excludes tolerance); INCONSISTENT: Theorem 1.5 (in the space induced by pi, elements with different attributes are not connected); VALID: the heap as an instance (vicinity of n = {n, n + 1}) | tolerance; see the calibration note below |
| A0118 (was V9) | Link to abortion: the continuum argument over days of development, and gradualism read as degrees | INCONSISTENT: newborn (day 270) has the right to life + one day less never removes it + the embryo at day 1 has none; VALID, computed: with status min(d, N), every day-by-day conditional has degree at least N - 1 on the scale 0..N, exactly N - 1 at day 0, wholly true from day N on | the day-by-day tolerance; see the link section below |

### Premises in words and their sources

- **Base, single grain, tolerance (A0110, A0111, A0116)**: the three claims of the paradox as SEP section 2
  gives them (conditional, mathematical-induction and line-drawing forms; the forced march is not
  formalized). The base is a stipulation (10000 grains), the single grain a fact about the word,
  tolerance the principle that gives the paradox its force.
- **Sharp cutoff and margin for error (A0112)**: epistemicism (Williamson 1994, Sorensen 1988, Graff
  2000), the margin-for-error principle in the form SEP section 3.2 states ("If x and y differ
  incrementally on a decisive dimension and x is known to be Phi ..., then y is Phi"). The
  objection ("what could fix the cutoff?") and Williamson's answer (meaning supervenes on use) are
  from the same section; the premise that use never separates n from n + 1 is the critic's.
- **Super-truth (A0113)**: Fine 1975, Keefe 2000 as reported in SEP section 3.3.1: "a sentence is
  super-true (-false) just in case it is true (false) on every admissible precisification", and,
  of the conditional sorites, "some conditional premise fails to be true; though, admittedly, none
  is false". The witness-property objection and higher-order vagueness are from the same section
  and 3.3.3; Tye's vague metalanguage (1994) is the reply not formalized.
- **Degrees (A0114)**: Goguen 1969, Machina 1976, Hyde 2008, Smith 2008 as reported in SEP section
  3.3.3; the Lukasiewicz connectives as defined in the SEP entry "Fuzzy Logic" (Cintula, Fermueller,
  Noguera, revision of 11 November 2021): implication min{1, 1 - x + y}, negation 1 - x,
  disjunction max{x, y}, here multiplied by D. The loss bound (A0114) is a property of these
  connectives, proved here; it is not taken from a source.
- **Contexts (A0115)**: Kamp 1981, Raffman 1994 and 2005, Stanley 2003 as reported in SEP section
  3.3.4. A context is modelled as a cutoff; Kamp's contexts are sets of accepted sentences (see
  below).
- **Nihilism (A0116)**: Unger 1979, Wheeler 1979 and the "pairs" objection, SEP section 3.4.
- **V-spaces (A0117)**: Dzhafarov and Dzhafarov 2010 (Theoria 76), as restated in Dzhafarov 2019
  (Definition 1.2, Theorems 1.3 and 1.5).
- **Development (A0118)**: the premises of `abortion/POSITIONS.md` rows A0010-A0012 and of
  `Debates/Abortion/Phase2Gradualism.lean`; day 270 for the newborn and day 1 for the embryo are
  illustrative. Both are in tollens-debates (see below).

Except Dzhafarov 2019 and the two SEP entries, the works named above were NOT read for this page:
their positions are taken as the SEP entry reports them.

## Calibration

- **Dzhafarov 2019** (D. D. Dzhafarov, "A note on the reverse mathematics of the sorites", The
  Review of Symbolic Logic 12 (2019) 30-36; read in the arXiv version 1610.00213v1). A0117 reproduces
  both theorems the paper analyses: Theorem 1.3 (connected a, b with pi(a) different from pi(b)
  exclude tolerance) and Theorem 1.5 (in the V-space induced by pi they are not connected).
  **Agrees.** The paper's result is about proof-theoretic strength: Theorem 1.3 is equivalent to
  ACA0 over RCA0 (its Theorem 2.4), Theorem 1.5 is provable in RCA0 (its Theorem 2.5). Lean does
  not measure reverse-mathematical strength, and that equivalence is NOT reproduced. What Lean
  shows is in the same direction: the proof of 1.3 has to choose a cover from tolerance stated as
  "every x has a vicinity" (`Classical.choice` in its axiom report), the proof of 1.5 uses the one
  cover the induced space gives (no `Classical.choice`). Note: the conclusion section of the arXiv
  version names the two implications in the opposite order to its abstract and its Section 2;
  this page follows Section 2 (the theorems and their proofs).
- **SEP, "Sorites Paradox"** (informal, but each claim is precise enough to check). Reproduced:
  the classical forms are valid and the premise set inconsistent (A0110, A0111); supervaluationism
  makes the universal tolerance premise false while no single conditional is false, and makes the
  line-drawing conclusion true with no true instance (A0113); with only the top value designated the
  degree theory gives a valid and unsound sorites, with Machina's definition an invalid one (A0114);
  Kamp's universal premise fails although every instance holds in its context (A0115); the positive
  and negative sorites cannot both be sound (A0116). **Agrees** on every claim checked.

## What core Lean cannot express faithfully

- **Continuum-valued degrees.** Lean 4 core has no real numbers. A0114 and A0118 use a finite
  Lukasiewicz scale 0..D. Some claims are proved for every D >= 2 (the degree model, modus ponens
  preserving D, the loss bound); others at one fixed scale (Machina's countermodel and the
  excluded-middle degree, both on the scale 100). Read as 0, 1/D, ..., 1, a finite Lukasiewicz chain
  is a subalgebra of the continuum-valued algebra on [0, 1], so a countermodel or a degree computed
  on a finite scale is also one on the continuum. A claim about every real-valued degree is not
  proved here, and claims that need density (a degree between any two degrees) are not stated.
- **Higher-order vagueness and a vague metalanguage.** Every model built in Lean has sharp
  boundaries, at every level: A0113 shows that "definitely a heap" has a sharp line of its own.
  The reply that the metalanguage is itself vague (Tye 1994), and Sainsbury's "boundaryless"
  concepts, cannot be written down in a theory whose own semantics is classical and sharp. The
  objection is formalized; that reply is not.
- **Kamp's contexts and Raffman's dynamics.** A0115 models a context as a cutoff. Kamp's contexts are
  sets of accepted sentences with a coherence condition on the universal quantifier, which needs a
  syntax of sentences inside Lean (feasible, not done here); Raffman's "backward spread" is a
  claim about speakers' dispositions, an empirical hypothesis, not a premise logic can check.
- **Intuitionistic responses.** A0111 shows where excluded middle enters (the line from "not every
  step is tolerant" to "a step that fails"). That the intuitionist cannot derive the line would
  need a model of intuitionistic logic (for example a Kripke model) built inside Lean; not done.
- **Paraconsistent readings** (LP, Ripley 2005, Weber 2010): expressible as an object-level model,
  as in classics row A0058, but not done for the sorites here.

## Link to the abortion domain

The rows A0010-A0012 and the files named here are in [tollens-debates](https://github.com/marcodelpin/tollens-debates); paths are relative to its root.

The continuum argument about development has the tolerance structure of the sorites: one day of
development less "never" makes the difference. A0118 writes it as A0110 over days: newborn protected,
one day less never removes protection, embryo at day 1 unprotected: INCONSISTENT. Each position in
`abortion/POSITIONS.md` that keeps the two end verdicts gives up the day-by-day tolerance, in one
of the ways listed above:

- **A0010** (birth as the line), **A0011** (viability as the line) and theorem **M4**
  (`Debates/Abortion/Phase2Criteria.lean`: a threshold on a graded property is fixed by the chosen
  number) draw a sharp line: the move of epistemicism (A0112) or of a single precisification (A0113).
  Their verdicts there (G2, Abortion.C3) come from a different premise, intrinsic status, not from
  tolerance.
- **A0012** (gradualism) is the degree response (A0114): status grows by small steps, so each
  day-by-day conditional is nearly, not wholly, true. The model named in the price column of A0012,
  status min(day, N), is the one A0118 computes. **G1** (strict growth against equal protection of the
  born) and **G2** (growth stopping at birth against intrinsic status) are the costs of the two
  other places to stop the growth; **G3** (less status, less justification needed) is the degree
  reading's conclusion.

The link is formal, not moral: it shows which premise each abortion position rejects in the
sorites, not which position is right.

## How to verify

```
bash verify.sh                        # all tables, the vagueness table among them
lean vagueness/snippets/A0110.lean       # one row
lake build                            # the whole library, Proofs/Vagueness/Sorites.lean included
```
