**English** | [Italiano](README.it.md)

# Social choice

Status of the analysis: depth 2: 10 rows (criteria met on their own, of 10 rows: every premise sourced 10, objections and replies 0, calibrated against a published result 1); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root.

Social choice asks how the preferences of several voters can be combined into one social
ranking. Condorcet's paradox (`classics/README.md`, row A0030) shows that pairwise majority can produce
a cycle even when every voter submits a coherent ranking. Arrow's impossibility theorem (Arrow 1950,
1951) generalizes the point: no rule at all satisfies a short list of conditions together. This
domain states that list as named premises, proves it jointly INCONSISTENT for a fixed small size
(A0100), and gives, for every premise except asymmetry, a concrete rule that satisfies all the others
(A0101-A0109): dropping any one of those premises leaves a CONSISTENT set. For asymmetry no such rule
is given (see "Asymmetry has no row" below).

Lean decides form, never which premise to drop. Which condition a voting rule should give up is a
value question (the Stanford Encyclopedia entry, Sec. 4, discusses each condition with the
arguments for and against it); the table below shows what each choice costs, with one rule for
each premise dropped, asymmetry excepted.

## The premises

All in `Proofs/SocialChoice/Arrow.lean`, stated for any type of voters, alternatives and individual
preferences; each is a definition and appears as a named hypothesis of the theorem that uses it.
Wording follows the canonical form in the Stanford Encyclopedia of Philosophy, "Arrow's Theorem"
(Morreau), Sec. 3.1, and Nipkow 2009, Sec. 2.

| name in Lean | premise | in words |
|---|---|---|
| `Unrestricted` | unrestricted domain | the rule handles every profile (every combination of individual rankings) |
| `Complete`, `Asymmetric`, `Transitive` | social ordering | the social relation is a strict ranking: of two different alternatives one is preferred, never both, and the relation is transitive |
| `WeakPareto` | weak Pareto (unanimity) | if every voter strictly prefers x to y, so does society |
| `IIA` | independence of irrelevant alternatives | society's ranking of x against y depends only on how each voter ranks x against y |
| `NonDictatorship` | non-dictatorship | no voter whose every strict preference is always the social one |
| the type `Alt` | at least three alternatives | A0100 uses exactly three: a, b, c |

Individual preferences are strict rankings (`Ranking`, the six strict orders of a, b, c), as in
Nipkow's theory `Arrow_Order`. The Stanford Encyclopedia states the conditions for weak orderings
(ties allowed) on both sides; strict rankings for voters make the domain smaller (an impossibility
on a smaller domain is a stronger statement), and a strict social ranking is a stronger
requirement (an impossibility under a stronger requirement is a weaker statement). The verdicts
below hold for the strict setting only.

## Calibration: the published machine-checked proof

Nipkow, "Social Choice Theory in HOL: Arrow and Gibbard-Satterthwaite", Journal of Automated
Reasoning 43 (2009) 289-304, with the Isabelle/HOL theories in the Archive of Formal Proofs, entry
`ArrowImpossibilityGS` (https://www.isa-afp.org/entries/ArrowImpossibilityGS.html). Read for this
row: the author's copy of the paper (https://www.proof.cit.tum.de/~nipkow/pubs/arrow.pdf) and the
theory files `Arrow_Order.thy` and `Arrow_Utility.thy` of the current AFP release.

- **What it proves.** Theorem 1 of the paper: "Let the set of individuals and alternatives be
  finite and let there be at least 3 alternatives. Then any social welfare function that satisfies
  unanimity and independence of irrelevant alternatives is a dictatorship." It is formalized twice,
  after two proofs of Geanakoplos (2005): in `Arrow_Utility` with preferences as utility functions
  (ties allowed, finitely many alternatives), and in `Arrow_Order` (theorem `Arrow`) with
  preferences as strict linear orders, where the paper notes "we drop the finiteness assumption,
  which turns out to be unnecessary". In both, the voters are any finite set and the alternatives
  are assumed to number at least three.
- **What A0100 proves.** The `Arrow_Order` setting at one fixed size: 2 voters, exactly 3
  alternatives, strict rankings for voters and for society, a rule defined on every profile, weak
  Pareto (the paper's "unanimity") and IIA imply a dictator (`arrow_dictator`); adding
  non-dictatorship gives False (`arrow`).
- **Agreement.** The verdict agrees with Nipkow's at that size: A0100 is a special case of `Arrow`.
  It does not imply the general theorem: it says nothing about 3 or more voters or 4 or more
  alternatives.
- **Differences.** Nipkow's `dictator F i` says that the social order equals voter i's order; S1's
  `Dictator` says that every strict preference of voter i is social. With a strict linear social
  order the two say the same thing (one direction is Nipkow's lemma `dictatorI`). The proof is not
  Geanakoplos's: A0100 reduces the claim to a finite check. Under IIA, weak Pareto, completeness
  and asymmetry, a rule for 2 voters and 3 alternatives is fixed by six bits (on each of the three
  pairs, who wins when the voters disagree); `decide` checks that of the 64 tables only the two dictatorships are
  transitive at all 36 profiles (`tab_trans_dict`), and the bridge lemmas show that every rule
  satisfying the premises is one of the tables (`rule_eq_tab`). The method does not scale: with 3
  voters there are 2^18 tables.

## Rows

| id | argument | verdict (Lean) | premise that decides | source |
|----|----------|----------------|----------------------|--------|
| A0100 (was S1) | Arrow's theorem, 2 voters and 3 alternatives (`arrow`, `arrow_dictator`) | INCONSISTENT: unrestricted domain, complete, asymmetric and transitive social relation, weak Pareto, IIA, non-dictatorship; VALID (dictator form): the first six give a dictator. Calibration: agrees with Nipkow 2009 (`Arrow_Order`, theorem `Arrow`) at this size | all of them jointly; rows A0101-A0109 give, for every premise except asymmetry, a rule that satisfies the others | Nipkow 2009, Theorem 1 and Sec. 5; AFP `ArrowImpossibilityGS`; Arrow 1950, 1951 |
| A0101 (was S2) | drop non-dictatorship: voter 1's dictatorship (`s2_dictatorship`) | CONSISTENT: unrestricted domain, social ordering, weak Pareto and IIA all hold; voter 1 is a dictator, voter 2 is not | non-dictatorship | Stanford Encyclopedia, "Arrow's Theorem", Sec. 4.4 |
| A0102 (was S3) | drop weak Pareto: the imposed ranking a > b > c (`s3_imposed`) | CONSISTENT: unrestricted domain, social ordering, IIA and non-dictatorship hold; weak Pareto fails (both voters may put b above a) | weak Pareto | Stanford Encyclopedia, "Arrow's Theorem", Sec. 4.3 |
| A0103 (was S4) | drop IIA: the Borda count, 2 voters, ties broken by a, b, c (`s4_borda`, `s4_borda_not_iia`) | CONSISTENT: unrestricted domain, social ordering, weak Pareto and non-dictatorship hold; IIA fails: profiles (abc, bca) and (acb, bac) agree on a against b for both voters, yet society puts b over a in the first and a over b in the second | IIA | Stanford Encyclopedia, "Arrow's Theorem", Sec. 4.5 and 5.2 ("Borda counting, it will be seen, violates I") |
| A0104 (was S5) | drop transitivity, 2 voters: voter 1 decides the pair {a, b}, voter 2 the other pairs (`s5_split`, `s5_split_not_transitive`) | CONSISTENT: unrestricted domain, completeness, asymmetry, weak Pareto, IIA and non-dictatorship hold; transitivity fails: at (abc, bca) society puts a over b, b over c, c over a | transitivity of the social relation | new formal work (a standard textbook construction, no source read for it) |
| A0105 (was S6) | drop transitivity, 3 voters: pairwise majority (`s6_majority`, `s6_condorcet_cycle`) | CONSISTENT: unrestricted domain, completeness, asymmetry, weak Pareto, IIA and non-dictatorship hold for majority of three voters; transitivity fails on Condorcet's profile (abc, bca, cab), the profile of classics row A0030 | transitivity of the social relation | Condorcet 1785 as in classics row A0030; Stanford Encyclopedia, "Arrow's Theorem", Sec. 1 and 3.1 |
| A0106 (was S7) | drop unrestricted domain, 2 voters: each voter ranks a > b > c or c > b > a; agreement wins, otherwise a > b > c (`s7_axis_domain`) | CONSISTENT on that domain: social ordering, weak Pareto, IIA and non-dictatorship hold; the domain is not unrestricted, and the same rule on every profile fails weak Pareto | unrestricted domain | new formal work |
| A0107 (was S8) | drop unrestricted domain, 3 voters: single-peaked rankings on the axis a - b - c, pairwise majority (`s8_single_peaked`) | CONSISTENT on that domain: social ordering, weak Pareto, IIA and non-dictatorship hold; on the unrestricted domain majority is not transitive at every profile: it cycles at Condorcet's profile (A0105) | unrestricted domain | Black 1948, as stated in the Stanford Encyclopedia, "Arrow's Theorem", Sec. 5.1 ("if the number of voters is odd, and their preference profile is single peaked, pairwise majority decision always delivers up an ordering") |
| A0108 (was S9) | drop "at least three alternatives": two alternatives p, q, "p unless both voters prefer q" (`s9_two_alternatives`) | CONSISTENT: every other premise holds with two alternatives | the number of alternatives | Nipkow 2009, Theorem 1 ("at least 3 alternatives") |
| A0109 (was S10) | drop completeness: society prefers x to y only when both voters do (`s10_unanimity`) | CONSISTENT: unrestricted domain, asymmetry, transitivity, weak Pareto, IIA and non-dictatorship hold; completeness fails whenever the voters disagree | completeness of the social relation | new formal work |

Rules A0101-A0104, A0106, A0108 and A0109 use 2 voters, the size of A0100. A0105 and A0107 use 3 voters because pairwise
majority needs an odd number of voters to be complete; Arrow's theorem for 3 voters is Nipkow's
general result, not re-proved here.

Which row drops which premise:

- unrestricted domain: A0106 (2 voters), A0107 (3 voters);
- completeness: A0109;
- asymmetry: no row (see below);
- transitivity: A0104 (2 voters), A0105 (3 voters);
- weak Pareto: A0102;
- IIA: A0103;
- non-dictatorship: A0101;
- at least three alternatives: A0108.

**Asymmetry has no row.** With the definitions above (a dictator's every strict preference is
social), a search over all 2^21 rules for 2 voters and 3 alternatives that satisfy IIA (a Python
script run while writing this page, not a Lean proof) found none that is complete, transitive,
weakly Paretian and non-dictatorial without being asymmetric. At this size asymmetry therefore does
not appear to be independent of the other premises; this is UNCHECKED by Lean.

Each row has a standalone snippet `social-choice/snippets/<id>.lean` and a negative control
`social-choice/controls/<id>_control.lean`. The A0100 control removes each premise in turn from the
theorem and the proof fails; each model control asserts the premise the model drops (for A0106, A0107
also the same rule on every profile) and `decide` refutes it. `bash verify.sh` re-checks all of
them.

## Sources

- Kenneth Arrow, "A difficulty in the concept of social welfare", Journal of Political Economy 58
  (1950) 328-346; Social Choice and Individual Values, 1951. Cited as in Nipkow 2009 (references
  1, 2); not read for this page.
- Tobias Nipkow, "Social Choice Theory in HOL: Arrow and Gibbard-Satterthwaite", Journal of
  Automated Reasoning 43 (2009) 289-304, https://doi.org/10.1007/s10817-009-9147-4; author's copy
  https://www.proof.cit.tum.de/~nipkow/pubs/arrow.pdf. Read.
- Tobias Nipkow, "Arrow and Gibbard-Satterthwaite", Archive of Formal Proofs, 2008,
  https://www.isa-afp.org/entries/ArrowImpossibilityGS.html (theories `Arrow_Utility`,
  `Arrow_Order`, `GS`). `Arrow_Order` and `Arrow_Utility` read.
- John Geanakoplos, "Three brief proofs of Arrow's impossibility theorem", Economic Theory 26
  (2005) 211-215. Cited as in Nipkow 2009 (reference 5); not read for this page.
- Michael Morreau, "Arrow's Theorem", Stanford Encyclopedia of Philosophy (first published 2014,
  substantive revision 7 December 2025), https://plato.stanford.edu/entries/arrows-theorem/. Read
  (Sec. 1, 3.1, 4, 5.1).
- Duncan Black (1948), cited as in the Stanford Encyclopedia entry above; not read for this page.
