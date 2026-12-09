**English** | [Italiano](README.it.md)

# Animal ethics - the argument from marginal cases

Status of the analysis: depth 3: 6 rows, 2: 1 (criteria met on their own, of 7 rows: every premise sourced 7, objections and replies 6, calibrated against a published result 0); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root. Lean: `Proofs/AnimalEthics/MarginalCases.lean`, one block per row
(A0136-A0142); each row has a standalone snippet `animal-ethics/snippets/<id>.lean` and a negative
control `animal-ethics/controls/<id>_control.lean`.

The argument from marginal cases (Singer 1975, F0169, and 1993, F0170; the name is usually traced to
Narveson 1977, F0171) tests a criterion of moral status against the way a property is distributed
across a population. If moral status depends on a property P (rationality, self-awareness, the
capacity to suffer), and some human beings have P to no higher degree than some animals (the
"marginal cases": in the words of the Stanford Encyclopedia, F0167 sec. 1.3.1, "infants, children,
people in comas"), then either those human beings lack the status or those animals have it. The
argument is written here as a premise set, then each main reply as an alternative premise set, with
the premise that carries it. The map of replies follows the Stanford Encyclopedia entries "The Moral
Status of Animals" (F0167) and "The Grounds of Moral Status" (F0168), both read for this page. A
verdict says what follows from which premises; it never says which premise is true.

## Numbers and scale

`deg x` is the degree of P of a being x, a whole number on a stated scale, and `t` a threshold on
the same scale; `Status x` reads "x has the moral status at issue" (for example a right not to be
used in research or killed for food). The general claims are proved for any scale, any threshold
and any beings satisfying the stated premises; numbers appear only in the two models (A0136,
A0137), where they are illustrative.

## Rows

| id | argument | verdict (Lean) | premise that decides | source |
|----|----------|----------------|----------------------|--------|
| A0136 | The argument from marginal cases: consistency ("equal degree of P, equal status") and a human with P to the same degree as an animal (`amc_dilemma`); a criterion "status exactly when P reaches t" (`amc_threshold_gives_consistency`) | VALID: either the human lacks the status or the animal has it (`amc_dilemma`); VALID: a threshold criterion on P alone gives the consistency premise (`amc_threshold_gives_consistency`); without consistency the conclusion fails in a two-being model (`amc_without_consistency_model`) | consistency; the replies A0137, A0139 and A0140 each reject it for P alone, and A0141 is Singer's reply to them | F0169, F0170, F0171; F0167 sec. 1.3.1 |
| A0137 | Kind-based (species-norm) view: status if the being's own degree of P OR the norm of its species reaches t (`kind_view_splits_equal_degree`, `kind_view_rejects_consistency`, `kind_view_protects_every_human`, `kind_view_model`) | VALID: a human and an animal of equal degree below t differ in status when only the human's species norm reaches t (`kind_view_splits_equal_degree`); VALID: the view rejects the consistency premise of A0136 (`kind_view_rejects_consistency`); VALID: every member of the human species has the status, through the root-capacity criterion M5 of the abortion domain, imported (`kind_view_protects_every_human`); CONSISTENT: a model of its premises (`kind_view_model`) | the kind rule (Cohen's premise): the norm of the species counts, not only the individual's degree | Cohen 1986, F0172, and possibly Scanlon 1998, F0174, as reported in F0168 sec. 5.4 |
| A0138 | Objection of arbitrariness to the kind-based view: the same individual, its own P unchanged, before and after the norm of its species changes (McMahan's "Superchimps", as reported in F0168 sec. 5.4) (`kind_view_status_moves_with_norm`, `kind_view_vs_own_properties`) | VALID: under the kind rule the being gains the status when only its species changes (`kind_view_status_moves_with_norm`); INCONSISTENT: the kind rule, that case, and "status does not change when nothing about the being changes" (`kind_view_vs_own_properties`) | the premise that status depends on the being itself; a defender of A0137 rejects it | F0168 sec. 5.4 (Feinberg 1980, Sumner 1981, McMahan 2002, F0003, as reported there) |
| A0139 | Relational view: status if the degree of P reaches t OR the being stands in a relation (being someone's child) (`relational_view_splits_equal_degree`, `relational_view_rejects_consistency`) | VALID: a human and an animal of equal degree below t differ in status when only the human stands in the relation (`relational_view_splits_equal_degree`); VALID: the view rejects the consistency premise of A0136 (`relational_view_rejects_consistency`) | the relational rule (Kittay's premise): a relation, not P alone, grounds the status | Kittay 2005, F0173, as reported in F0168 sec. 5.5; Nozick 1997 and possibly Scanlon 1998, F0174, as reported there |
| A0140 | Potentiality reply: status if the degree of P OR the degree the being can develop without losing its identity reaches t (`potentiality_covers_infant`); its objection, a human with severe and permanent impairment (`potentiality_vs_every_human`) | VALID: an infant below t with that potential has the status, an animal of the same degree without it has not (`potentiality_covers_infant`); INCONSISTENT: the potentiality rule, a permanent impairment below t, and "every human has the status" (`potentiality_vs_every_human`) | the potentiality rule; against it, the permanence of the impairment (F0168 sec. 5.2: these accounts are "underinclusive") | F0168 sec. 5.2 |
| A0141 | Singer's reply to the kind-based and relational views: status follows the being's own capacities, so species membership or a relation is not a morally relevant difference (`singer_reply_vs_split_verdicts`) | INCONSISTENT: Singer's premise, equal degree, the human with the status and the animal without it (`singer_reply_vs_split_verdicts`) | Singer's premise, which is the consistency premise of A0136 restated; the split verdicts of A0137 and A0139 reject it | Singer 1974, F0175, as quoted in F0167 sec. 1.1 ("The pattern is the same in each case"); Singer 1993, F0170, as reported in F0168 |
| A0142 | Cross-domain: the same threshold criterion on P, used in the abortion domain to deny the status to the early embryo, applied to animals and to the newborn (`same_threshold_both_domains`, `same_threshold_newborn`, with M1 of the abortion domain imported) | VALID: for P = sentience, the criterion that denies the status to the embryo grants it to every animal whose degree reaches t (`same_threshold_both_domains`); INCONSISTENT: the criterion, a newborn below t, and "the newborn has the status" (`same_threshold_newborn`) | the threshold criterion itself: a position that keeps it for the embryo keeps it for the animal and the newborn too | F0167 sec. 1.4; F0168 sec. 5.1; abortion domain, `Proofs/Abortion/Phase2Criteria.lean` (M1, M3) |

How the rows fit together. A0136 shows that the argument needs exactly one contested premise,
consistency on P alone, and that a criterion "status exactly when P reaches t" supplies it. The
replies A0137, A0139 and A0140 keep the human verdict by adding a second route to the status (the
species norm, a relation, the potential), and each of them proves that consistency on P alone then
fails; A0138 and the second half of A0140 are objections to two of those routes, each with the
premise that carries it; A0141 is Singer's reply, which restates consistency as a premise about the
being's own capacities and so is INCONSISTENT with the split verdicts. Which premise to keep is not
decided here.

Reuse of the abortion domain. The kind-based rule of A0137 is the root-capacity criterion M5 of
`Proofs/Abortion/Phase2Criteria.lean` (the capacity for P rooted in the kind), and the INCONSISTENT
half of A0142 is M1 of the same file (an occurrent criterion and a born human who lacks P): both are
imported and applied, not restated. The potentiality premise of the abortion domain (A3 in
`Proofs/Abortion/Abortion.lean`) is a premise about acts of killing, not about a threshold of
status, so A0140 states its own potentiality rule from F0168 sec. 5.2 and does not import it.

Each negative control removes or weakens the premise named in its marker and the proof fails; for
A0136 the control claims the dilemma for the two beings of `amc_without_consistency_model` and
`decide` refutes it. `bash verify.sh` re-checks all of them.

## Sources

- F0167: Lori Gruen, "The Moral Status of Animals", Stanford Encyclopedia of Philosophy (first
  published 2003, substantive revision 12 August 2024),
  https://plato.stanford.edu/entries/moral-animal/. Read (sec. 1.1, 1.3.1, 1.4).
- F0168: Agnieszka Jaworska and Julie Tannenbaum, "The Grounds of Moral Status", Stanford
  Encyclopedia of Philosophy (first published 2013, substantive revision 3 March 2021),
  https://plato.stanford.edu/entries/grounds-moral-status/. Read (sec. 5.1, 5.2, 5.4, 5.5).
- F0169: Peter Singer, Animal Liberation, 1975. Not read for this page.
- F0170: Peter Singer, Practical Ethics, 2nd edition, Cambridge University Press, 1993. As reported
  in F0168; not read for this page.
- F0171: Jan Narveson, "Animal Rights", Canadian Journal of Philosophy 7 (1977). Not read for this
  page; the attribution of the name follows the usual account in the literature.
- F0172: Carl Cohen, "The Case for the Use of Animals in Biomedical Research", New England Journal
  of Medicine 315 (1986) 865-870. As reported in F0168 sec. 5.4; not read for this page.
- F0173: Eva Feder Kittay, "At the Margins of Moral Personhood", Ethics 116 (2005) 100-131. As
  reported in F0168 sec. 5.5; not read for this page.
- F0174: T. M. Scanlon, What We Owe to Each Other, Harvard University Press, 1998. As reported in
  F0168 sec. 5.4 and 5.5 ("possibly"); not read for this page.
- F0175: Peter Singer, 1974, as quoted in F0167 sec. 1.1; not read for this page.
- F0003: Jeff McMahan (registered in the abortion domain); the "Superchimps" example as reported
  in F0168 sec. 5.4.
