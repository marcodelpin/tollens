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
capacity to suffer), and some human beings have P to the same degree as some animals (the
"marginal cases": in the words of the Stanford Encyclopedia, F0167 sec. 1.3.1, "infants, children,
people in comas"), then either those human beings lack the status or those animals have it. The
proof (A0136) covers equal degrees only; for a human with a lower degree than the animal the same
conclusion needs a further premise, that status is monotone in P, which is not formalized here. The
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
| A0136 | The argument from marginal cases: consistency ("equal degree of P, equal status") and a human with P to the same degree as an animal (`amc_dilemma`); a criterion "status exactly when P reaches t" (`amc_threshold_gives_consistency`) | VALID: for a human and an animal of equal degree, either the human lacks the status or the animal has it (`amc_dilemma`); VALID: a threshold criterion on P alone gives the consistency premise (`amc_threshold_gives_consistency`); without consistency the conclusion fails in a two-being model (`amc_without_consistency_model`) | consistency; the replies A0137, A0139 and A0140 each reject it for P alone, and A0141 restates it, in a form reconstructed from Singer, against them | F0169, F0170, F0171; F0167 sec. 1.3.1 |
| A0137 | Kind-based (species-norm) view: status if the being's own degree of P OR the norm of its species reaches t (`routes`), completed with the RECONSTRUCTED premise that these are the only routes (`onlyRoutes`) (`kind_view_splits_equal_degree`, `kind_view_rejects_consistency`, `kind_view_protects_every_human`, `kind_view_model`) | VALID: with `routes` and `onlyRoutes`, a human and an animal of equal degree below t differ in status when only the human's species norm reaches t (`kind_view_splits_equal_degree`); VALID: with the same premises the view rejects the consistency premise of A0136 (`kind_view_rejects_consistency`); VALID: from `routes` and `humanNorm` (the norm of the human species reaches t), without `onlyRoutes`, every member of the human species has the status, through the root-capacity criterion M5 of the abortion domain, imported (`kind_view_protects_every_human`); CONSISTENT: a model of its premises, `onlyRoutes` included (`kind_view_model`) | the kind rule (Cohen's premise, `routes`): the norm of the species is a sufficient route, not only the individual's degree; denying the animal the status needs `onlyRoutes`, added by this formalization and not attributed to Cohen | Cohen 1986, F0172 (rights for members of a kind whose members are capable of moral judgment), and possibly Scanlon 1998, F0174, as reported in F0168 sec. 5.4 |
| A0138 | Objection of arbitrariness to the kind-based view: the same individual, its own P unchanged and still a member of the same species, before and after the norm of its species changes (McMahan's "Superchimps", as reported in F0168 sec. 5.4) (`kind_view_status_moves_with_norm`, `kind_view_vs_own_properties`) | VALID: under the kind rule (`routes2` after the change, `onlyRoutes1` before it) a being with degree below t gains the status when the norm of its species, below t before, reaches t after (`kind_view_status_moves_with_norm`); INCONSISTENT: the kind rule, that case, and "status does not change when nothing about the being changes" (`kind_view_vs_own_properties`) | the premise that status depends on the being itself; a defender of A0137 rejects it | F0168 sec. 5.4 (Feinberg 1980, Sumner 1981, McMahan 2002, F0003, as reported there) |
| A0139 | Relational view: status if the degree of P reaches t OR the being stands in a relation (being someone's child) (`routes`), completed with the RECONSTRUCTED premise that these are the only routes (`onlyRoutes`) (`relational_view_splits_equal_degree`, `relational_view_rejects_consistency`) | VALID: with `routes` and `onlyRoutes`, a human and an animal of equal degree below t differ in status when only the human stands in the relation (`relational_view_splits_equal_degree`); VALID: with the same premises the view rejects the consistency premise of A0136 (`relational_view_rejects_consistency`) | the relational rule (Kittay's premise, `routes`): a relation suffices for the status; the entry attributes the relation to Kittay, and the capacity route is the other disjunct of the accounts of F0168 sec. 5.5; denying the animal the status needs `onlyRoutes`, added by this formalization and not attributed to Kittay | Kittay 2005, F0173, as reported in F0168 sec. 5.5; Nozick 1997 and possibly Scanlon 1998, F0174, as reported there |
| A0140 | Potentiality reply: status if the degree of P OR the degree the being can develop without losing its identity reaches t (`routes`), with `onlyRoutes`, the necessary half of the account as F0168 sec. 5.2 states it (necessary and sufficient) (`potentiality_covers_infant`); its objection, a human with severe and permanent impairment (`potentiality_vs_every_human`) | VALID: with `routes` and `onlyRoutes`, an infant below t with that potential has the status, an animal of the same degree without it has not (`potentiality_covers_infant`); INCONSISTENT: `onlyRoutes`, a permanent impairment below t, and "every human has the status" (`potentiality_vs_every_human`) | the potentiality rule; against it, the permanence of the impairment (F0168 sec. 5.2: these accounts are "underinclusive"); the objection needs `onlyRoutes`: the sufficient condition alone does not exclude another route for that human | F0168 sec. 5.2 |
| A0141 | A reply RECONSTRUCTED from Singer to the kind-based and relational views: species membership is not a morally relevant difference; the premise used is that equality on the selected P gives the same status (`singer_reply_vs_split_verdicts`) | INCONSISTENT: the premise `ownCapacities`, equal degree, the human with the status and the animal without it (`singer_reply_vs_split_verdicts`) | `ownCapacities`, the consistency premise of A0136 restated; it is stronger than Singer's own principle, equal consideration of interests, which he says "may lead to different treatment and different rights" (F0175), so it is this formalization's premise, not Singer's; the split verdicts of A0137 and A0139 reject it | Singer 1974, F0175 ("The pattern is the same in each case", also quoted in F0167 sec. 1.1); Singer 1993, F0170, as reported in F0168 |
| A0142 | Cross-domain: the threshold form of criterion on P ("status exactly when P reaches t"), used in the abortion domain to deny the status to the early embryo, applied to animals and to the newborn (`same_threshold_both_domains`, `same_threshold_newborn`, with M1 of the abortion domain imported) | VALID: for P = sentience, the criterion that denies the status to the embryo grants it, with the same P and t, to every animal whose degree reaches t (`same_threshold_both_domains`); INCONSISTENT: a criterion of the same form, a newborn below its t, and "the newborn has the status" (`same_threshold_newborn`) | the threshold form: a position that keeps it for the embryo with P = sentience keeps it for the animal; the newborn case uses P = sophisticated cognitive capacities, and the two theorems quantify P and t separately, so applying ONE criterion to all three cases needs the three on one scale, which neither theorem assumes | F0167 sec. 1.4; F0168 sec. 5.1; abortion domain, `Proofs/Abortion/Phase2Criteria.lean` (M1, M3) |

How the rows fit together. A0136 shows that the argument needs exactly one contested premise,
consistency on P alone, and that a criterion "status exactly when P reaches t" supplies it. The
replies A0137, A0139 and A0140 keep the human verdict by adding a second route to the status (the
species norm, a relation, the potential); the sources of A0137 and A0139 present the second route as sufficient, and F0168 sec. 5.2
states the potentiality account as necessary and sufficient; to deny the animal the status each
proof also uses the premise that the two routes are the only ones (`onlyRoutes`), which this
formalization adds for A0137 and A0139 and which is the necessary half of the account for A0140. With it, each reply proves that consistency on P
alone fails; A0138 and the second half of A0140 are objections to two of those routes, each with the
premise that carries it; A0141 restates consistency as a premise about the being's own capacities,
reconstructed from Singer and stronger than his principle of equal consideration, and so is
INCONSISTENT with the split verdicts. Which premise to keep is not decided here.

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
- F0175: Peter Singer, "All Animals Are Equal", Philosophic Exchange, 1974. Read in a reprint
  for the two sentences quoted on this page; also quoted in F0167 sec. 1.1.
- F0003: Jeff McMahan (registered in the abortion domain); the "Superchimps" example as reported
  in F0168 sec. 5.4.
