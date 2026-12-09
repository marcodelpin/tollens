**English** | [Italiano](README.it.md)

# End of life - the premises of the abortion domain, reused

Status of the analysis: depth 2: 5 rows (criteria met on their own, of 5 rows: every premise sourced 5, objections and replies 0, calibrated against a published result 0); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root. Lean: `Proofs/EndOfLife/EndOfLife.lean`, one block per row
(A0119-A0123); each row has a standalone snippet `end-of-life/snippets/<id>.lean` and a negative
control `end-of-life/controls/<id>_control.lean`.

This domain tests REUSE. The moral premises already formalized in the abortion domain (the ban on
killing an innocent person, the value of a future, Thomson's permission to withdraw support with
consent, double effect, the categorical ban of IVF1, the "will die anyway" argument) are applied,
unchanged, to four end-of-life questions: voluntary active euthanasia, withdrawing
life-sustaining treatment at the patient's request, palliative sedation with a foreseen hastening
of death, and assisted suicide. The question is whether the same premises give consistent verdicts
in both domains, and, where they do not, which premises conflict.

How a premise is reused. The abortion theorems are stated for any type of acts and beings; the act
they speak of is a bound variable (named `abortion` or `rapeCase` there). The end-of-life theorems
are proved by APPLYING the abortion theorem to the end-of-life act: Lean then checks that the
premise, word for word the same formula, gives the stated verdict on the new act. Where no premise
of the abortion domain fits, the premise is restated, and the row and the Lean doc comment say why.
A verdict says what follows from which premises; it never says which premise is true.

## The premise sets

| id | premise set | verdicts | premise that decides |
|----|-------------|----------|----------------------|
| A0119 | Voluntary active euthanasia: the ban on killing an innocent person (P5 of the abortion argument A1), the value of a future (M1, Marquis), and the other side's request premise | VALID: P5 forbids it, by the abortion theorem A1 (`EL1_vae_ban_from_substance`); VALID: M1 forbids it when the patient's future is valuable, by A2 (`EL1_vae_ban_from_future`); VALID: the request premise permits it (`EL1_vae_permitted_by_request`); INCONSISTENT: P5 with the permission, by the abortion theorem C1 (`EL1_ban_vs_permission_inconsistent`); CONSISTENT: M1 with the request premise and a permitted euthanasia (`EL1_future_account_model`) | for P5: whether the patient counts as innocent and the act as a killing; for M1: M2, whether the patient's future is valuable, which is where the two sides part |
| A0120 | Withdrawing life-sustaining treatment at the patient's request: Thomson's T2 read for treatment, the categorical ban of IVF1, and the classification of the withdrawal | VALID: the refusal permission permits it, by the abortion theorem B2 (`EL2_withdrawal_permitted`); INCONSISTENT: the categorical ban + the refusal permission + "withdrawal at request kills an innocent", by IVF1 (`EL2_ban_refusal_killing_inconsistent`); CONSISTENT: the ban and the refusal permission together when withdrawal is letting die and euthanasia is killing (`EL2_letting_die_model`) | `withdrawalKills`: whether withdrawing treatment is a killing or a letting die (the doing/allowing distinction) |
| A0121 | Palliative sedation with a foreseen hastening of death: both clauses of double effect (DE1 of the abortion domain, the means clause; the side-effect clause restated) | VALID: the side-effect clause permits the sedation (`EL3_sedation_permitted`); VALID: the means clause forbids euthanasia (`EL3_vae_forbidden_as_means`); INCONSISTENT: the side-effect clause with a ban on every act that hastens the death of an innocent, by IVF1 (`EL3_side_effect_vs_hastening_ban_inconsistent`); CONSISTENT: both clauses, sedation permitted and euthanasia forbidden (`EL3_double_effect_model`) | `notMeans`: whether the death is a side effect or the means of the relief |
| A0122 | Assisted suicide: P5 read as covering self-killing, with complicity; against it, autonomy over self-regarding choices, with a permission to assist | VALID: P5 over self-killing and complicity forbid the assistance (`EL4_assistance_forbidden`); VALID: autonomy and the permission to assist permit it (`EL4_assistance_permitted`); INCONSISTENT: P5 over self-killing with autonomy, by the abortion theorem C1 (`EL4_self_killing_ban_vs_autonomy_inconsistent`) | `selfKilling`: whether P5 covers a killing whose victim is the agent |
| A0123 | One premise set across both domains: the premises of A0013 (Thomson's T2), ME1 (ensuring death is killing), DR8 (the qualified norm of A0001), the refusal permission (A0120) and double effect (A0121); against it, the equivalence of killing and letting die (Rachels) | INCONSISTENT: the equivalence + the refusal permission + the categorical ban + "euthanasia kills an innocent", by IVF1 (`EL5_equivalence_inconsistent`); INCONSISTENT: "it will die anyway, so it may be killed" (the lethal-anomaly argument of the abortion domain) with a ban on killing a terminal patient, by LA1 (`EL5_will_die_anyway_link`); CONSISTENT: the premises of A0013, ME1, DR8, A0120 and A0121 in one model of both domains, with withdrawal of support, withdrawal of treatment and sedation permitted, feticide, euthanasia and assisted suicide not (`EL5_two_domain_model`) | `equivalence`: in the model it fails; a holder of the abortion premises named above gets consistent verdicts in both domains by rejecting it, and a holder of the equivalence must drop the ban, the refusal permission or "euthanasia kills an innocent" |

### What the rows show, and what they do not

- **The same premises do give consistent verdicts** when they are the premises of A0013, ME1 and
  DR8 together with the refusal permission and double effect: A0123 gives one model of all of them
  over both domains. In that model the line runs between withdrawing (support or treatment) and
  ensuring death (feticide, euthanasia, assisted suicide).
- **Minimal conflicting sets.** A categorical ban on killing innocents is inconsistent with a
  permission to withdraw treatment at request only together with the premise that the withdrawal
  is a killing (A0120): the three claims are the conflicting set, and the model of A0120 shows that
  the ban and the permission alone are consistent. The equivalence of killing and letting die
  turns the refusal permission into a permission to kill on request, which the ban forbids
  (A0123). The "will die anyway" argument of the abortion domain is inconsistent with a ban on
  killing a terminal patient (A0123, the abortion theorem LA1 applied unchanged).
- **Which premise to drop is not decided here.** Each inconsistency names the premises that cannot
  all hold; Lean says nothing about which one is false.
- **Not shown.** A model is given only where the row says CONSISTENT; no row claims that a premise
  is necessary for its verdict, except where a model names it (`tools/controls.tsv`, column
  `claim`).

### Premises in words and their sources

- **P5, the ban on killing an innocent person (A0119, A0122)**: the moral premise of the abortion
  argument A1 (`Proofs/Abortion/Abortion.lean`), reused unchanged; for a patient, the premises that
  a human organism is a person (P1, P2) are not disputed. Reading P5 as covering a killing whose
  victim is the agent (A0122, `selfKilling`) is an interpretive premise, stated as such.
- **M1, the value of a future (A0119)**: Marquis 1989 (F0154), premise M1 of A2, reused unchanged;
  Marquis's "prima facie" qualifier is dropped as in A2. M2, that the patient's future is valuable,
  is the premise the request side denies.
- **The request premise (A0119), autonomy and the permission to assist (A0122)**: the positions
  surveyed in the Stanford Encyclopedia of Philosophy entry "Voluntary Euthanasia" (F0155),
  restated because no premise of the abortion domain speaks of a killing requested by the one
  killed (Q3 of B1 requires that the one killed is not a person; T2 of B2 is the consent of the one
  who withdraws support).
- **The refusal permission (A0120)**: the formula of Thomson's T2 (Thomson 1971, F0006), applied
  through the abortion theorem B2 with "withdraws treatment" for "withdraws bodily support" and
  the patient's request for the consent. Same formula, another reading: logic does not decide
  whether a holder of T2 holds this reading too. The classification of withdrawal as a killing or
  a letting die is the doing/allowing question (SEP "Doing vs. Allowing Harm", F0103).
- **Double effect (A0121, A0123)**: the means clause is `doubleEffect` of DE1 (abortion row A0020);
  the side-effect clause is restated in a general form (the trolley row A0074 states it over its
  own fixed cases); both as in the SEP entry "Doctrine of Double Effect" (F0101). That the sedation
  hastens death is a premise about the case considered, not an empirical claim made here.
- **The categorical ban (A0120, A0121, A0123)**: `noKillingInnocents` of IVF1 (abortion row
  A0004), reused unchanged; in A0121 the same theorem is applied with "hastens the death of an
  innocent" in place of "kills an innocent".
- **The equivalence of killing and letting die (A0123)**: Rachels 1975 (F0153), written as a premise
  (if letting a patient die at request is permissible, so is killing the same patient at request
  in the same circumstances); a paraphrase, not a quotation.
- **"It will die anyway" (A0123)**: LA1 of `Proofs/Abortion/Phase2Remaining.lean`, reused unchanged.
- **ME1, DR8 and T2 in the model (A0123)**: the premises of abortion rows A0001 and A0013, here
  as clauses of the model.

The works named above were not re-read for this page: their positions are taken as the abortion
and classics pages state them, or as summarized in the SEP entries named.

## Legal provisions

No row of this page rests on a legal provision. A later topic formalizes a court ruling.

## How to verify

```
bash verify.sh                           # all tables, the end-of-life table last
lean end-of-life/snippets/A0123.lean        # one row
lake build                               # the whole library, Proofs/EndOfLife/EndOfLife.lean included
```
