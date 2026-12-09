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
| A0119 | Voluntary active euthanasia: the ban on killing an innocent person (P5 of the abortion argument A1), the value of a future (M1, Marquis), and the other side's request premise | VALID: P5 forbids it, with P1 (every human organism is a person) and the case premises that the patient is a human organism, is innocent and is killed, by the abortion theorem A1 (`EL1_vae_ban_from_substance`); VALID: M1 forbids it when the patient's future is valuable, by A2 (`EL1_vae_ban_from_future`); VALID: the request premise permits a requested killing of a patient whose future is not a good to them (`noGoodFuture`, a hypothesis of this proof) (`EL1_vae_permitted_by_request`); INCONSISTENT: P5 with the permission, given that the patient is a person, innocent and killed, by the abortion theorem C1 (`EL1_ban_vs_permission_inconsistent`); CONSISTENT: M1 with the request premise and a permitted euthanasia (`EL1_future_account_model`) | for P5: the universal premise P1, which agreement that this patient is a person does not establish, and whether the patient counts as innocent and the act as a killing; for M1: M2, whether the patient's future is valuable, which the permission proof denies for this patient |
| A0120 | Withdrawing life-sustaining treatment at the patient's request: Thomson's T2 read for treatment, the categorical ban of IVF1, and the classification of the withdrawal | VALID: the refusal permission permits it, by the abortion theorem B2 (`EL2_withdrawal_permitted`); INCONSISTENT: the categorical ban + the refusal permission + "withdrawal at request kills an innocent", with the case premises that the act withdraws treatment and is requested, by IVF1 (`EL2_ban_refusal_killing_inconsistent`); CONSISTENT: the ban and the refusal permission together when withdrawal is letting die and euthanasia is killing (`EL2_letting_die_model`) | `withdrawalKills`: whether withdrawing treatment is a killing or a letting die (the doing/allowing distinction) |
| A0121 | Palliative sedation with a foreseen hastening of death: both clauses of double effect (DE1 of the abortion domain, the means clause; the side-effect clause restated with four conditions modelled on Mangan's formulation as the SEP entry reports it; unlike his, they do not require that the good effect be intended, and the third says the bad effect is not intended as a means, `IntendedAsMeans`) | VALID: the side-effect clause permits the sedation, given that the sedation is a good or indifferent act, that the hastening of death is neither intended nor intended as the means of the relief, and that the relief outweighs it (`EL3_sedation_permitted`); VALID: the means clause forbids euthanasia, given `deathIsMeans` (the death is intended as the means of the relief) (`EL3_vae_forbidden_as_means`); INCONSISTENT: the side-effect clause with a ban on every act that hastens the death of an innocent, given the same four conditions for the sedation and that it hastens the death of an innocent, by IVF1 (`EL3_side_effect_vs_hastening_ban_inconsistent`); CONSISTENT: both clauses, sedation permitted and euthanasia forbidden (`EL3_double_effect_model`) | `notMeans` and `notIntended`: whether the death is a side effect, or intended, or the means of the relief; the other two conditions, `goodAct` and `proportionate`, are moral judgments the permission also needs |
| A0122 | Assisted suicide: P5 applied to the suicide as a killing (that its victim is the agent is the page's reading, not part of the Lean statement), with complicity; against it, autonomy over self-regarding choices, with a permission to assist | VALID: P5 applied to the suicide and complicity forbid the assistance, with the case premises that the suicide is a killing whose victim is a person and innocent and that the act assists it (`selfKilling`, `hP`, `hI`, `assists`) (`EL4_assistance_forbidden`); VALID: autonomy and the permission to assist permit it, with the case premises that the suicide is a self-regarding choice, that the act assists it and that the assistance is requested (`choice`, `assists`, `requested`) (`EL4_assistance_permitted`); INCONSISTENT: P5 applied to the suicide with autonomy, by the abortion theorem C1 (`EL4_self_killing_ban_vs_autonomy_inconsistent`) | `selfKilling`: whether the suicide is a killing that P5 covers; in Lean it says only `Kills suicide`, with no agent function, so reading the victim as the agent is the page's interpretation |
| A0123 | One premise set across both domains: Thomson's T2 in the form of B2 (withdrawal of support with consent; A0013, the rape-case position, rests on its own premises TR1, KS3 and V4, which are not modelled), ME1 (ensuring death is killing), DR8 (the qualified norm of A0001), the refusal permission (A0120) and double effect (A0121); against it, the equivalence of killing and letting die (Rachels) | INCONSISTENT: the equivalence + the refusal permission + the categorical ban + "euthanasia kills an innocent" + the premise that this euthanasia is the counterpart of this withdrawal (the same patient, the circumstances otherwise alike), with the case premises that the act withdraws treatment and is requested, by IVF1 (`EL5_equivalence_inconsistent`); INCONSISTENT: "it will die anyway, so it may be killed" (the lethal-anomaly argument of the abortion domain) with a ban on killing a terminal patient, by LA1 (`EL5_will_die_anyway_link`); CONSISTENT: T2, ME1, DR8, A0120 and A0121 in one model of both domains, with withdrawal of support, withdrawal of treatment and sedation permitted, feticide, euthanasia and assisted suicide not, and withdrawal of treatment and euthanasia counterparts (`EL5_two_domain_model`) | `equivalence`: in the model it fails for that counterpart pair; a holder of the premises named above gets consistent verdicts in both domains by rejecting it, and a holder of the equivalence who keeps the case premises (`withdraws`, `requested`) must drop the ban, the refusal permission, "euthanasia kills an innocent" or the premise that the two acts are counterparts |

### What the rows show, and what they do not

- **The same premises do give consistent verdicts** when they are T2 (in the form of B2), ME1 and
  DR8 together with the refusal permission and double effect: A0123 gives one model of all of them
  over both domains. In that model the line runs between withdrawing (support or treatment) and
  ensuring death (feticide, euthanasia, assisted suicide). The premises that row A0013 cites (TR1,
  KS3, V4) are not in that model.
- **Conflicting sets.** A categorical ban on killing innocents conflicts with a permission to
  withdraw treatment at request together with the premise that the withdrawal is a killing
  of an innocent (A0120); the proof also uses the case premises that the act withdraws treatment and is
  requested. The model of A0120 removes only the classification and shows that the rest is
  consistent without it; no other deletion is checked, so the set is not claimed to be minimal.
  The equivalence of killing and letting die, applied to a euthanasia that is the counterpart of a
  requested withdrawal (the same patient, the circumstances otherwise alike), turns the refusal
  permission into a permission for that killing, which the ban forbids (A0123); without such a
  counterpart pair these premises do not conflict. The "will die anyway" argument of the abortion
  domain is inconsistent with a ban on killing a terminal patient (A0123, the abortion theorem LA1
  applied unchanged).
- **Which premise to drop is not decided here.** Each inconsistency names the premises that cannot
  all hold; Lean says nothing about which one is false.
- **Not shown.** A model is given only where the row says CONSISTENT; no row claims that a premise
  is necessary for its verdict, except where a model names it (`tools/controls.tsv`, column
  `claim`).

### Premises in words and their sources

- **P5, the ban on killing an innocent person (A0119, A0122)**: the moral premise of the abortion
  argument A1 (`Proofs/Abortion/Abortion.lean`), reused unchanged. The proof of A0119 also uses P1,
  that every human organism is a person (a universal premise of A1), and P2, that the patient is a
  human organism; that this patient is a person is commonly agreed, but that agreement does not
  establish the universal P1. In A0122 `selfKilling` says only that the suicide is a killing
  (`Kills suicide`): the theorem has a victim function and no agent function, so applying P5 to a
  killing whose victim is the agent is an interpretation of this page, stated as such.
- **M1, the value of a future (A0119)**: Marquis 1989 (F0154), premise M1 of A2, reused unchanged;
  Marquis's "prima facie" qualifier is dropped as in A2. M2, that the patient's future is valuable,
  is what the ban needs. The permission proof assumes the opposite for this patient
  (`noGoodFuture`); that is a hypothesis of that proof, not a commitment of everyone who favours
  honouring a request.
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
  own fixed cases), with four conditions modelled on Mangan's formulation as the SEP entry "Doctrine of Double
  Effect" (F0101) reports it. In that formulation the act is good or indifferent in itself, the
  good effect and not the bad one is intended, the good effect is not produced by means of the bad
  one, and there is a proportionate reason. The four Lean premises (`goodAct`, `notIntended`,
  `notMeans`, `proportionate`) differ from it: they do not require that the good effect be
  intended, and the third says the bad effect is not intended as a means (`IntendedAsMeans`), not
  that it does not cause the good one. Writing them so is this page's reconstruction. That the sedation hastens death is a premise
  about the case considered, not an empirical claim made here.
- **The categorical ban (A0120, A0121, A0123)**: `noKillingInnocents` of IVF1 (abortion row
  A0004), reused unchanged; in A0121 the same theorem is applied with "hastens the death of an
  innocent" in place of "kills an innocent".
- **The equivalence of killing and letting die (A0123)**: Rachels 1975 (F0153), written as a premise
  (if letting a patient die at request is permissible, so is killing the same patient at request
  in the same circumstances); a paraphrase, not a quotation. The premise `counterpart` says that
  the euthanasia and the withdrawal are such a pair (the same patient, the circumstances otherwise
  alike, which is what Rachels's comparison turns on); the conflict of A0123 needs it.
- **"It will die anyway" (A0123)**: LA1 of `Proofs/Abortion/Phase2Remaining.lean`, reused unchanged.
- **ME1, DR8 and T2 in the model (A0123)**: T2 in the form of B2 (the abortion row A0013
  rests on its own premises, TR1, KS3 and V4, which are not in the model), and ME1 and DR8 of the
  abortion row A0001, here as clauses of the model.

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
