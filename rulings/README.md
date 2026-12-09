**English** | [Italiano](README.it.md)

# Court rulings

Status of the analysis: depth 3: 2 rows, 2: 4 (criteria met on their own, of 6 rows: every premise sourced 6, objections and replies 2, calibrated against a published result 0); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root. This domain formalizes the reasoning of court rulings from their
official text: the legal provisions and findings a ruling relies on, the step that takes it to its
decision, and the positions it reports and rejects. Lean checks that the decision follows from the
premises as stated; whether a premise is a faithful reading of the ruling is not checked by Lean.

## First entry: Corte costituzionale, ordinanza 207/2018 and sentenza 242/2019 (the Cappato case)

The Corte d'assise di Milano, trying M. C. for having helped F. A. to reach a clinic in Switzerland
where F. A. ended his life, asked the Constitutional Court whether art. 580 of the criminal code
(aid to suicide) is compatible with the Constitution. With ordinanza n. 207 of 2018 the court
stated its reasons and adjourned the hearing to give Parliament time to legislate; with sentenza
n. 242 of 2019 it declared art. 580 unconstitutional "nella parte in cui non esclude la
punibilita'" of whoever facilitates the suicide of a person in four conditions, under procedural
conditions (par. 8).

**No dissenting opinion exists.** Decisions of the Italian Constitutional Court are issued by the
court as a whole and no separate or dissenting opinion is published. The opposing side is
therefore formalized from the positions the ruling itself reports, each attributed: the
Avvocatura generale dello Stato (for the President of the Council of Ministers, intervening), and
the principle the referring court ascribes to the 1930 text.

### The four conditions and the procedural conditions

In the court's words (242/2019, par. 2.3, quoting 207/2018) the person is "(a) affetta da una
patologia irreversibile e (b) fonte di sofferenze fisiche o psicologiche, che trova assolutamente
intollerabili, la quale sia (c) tenuta in vita a mezzo di trattamenti di sostegno vitale, ma resti
(d) capace di prendere decisioni libere e consapevoli" (translation, ours: "(a) affected by an
irreversible pathology and (b) [the pathology] a source of physical or psychological suffering
that the person finds absolutely intolerable, who is (c) kept alive by life-sustaining treatment, but remains (d)
capable of taking free and informed decisions"). In Lean: `Irreversible`, `Intolerable`,
`Sustained`, `Capable`. The procedural conditions (par. 8): the conditions and the manner of
execution verified by a public structure of the national health service, after the opinion of the
competent ethics committee (`Verified`).

### The court's argument

- **The step from law n. 219/2017 (A0124).** Law n. 219/2017 gives every person capable of acting
  the right to refuse any treatment, also one needed to survive (art. 1, c. 5), and allows deep
  continuous palliative sedation for suffering refractory to treatment (art. 2, c. 2). The court
  reads these provisions as already allowing a person in the conditions to take "la decisione di
  accogliere la morte" (translation, ours: "the decision to accept death") by refusing life
  support with sedation (par. 2.3).
- **The equal-treatment premise (A0125).** The court's step from refusal to aid (par. 2.3): "non
  vi e' ragione per la quale il medesimo valore debba tradursi in un ostacolo assoluto, penalmente
  presidiato" (translation, ours: "there is no reason why the same value [of life] should become
  an absolute obstacle, protected by criminal law") to the patient's request for help. In Lean
  this is the premise `ratio`; with the court's finding that the absolute ban limits the
  patient's freedom of self-determination in the choice of therapies (`limits`) and the
  constitutional test of 207/2018, par. 9 (`test`), it gives the conclusion. Without `ratio` the
  conclusion does not follow (countermodel).
- **The scope of the exemption (A0129).** The provision as amended exempts aid only when the four
  conditions and the verification all hold; outside them art. 580 still applies. The court also
  rejected the referring court's broader request, that aid which does not influence the decision
  should never be punishable (par. 2.2); that request is reported here, not formalized.

### The positions the ruling reports against the court's conclusion

- **The Avvocatura generale dello Stato (A0126).** As reported in the ruling (Ritenuto in fatto,
  par. 2): the right to refuse treatment "non implicherebbe affatto quello di ottenere un aiuto
  al suicidio" (translation, ours: "would not at all imply that of obtaining help to commit
  suicide"), and the freedom to end one's life must be ensured "usque ad vitae supremum exitum",
  the execution staying with the person alone so that a change of mind remains possible to the
  last instant. The first point denies the court's `ratio` (the countermodel of A0125); the second
  is formalized in A0126.
- **Life as an indisponible good (A0127, A0128).** The referring court describes art. 580 in its
  1930 form as resting on the "principio di sacralita' e indisponibilita' della vita" (Ritenuto in
  fatto, par. 1; translation, ours: "the principle of the sacredness and indisponibility of
  life"). The ruling itself, quoting 207/2018, states that art. 2 of the Constitution gives the
  State "il dovere ... di tutelare la vita di ogni individuo" (par. 2.2; translation, ours: "the
  duty to protect the life of every individual"), and that the ratio of art. 580 is the
  protection of life, "soprattutto delle persone piu' deboli e vulnerabili" (par. 2.2;
  translation, ours: "above all of the weakest and most vulnerable persons"). Two readings of
  indisponibility are formalized: a ban on aid required for every person (A0127), and the
  stronger claim that no person may lawfully take the decision to accept death at all (A0128).

## Rows

| id | argument | verdict (Lean) | premise that decides | source |
|----|----------|----------------|----------------------|--------|
| A0124 | the step from law n. 219/2017: a person in the four conditions may already lawfully take the decision to accept death (`law219_step`) | VALID: from the right to refuse treatment and the sedation provision, with the court's reading of them; irreversibility is not used by this step | the court's reading `refractory`: the sedation provision also covers the suffering caused by a lawful refusal | law n. 219/2017, art. 1 c. 5 and art. 2 c. 2; 242/2019, par. 2.3 |
| A0125 | the court's conclusion: art. 580 c.p. unconstitutional in the part that punishes aid in the four conditions (`unconstitutional_in_part`) | VALID: from the conclusion of A0124, the equal-treatment premise, the limit on self-determination and the constitutional test; without the equal-treatment premise the conclusion fails in a countermodel (`without_ratio_countermodel`) | `ratio`, the equal-treatment premise | 242/2019, par. 2.3 and 8; 207/2018, par. 9 |
| A0126 | the position of the Avvocatura generale dello Stato, an objection reported by the ruling: the ban on aid is required in every case, the four conditions included (`state_position`) | VALID: from its two premises; the court's reply is the equal-treatment premise of A0125 | `reserved`: the execution of the decision must stay with the person alone | 242/2019, Ritenuto in fatto, par. 2 |
| A0127 | the court's premises against "life is an indisponible good", read as a ban required for every person (`court_vs_indisponibility`) | INCONSISTENT: the case found by the court, the conclusion of A0124, the equal-treatment premise and indisponibility imply False; CONSISTENT: any three of the four hold in a model, so the set is minimal (`no_case_model`, `no_lawful_model`, `no_ratio_model`, `no_indisponible_model`) | any one of the four; the court keeps `ratio` and drops `indisponible`, the opposing reading keeps `indisponible` and must drop `ratio` or the conclusion of A0124 | 242/2019, par. 2.2 and 2.3; Ritenuto in fatto, par. 1 |
| A0128 | a strong reading of indisponibility: no person may lawfully take the decision to accept death (`strong_indisponibility_vs_law219`) | INCONSISTENT: with the conclusion of A0124 and the case, without the equal-treatment premise: this reading conflicts with the court's reading of law n. 219/2017, not only with the ruling | `strongIndisponible` against `lawful` | law n. 219/2017; 242/2019, par. 2.3 |
| A0129 | the scope of the exemption: art. 580 c.p. as amended (`exemption_scope`) | VALID: aid to a person not kept alive by life-sustaining treatment, and aid without the verification by a public health structure, stay punishable | `amended`: the exemption needs the four conditions and the verification together | art. 580 c.p. as amended by 242/2019, par. 8 |

Each row has a standalone snippet `rulings/snippets/<id>.lean` and a negative control
`rulings/controls/<id>_control.lean`. Each control weakens the premise named in the "premise that
decides" column and the proof fails: the published proof uses that premise. For A0125 and A0127
the controls also claim, in each model declared in the snippet, the premise the model drops, and
`decide` refutes it: there the models show that the conclusion (A0125) or the conflict (A0127)
needs the premise. `bash verify.sh` re-checks all of them.

What the rows do not claim. They do not say whether a premise is true: the equal-treatment premise
and indisponibility are value judgements, tagged as premises in the snippets. They do not
formalize the whole ruling: the admissibility questions, the court's reasons for adjourning in
207/2018, the reference to art. 117 of the Constitution and the European Convention (absorbed,
par. 8), the rule for facts before publication ("modalita' equivalenti") and the referring court's
request on the penalty are left out.

## Premises in words and their sources

Every premise is a hypothesis of its theorem in `Proofs/Rulings/Cappato.lean`, with a tag line:
`[legal premise]` a provision of law, `[fact]` a finding of the court, `[Court's premise]` a step
the court takes (marked `[interpretive premise]` where it is a reading of a text), `[Avvocatura's
premise]` a premise the ruling attributes to the Avvocatura generale dello Stato, `[moral premise]`
a value judgement. Each line names its source (F id below) and the paragraph.

- A0124: `refusal` and `sedation` (law n. 219/2017, art. 1 c. 5, art. 2 c. 2, F0159); `capacity`,
  `refractory`, `lawfulDeath` (242/2019, par. 2.3, F0156).
- A0125: `lawful` (A0124), `ratio`, `limits` (242/2019, par. 2.3, F0156), `test` (207/2018, par. 9,
  F0157).
- A0126: `reserved`, `rethink` (242/2019, Ritenuto in fatto, par. 2, F0156).
- A0127, A0128: `caseA` (242/2019, par. 2.3, F0156), `lawful`, `ratio` as above, `indisponible`
  and `strongIndisponible` (242/2019, Ritenuto in fatto, par. 1, F0156).
- A0129: `amended` (art. 580 c.p., F0158, as amended by 242/2019, par. 8, F0156).

## Sources

Only official texts are used. The ruling's text on the court's own website could not be read by
the tools used for this page (it asks automated browsers for a check), so the Gazzetta Ufficiale
text was used.

- F0156 Corte costituzionale, sentenza 25 settembre - 22 novembre 2019, n. 242, Gazzetta
  Ufficiale, 1a Serie Speciale - Corte costituzionale, n. 48 of 27-11-2019,
  https://www.gazzettaufficiale.it/eli/gu/2019/11/27/48/s1/pdf. Read (Ritenuto in fatto, par. 1-3;
  Considerato in diritto, par. 2-9).
- F0157 Corte costituzionale, ordinanza 24 ottobre - 16 novembre 2018, n. 207, Gazzetta
  Ufficiale, 1a Serie Speciale - Corte costituzionale, n. 46 of 21-11-2018. Read (par. 5, 8, 9).
- F0158 Codice penale, art. 580 (Istigazione o aiuto al suicidio), text in force on Normattiva,
  https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:regio.decreto:1930-10-19;1398~art580,
  with the note recording the declaration of 242/2019. Read.
- F0159 Legge 22 dicembre 2017, n. 219 (Norme in materia di consenso informato e di disposizioni
  anticipate di trattamento), text in force on Normattiva,
  https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:legge:2017-12-22;219. Read (art. 1, art. 2).

Quotations are in the spelling of the Gazzetta Ufficiale text (an apostrophe for a final accent);
the English translations are ours.
