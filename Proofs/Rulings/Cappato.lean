/-
  Rulings: Corte costituzionale, ordinanza n. 207 of 2018 and sentenza n. 242 of 2019 (aid to
  suicide, art. 580 of the Italian criminal code). Rows A0124-A0129 of rulings/README.md.

  Vocabulary. `P` is a type of persons, each taken in one situation. The four conditions of the
  ruling are four predicates: `Irreversible p` (affected by an irreversible pathology),
  `Intolerable p` (a source of physical or psychological suffering that p finds intolerable),
  `Sustained p` (kept alive by life-sustaining treatment), `Capable p` (fully capable of taking
  free and informed decisions). Every other predicate is named where it is used.

  Sources: F0156 sentenza n. 242/2019 and F0157 ordinanza n. 207/2018, official text in the
  Gazzetta Ufficiale, 1a Serie Speciale; F0158 art. 580 c.p. and F0159 law n. 219/2017, text in
  force from Normattiva. Paragraph numbers are those of the "Considerato in diritto" of 242/2019
  unless stated. Lean checks form only: whether a premise is a faithful reading of the ruling is
  not checked by Lean.
-/

namespace Rulings.Cappato

/-- A0124 (VALID) The step from law n. 219/2017 that the court takes in 242/2019, par. 2.3: a
    person kept alive by life-sustaining treatment and capable of deciding may already, under the
    law in force, take the decision to accept death, by asking for the interruption of that
    treatment together with deep continuous palliative sedation, to which the person consents.
    The request and the consent are conditions inside that permission (`lawfulDeath`). The
    sedation provision is used with its own condition, the patient's consent; the court's
    reading extends it to the suffering caused by the lawful refusal of life support; as
    formalized (`refractory`), the request for the interruption brings refractory suffering
    (reconstruction). Irreversibility of the pathology and the intolerable suffering are not used
    by this step. -/
theorem law219_step {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (CapableToAct RequestsWithdrawal ConsentsSedation : P -> Prop)
    (MayRefuse Refractory MayBeSedated MayChooseDeath : P -> Prop)
    -- refusal [legal premise] law n. 219/2017, art. 1, c. 5 (F0159): every person capable of acting may refuse or interrupt any treatment, also one needed to survive
    (refusal : forall p, CapableToAct p -> MayRefuse p)
    -- sedation [legal premise] law n. 219/2017, art. 2, c. 2 (F0159): in the presence of suffering refractory to treatment the physician may use deep continuous palliative sedation in association with pain therapy, with the patient's consent (MayBeSedated p: that sedation may be given to p)
    (sedation : forall p, Refractory p -> ConsentsSedation p -> MayBeSedated p)
    -- capacity [Court's premise] [interpretive premise] full capacity to decide freely counts as capacity to act under law n. 219/2017 (242/2019, par. 2.3, F0156)
    (capacity : forall p, Capable p -> CapableToAct p)
    -- refractory [Court's premise] [interpretive premise] the court reads art. 2, c. 2 as also covering the suffering caused by the patient's lawful refusal of life support; as formalized: for a person kept alive by it, who may refuse it and asks for its interruption, refractory suffering is taken to be present, and that the interruption causes it is assumed inside the premise: RECONSTRUCTED (242/2019, par. 2.3, quoting 207/2018, F0156)
    (refractory : forall p, Sustained p -> MayRefuse p -> RequestsWithdrawal p -> Refractory p)
    -- lawfulDeath [Court's premise] if a person kept alive by life support may refuse it, and the sedation may be given whenever the person asks for the interruption and consents to the sedation, then the law already allows the person to take the decision to accept death by that request, with binding effect on third parties (MayChooseDeath p) (242/2019, par. 2.3, F0156)
    (lawfulDeath : forall p, Sustained p -> MayRefuse p ->
      (RequestsWithdrawal p -> ConsentsSedation p -> MayBeSedated p) -> MayChooseDeath p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p := by
  intro p _ _ hs hc
  exact lawfulDeath p hs (refusal p (capacity p hc))
    (fun hw hcs => sedation p (refractory p hs (refusal p (capacity p hc)) hw) hcs)

/-- A0125 (VALID) The court's finding against the absolute ban, 242/2019, par. 2.3: for a person in
    the four conditions, the absolute criminal ban on aid to suicide limits the freedom of
    self-determination in the choice of therapies (artt. 2, 13 and 32, second paragraph, of the
    Constitution) without being required, and is unconstitutional in that part. This is not the
    operative declaration of par. 8, which also requires a decision formed autonomously and
    freely, the manner provided by artt. 1 and 2 of law n. 219/2017 (for earlier facts,
    equivalent safeguards, par. 7) and the verification by a public structure (row A0129): those
    conditions are not premises or conclusions here. The decisive premise is `ratio`, the
    court's equal-treatment step from the lawful refusal of life support to aid. -/
theorem unconstitutional_in_part {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (MayChooseDeath BanRequired LimitsChoice AbsoluteBanUnconstitutional : P -> Prop)
    -- lawful [Court's premise] the conclusion of A0124: in the four conditions the law already allows the decision to accept death (242/2019, par. 2.3, F0156)
    (lawful : forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p)
    -- ratio [Court's premise] [interpretive premise] equal treatment: if the value of life does not exclude respecting that decision, it does not require an absolute criminal ban on aid (242/2019, par. 2.3, F0156)
    (ratio : forall p, MayChooseDeath p -> Capable p -> Not (BanRequired p))
    -- limits [Court's premise] in the four conditions the absolute ban limits the patient's freedom of self-determination in the choice of therapies (242/2019, par. 2.3, F0156)
    (limits : forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> LimitsChoice p)
    -- test [Court's premise] [interpretive premise] an absolute ban that limits that freedom without being required by the protection of another constitutional interest is unconstitutional in that part (207/2018, par. 9, F0157)
    (test : forall p, LimitsChoice p -> Not (BanRequired p) -> AbsoluteBanUnconstitutional p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> AbsoluteBanUnconstitutional p := by
  intro p hr hi hs hc
  exact test p (limits p hr hi hs hc) (ratio p (lawful p hr hi hs hc) hc)

/-- A0125 (countermodel) What `ratio` does for `unconstitutional_in_part`: with one person, all
    four conditions true, the decision lawful, the ban limiting the choice, and the ban required
    (no equal-treatment step), the premises `lawful`, `limits` and `test` hold and the conclusion
    fails. -/
theorem without_ratio_countermodel :
    (forall p : Unit, (fun _ => True) p -> (fun _ => True) p -> (fun _ => True) p ->
        (fun _ => True) p -> (fun (_ : Unit) => True) p) /\
      (forall p : Unit, (fun _ => True) p -> (fun _ => True) p -> (fun _ => True) p ->
        (fun _ => True) p -> (fun (_ : Unit) => True) p) /\
      (forall p : Unit, (fun _ => True) p -> Not ((fun (_ : Unit) => True) p) ->
        (fun (_ : Unit) => False) p) /\
      Not ((fun (_ : Unit) => False) ()) :=
  And.intro (fun _ _ _ _ _ => trivial) (And.intro (fun _ _ _ _ _ => trivial)
    (And.intro (fun _ _ h => absurd trivial h) (fun h => h)))

/-- A0126 (VALID) The position of the Avvocatura generale dello Stato, as 242/2019 reports it
    (Ritenuto in fatto, par. 2): the incrimination of aid is "intrinsecamente ragionevole",
    because the freedom to end one's life must be ensured "usque ad vitae supremum exitum", so
    that the execution of the decision stays with the person alone and a change of mind remains
    possible to the last instant. Formalized, as a reconstruction: for every person capable of
    deciding, and so for a person in the four conditions, the ban on aid is required. The ruling
    reports the conclusion as the ban being reasonable; reading it as the ban being required, and
    the step from the execution reserved to the person to that requirement (`rethink`), are this
    formalization's, not sentences of the ruling. -/
theorem state_position {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (ReservedToPerson BanRequired : P -> Prop)
    -- reserved [Avvocatura's premise] the execution of the decision to end one's life must stay with the person alone, for every person capable of deciding (242/2019, Ritenuto in fatto, par. 2, F0156)
    (reserved : forall p, Capable p -> ReservedToPerson p)
    -- rethink [Avvocatura's premise] [interpretive premise] a reconstruction, not a sentence of the ruling: what must stay with the person alone may not be done with the help of others, so the ban on aid is required; the ruling reports the Avvocatura's conclusion as the ban being intrinsically reasonable (242/2019, Ritenuto in fatto, par. 2, F0156)
    (rethink : forall p, ReservedToPerson p -> BanRequired p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> BanRequired p := by
  intro p _ _ _ hc
  exact rethink p (reserved p hc)

/-- A0127 (INCONSISTENT) The court's premises against "life is an indisponible good", read as:
    the value of life requires an absolute ban on aid to suicide for every person. With one
    person in the four conditions (the case before the referring court), the four claims imply
    False. -/
theorem court_vs_indisponibility {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (MayChooseDeath BanRequired : P -> Prop) (a : P)
    -- caseA [fact] the person in the case before the referring court met the four conditions, as the court found (242/2019, par. 2.3, F0156)
    (caseA : Irreversible a /\ Intolerable a /\ Sustained a /\ Capable a)
    -- lawful [Court's premise] the conclusion of A0124 (242/2019, par. 2.3, F0156)
    (lawful : forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p)
    -- ratio [Court's premise] [interpretive premise] equal treatment, as in A0125 (242/2019, par. 2.3, F0156)
    (ratio : forall p, MayChooseDeath p -> Capable p -> Not (BanRequired p))
    -- indisponible [moral premise] life is an indisponible good: its value requires an absolute ban on aid to suicide for every person (the principle of "indisponibilita' della vita" the referring court ascribes to the 1930 text, as reported in 242/2019, Ritenuto in fatto, par. 1, F0156)
    (indisponible : forall p, BanRequired p) :
    False :=
  ratio a (lawful a caseA.1 caseA.2.1 caseA.2.2.1 caseA.2.2.2) caseA.2.2.2 (indisponible a)

/-- A0127 (model) Without `caseA`: when no person meets the four conditions (here: one person,
    in pain-free health) `lawful`, `ratio` and `indisponible` all hold. -/
theorem no_case_model :
    (forall p : Unit, (fun (_ : Unit) => False) p -> (fun _ => True) p -> (fun _ => True) p ->
        (fun _ => True) p -> (fun (_ : Unit) => False) p) /\
      (forall p : Unit, (fun (_ : Unit) => False) p -> (fun _ => True) p ->
        Not ((fun (_ : Unit) => True) p)) /\
      (forall p : Unit, (fun (_ : Unit) => True) p) :=
  And.intro (fun _ h _ _ _ => h) (And.intro (fun _ h _ _ => h) (fun _ => trivial))

/-- A0127 (model) Without `lawful`: one person in the four conditions, the decision to accept
    death not lawful, the ban required: `caseA`, `ratio` and `indisponible` hold. -/
theorem no_lawful_model :
    ((fun (_ : Unit) => True) () /\ (fun (_ : Unit) => True) () /\ (fun (_ : Unit) => True) () /\
        (fun (_ : Unit) => True) ()) /\
      (forall p : Unit, (fun (_ : Unit) => False) p -> (fun _ => True) p ->
        Not ((fun (_ : Unit) => True) p)) /\
      (forall p : Unit, (fun (_ : Unit) => True) p) :=
  And.intro (And.intro trivial (And.intro trivial (And.intro trivial trivial)))
    (And.intro (fun _ h _ _ => h) (fun _ => trivial))

/-- A0127 (model) Without `ratio`: one person in the four conditions, the decision lawful and the
    ban required: `caseA`, `lawful` and `indisponible` hold. -/
theorem no_ratio_model :
    ((fun (_ : Unit) => True) () /\ (fun (_ : Unit) => True) () /\ (fun (_ : Unit) => True) () /\
        (fun (_ : Unit) => True) ()) /\
      (forall p : Unit, (fun _ => True) p -> (fun _ => True) p -> (fun _ => True) p ->
        (fun _ => True) p -> (fun (_ : Unit) => True) p) /\
      (forall p : Unit, (fun (_ : Unit) => True) p) :=
  And.intro (And.intro trivial (And.intro trivial (And.intro trivial trivial)))
    (And.intro (fun _ _ _ _ _ => trivial) (fun _ => trivial))

/-- A0127 (model) Without `indisponible`: one person in the four conditions, the decision lawful
    and the ban not required: `caseA`, `lawful` and `ratio` hold. -/
theorem no_indisponible_model :
    ((fun (_ : Unit) => True) () /\ (fun (_ : Unit) => True) () /\ (fun (_ : Unit) => True) () /\
        (fun (_ : Unit) => True) ()) /\
      (forall p : Unit, (fun _ => True) p -> (fun _ => True) p -> (fun _ => True) p ->
        (fun _ => True) p -> (fun (_ : Unit) => True) p) /\
      (forall p : Unit, (fun (_ : Unit) => True) p -> (fun _ => True) p ->
        Not ((fun (_ : Unit) => False) p)) :=
  And.intro (And.intro trivial (And.intro trivial (And.intro trivial trivial)))
    (And.intro (fun _ _ _ _ _ => trivial) (fun _ _ _ h => h))

/-- A0128 (INCONSISTENT) A stronger reading of indisponibility: no person may lawfully take the
    decision to accept death. It conflicts with the step from law n. 219/2017 (A0124) and the
    case, without the equal-treatment premise of the court. -/
theorem strong_indisponibility_vs_law219 {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (MayChooseDeath : P -> Prop) (a : P)
    -- caseA [fact] the person in the case before the referring court met the four conditions, as the court found (242/2019, par. 2.3, F0156)
    (caseA : Irreversible a /\ Intolerable a /\ Sustained a /\ Capable a)
    -- lawful [Court's premise] the conclusion of A0124 (242/2019, par. 2.3, F0156)
    (lawful : forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p)
    -- strongIndisponible [moral premise] RECONSTRUCTED: strong reading of "life is an indisponible good": no person may lawfully take the decision to accept death, by any means (242/2019, Ritenuto in fatto, par. 1, F0156)
    (strongIndisponible : forall p, Not (MayChooseDeath p)) :
    False :=
  strongIndisponible a (lawful a caseA.1 caseA.2.1 caseA.2.2.1 caseA.2.2.2)

/-- A0129 (VALID) The scope of the exemption, for aid given after the publication of 242/2019:
    art. 580 c.p. as it reads after that ruling (par. 8 and operative part) leaves aid unpunished
    only when the four conditions hold, the decision was formed autonomously and freely, the aid
    was given in the manner provided by artt. 1 and 2 of law n. 219/2017, and a public structure
    of the national health service verified the conditions and the manner of execution (after
    the opinion of the ethics committee). So aid given after publication to a person not kept
    alive by life-sustaining treatment stays punishable, and so does aid given after publication
    without the verification. For earlier facts the ruling accepts safeguards substantially
    equivalent to these (par. 7); they are not formalized. Read for a suicide that takes place;
    the other elements of the offence are left out, and so are later decisions on art. 580. -/
theorem exemption_scope {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (FreelyFormed ByLaw219 Verified After Aided Punishable : P -> Prop)
    -- amended [legal premise] art. 580 c.p. (F0158) as amended by 242/2019, par. 8 and operative part (F0156), for aid given after the publication of the ruling (After p): aid to suicide is punishable unless the four conditions, a decision formed autonomously and freely (FreelyFormed p), the manner of artt. 1 and 2 of law n. 219/2017 (ByLaw219 p) and the verification by a public health structure (Verified p) all hold
    (amended : forall p, After p -> Aided p ->
      Not (((Irreversible p /\ Intolerable p /\ Sustained p /\ Capable p) /\ FreelyFormed p /\ ByLaw219 p) /\
        Verified p) -> Punishable p) :
    (forall p, After p -> Aided p -> Not (Sustained p) -> Punishable p) /\
      (forall p, After p -> Aided p -> Not (Verified p) -> Punishable p) :=
  And.intro (fun p ht ha hs => amended p ht ha (fun h => hs h.1.1.2.2.1))
    (fun p ht ha hv => amended p ht ha (fun h => hv h.2))

end Rulings.Cappato
