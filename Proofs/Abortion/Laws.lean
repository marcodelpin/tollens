/-
  LEGAL SYSTEMS - consistency of each system with the principles IT proclaims.
  Lean 4, core only.

  A system is INCONSISTENT here only relative to its OWN texts (Phase2Equality.EQ1),
  never relative to the moral premises used elsewhere in this domain; and an inconsistency shows that one of its
  rules must change, not which one (it can be repaired in either direction).
  The schemas below are generic; each system is an instance with its texts cited in
  abortion/LAWS.md (sources and verification level per provision).
-/

namespace Laws

variable {Act Being : Type}

/-- T1 (schema, INCONSISTENT) A text granting an EQUAL right to life to every human
    being + phase 1 (the unborn is a human being) + a rule denying it to the unborn.
    Only an EQUAL-right text triggers it: a text that "protects" life without equal
    weight does not (CaseStudyItaly.H2). -/
theorem T1_equal_right_vs_permission
    (HumanBeing EqualRightToLife : Being -> Prop) (unborn : Being)
    (text : forall x, HumanBeing x -> EqualRightToLife x)
    (phaseOne : HumanBeing unborn) (rule : Not (EqualRightToLife unborn)) :
    False :=
  rule (text unborn phaseOne)

/-- CS1 (schema, INCONSISTENT with an added bridge premise) - found in wave 1. The same
    kind of act on the same being is classified as the offence when done without the
    mother's consent and not when she consents (US 18 U.S.C. 1841 defines the "child in
    utero" as "a member of the species homo sapiens, at any stage of development" and
    excludes consented abortion from prosecution under 1841 only; California Penal Code
    187(a) "unlawful killing of a human being, or a fetus" with 187(b) excluding
    abortion). The classifications contradict only with the bridge premise
    `sameBeingSameAct`: the classification depends on the being and the act, not on a
    third party's consent. The schema has no victim-status predicate: it shows a
    conflict between offence classifications, not that a system makes the being's
    status depend on consent. Repairs: drop the bridge premise (the offence
    classification then depends on consent), or make the act the offence in both cases,
    or in neither. -/
theorem CS1_classification_differs_with_consent
    (IsHomicide : Act -> Prop) (killWithoutConsent killWithConsent : Act)
    (sameBeingSameAct : IsHomicide killWithoutConsent <-> IsHomicide killWithConsent)
    (thirdParty : IsHomicide killWithoutConsent)
    (consented : Not (IsHomicide killWithConsent)) :
    False :=
  consented (sameBeingSameAct.mp thirdParty)

/-- EX1 (schema, CONSISTENT, model) - found in wave 1. Germany: the Federal
    Constitutional Court (2 BvF 2/90, 28-05-1993, BVerfGE 88, 203; the court's English
    translation) holds that termination "must be viewed as fundamentally wrong for the
    entire duration of the pregnancy", with dignity and a right to life of the unborn;
    the counselling model leaves it unpunished but not justified. That is the excuse
    structure of Phase2Rights.DR3 - wrong, not punished - and is consistent. It models
    only StGB 218a(1) (counselling, 12 weeks: "Der Tatbestand des Par. 218 ist nicht
    verwirklicht"); 218a(2)-(3) (medical and crime-related grounds) say "nicht
    rechtswidrig", i.e. lawful, so the excuse structure does not extend to them. -/
structure WrongButUnpunished (Act : Type) where
  abortion : Act
  Wrong : Act -> Prop
  Punished : Act -> Prop
  wrong : Wrong abortion
  notPunished : Not (Punished abortion)

def EX1_germany_excuse_model : WrongButUnpunished Unit where
  abortion := ()
  Wrong := fun _ => True
  Punished := fun _ => False
  wrong := trivial
  notPunished := fun h => h

/-- T5 (schema) A ban on disability discrimination + a later or unlimited time window
    for abortion when the fetus has a disability. INCONSISTENT only if that ban covers
    the unborn; if it covers born persons only, it is the Phase2Equality.EQ3 form
    (the unborn left out of "person"). Found in: England and Wales, Austria, Hungary, South
    Africa (see abortion/LAWS.md; India dropped in L5, its disability ban not read at a
    primary source; Spain and France dropped, neither row cites a disability ban). -/
theorem T5_disability_window_if_the_ban_covers_the_unborn
    (Disabled CoveredByNonDiscrimination ShorterProtection : Being -> Prop) (fetus : Being)
    (nonDiscrimination : forall x, CoveredByNonDiscrimination x -> Disabled x ->
      Not (ShorterProtection x))
    (covered : CoveredByNonDiscrimination fetus) (disabled : Disabled fetus)
    (shorter : ShorterProtection fetus) :
    False :=
  nonDiscrimination fetus covered disabled shorter

/-- AR1 (CONDITIONAL, text against text) ARGENTINA. Civil and Commercial Code art. 19:
    "La existencia de la persona humana comienza con la concepcion"; art. 51 (full
    sentence): "La persona humana es inviolable y en cualquier circunstancia tiene derecho
    al reconocimiento y respeto de su dignidad"; Ley 27.610 art. 4: termination on
    request "hasta la semana catorce (14), inclusive". Art. 51 does not say in words that
    a person may not be killed on request: "en cualquier circunstancia" qualifies the
    right to dignity. The contradiction needs the separate INTERPRETIVE premise
    `readingArt51`: inviolability excludes being killed on request. Without it the
    texts do not contradict. -/
theorem AR1_argentina_person_from_conception_vs_on_request
    (HumanPerson MayBeKilledOnRequest : Being -> Prop) (embryo : Being)
    (art19 : HumanPerson embryo)
    (readingArt51 : forall x, HumanPerson x -> Not (MayBeKilledOnRequest x))
    (ley27610 : MayBeKilledOnRequest embryo) :
    False :=
  readingArt51 embryo art19 ley27610

/-- PL1 (CONDITIONAL, against a generalisation of the court's reasoning) POLAND.
    HOLDING of the Constitutional Tribunal, K 1/20 (22-10-2020): art. 4a(1) pkt 2 of the
    1993 act (fetal-anomaly ground) "jest niezgodny z art. 38 w zwiazku z art. 30 w
    zwiazku z art. 31 ust. 3 Konstytucji"; proceedings discontinued for the rest. Its
    reasoning applies the art. 31(3) proportionality test to that ground only and says
    the assessment does not concern the other grounds (pkt 1, pkt 3). The contradiction
    with the crime-related ground (pkt 3) needs two EXTRA premises, named separately:
    `generalisation` (a rule the Tribunal did not state: a ground that kills protected
    life and saves none is unconstitutional) and `inForceMeansConstitutional` (a
    provision still in force is treated as constitutional: force and constitutionality
    are distinct propositions). The holding alone is consistent with pkt 3 standing.
    The proof does NOT use `_holdingK120` (kept only to record the holding): `False`
    follows from `generalisation`, `inForceMeansConstitutional` and the case premises
    `kills`, `savesNone`, `pkt3InForce`. -/
theorem PL1_poland_anomaly_struck_crime_ground_kept
    (KillsProtectedLife SavesALife Unconstitutional InForce : Act -> Prop)
    (anomalyGround crimeGround : Act)
    (_holdingK120 : Unconstitutional anomalyGround)
    (generalisation : forall g, KillsProtectedLife g -> Not (SavesALife g) ->
      Unconstitutional g)
    (inForceMeansConstitutional : forall g, InForce g -> Not (Unconstitutional g))
    (kills : KillsProtectedLife crimeGround) (savesNone : Not (SavesALife crimeGround))
    (pkt3InForce : InForce crimeGround) :
    False :=
  inForceMeansConstitutional crimeGround pkt3InForce
    (generalisation crimeGround kills savesNone)

/-- MX1 (CONDITIONAL, between levels) MEXICO / CHIHUAHUA. State constitution art. 5
    (read at congresochihuahua.gob.mx, text in force): "Todo ser humano tiene derecho a la
    proteccion juridica de su vida, desde el momento mismo de la concepcion". HOLDING of
    the federal Supreme Court, DGI 1/2024 (DOF version of 25-03-2025): unconstitutional
    "los articulos 143, parrafos primero y segundo, 145 y 146, proemio y fraccion I" of
    the Chihuahua Penal Code - specified criminal provisions, not every legal protection
    of the unborn, and the ruling does not annul art. 5. The contradiction needs the
    separate INTERPRETIVE premise `protectionNeedsTheCrime`: the legal protection art. 5
    promises requires those criminal provisions. -/
theorem MX1_state_text_vs_federal_ruling
    (LegallyProtected HumanBeing : Being -> Prop) (CriminalisedByInvalidatedArts : Prop)
    (embryo : Being)
    (art5 : forall x, HumanBeing x -> LegallyProtected x)
    (phaseOne : HumanBeing embryo)
    (holdingDGI : Not CriminalisedByInvalidatedArts)
    (protectionNeedsTheCrime : LegallyProtected embryo -> CriminalisedByInvalidatedArts) :
    False :=
  holdingDGI (protectionNeedsTheCrime (art5 embryo phaseOne))

end Laws
