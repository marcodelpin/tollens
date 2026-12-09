/-
  PHASE 2 - what was still open, and the arguments not yet covered (both sides).
  Lean 4, core only.

  Sources for the factual premises (checked 2026-12-06):
  - RCOG-based UK guidance: feticide (an injection that stops the fetal heart before
    the procedure) offered or recommended from about 21+6 / 22+0 weeks.
  NOT verified here: the mechanism of early medical abortion beyond "mifepristone is
  an anti-progestogen, then contractions expel the pregnancy".
-/

namespace Phase2Remaining

/- ============ 1. the two surviving criteria, compared case by case ============ -/

inductive Case where
  | sleeper
  | comaPatient
  | newborn
  | childDiagnosedLate
  | advancedDementia
  | neverConsciousBorn   -- rare, and whether any born human is never conscious is debated
  | fetus12w
  | embryo3w
  | frozenIvfEmbryo
  deriving DecidableEq, Repr

def allCases : List Case :=
  [Case.sleeper, Case.comaPatient, Case.newborn, Case.childDiagnosedLate,
   Case.advancedDementia, Case.neverConsciousBorn, Case.fetus12w, Case.embryo3w,
   Case.frozenIvfEmbryo]

def born : Case -> Bool
  | Case.sleeper | Case.comaPatient | Case.newborn | Case.childDiagnosedLate
  | Case.advancedDementia | Case.neverConsciousBorn => true
  | _ => false

/-- Factual premises, one per case. A fetus near the onset of consciousness (about
    24 weeks and later) is left out on purpose: its value here is unknown. -/
def hasBeenConscious : Case -> Bool
  | Case.neverConsciousBorn | Case.fetus12w | Case.embryo3w | Case.frozenIvfEmbryo => false
  | _ => true

def humanOrganism : Case -> Bool := fun _ => true

/-- Born human beings a criterion leaves WITHOUT protection. -/
def bornDenied (criterion : Case -> Bool) : List Case :=
  allCases.filter (fun c => born c && !criterion c)

/-- Unborn beings a criterion PROTECTS. -/
def unbornProtected (criterion : Case -> Bool) : List Case :=
  allCases.filter (fun c => !born c && criterion c)

/-- CMP1 (computed) Has-had-consciousness leaves exactly one kind of born human
    unprotected: the never-conscious. -/
theorem CMP1_has_had_denies_one_born_case :
    bornDenied hasBeenConscious = [Case.neverConsciousBorn] := by decide

/-- CMP2 (computed) Root capacity leaves no born human unprotected. -/
theorem CMP2_root_capacity_denies_no_born_case :
    bornDenied humanOrganism = [] := by decide

/-- CMP3 (computed) Has-had-consciousness protects no unborn being in the list. -/
theorem CMP3_has_had_protects_no_unborn :
    unbornProtected hasBeenConscious = [] := by decide

/-- CMP4 (computed) Root capacity protects every unborn being, the frozen IVF embryo
    included: the price its critics point at (BC1, NL1, IVF1 below). -/
theorem CMP4_root_capacity_protects_every_unborn :
    unbornProtected humanOrganism = [Case.fetus12w, Case.embryo3w, Case.frozenIvfEmbryo] := by
  decide

/- ============ 2. serious harm to health without danger to life ============ -/

variable {Act : Type}

/-- H1 (VALID) Under the qualified norm (DR8: only the necessity to save a
    LIFE), a serious but not lethal danger to health does not make killing permissible. -/
theorem H1_health_under_the_life_only_norm
    (KillsAnInnocent NecessaryToSaveALife Permissible : Act -> Prop) (a : Act)
    (qualifiedNorm : forall b, KillsAnInnocent b -> Not (NecessaryToSaveALife b) ->
      Not (Permissible b))
    (kills : KillsAnInnocent a) (healthOnly : Not (NecessaryToSaveALife a)) :
    Not (Permissible a) :=
  qualifiedNorm a kills healthOnly

/- ============ 3. lethal fetal anomaly ============ -/

/-- LA1 (INCONSISTENT) "It will die anyway soon after birth, so it may be killed" +
    a terminally ill patient who will die anyway + "a terminally ill patient may not be
    killed by another" (a moral premise; many legal systems also punish killing on
    request). -/
theorem LA1_will_die_anyway
    (WillDieSoonAnyway MayBeKilled : Act -> Prop) (killTerminalPatient : Act)
    (principle : forall b, WillDieSoonAnyway b -> MayBeKilled b)
    (terminal : WillDieSoonAnyway killTerminalPatient)
    (forbidden : Not (MayBeKilled killTerminalPatient)) :
    False :=
  forbidden (principle killTerminalPatient terminal)

/- ============ 4. arguments not yet covered: AGAINST the root-capacity view ============ -/

/-- BC1 (INCONSISTENT) The burning fertility clinic (a well-known thought experiment):
    you can save either a five-year-old or a container of 1000 frozen embryos. If each
    embryo has the SAME status as the child and one must save the greater number of
    equals, one must save the embryos; almost everyone says save the child. Whoever
    holds all three contradicts themselves. Replies on the root-capacity side: the
    "greater number" rule has exceptions (fear and pain of the child, embryos that may
    never be implanted), which removes the contradiction at the price of naming them. -/
theorem BC1_burning_clinic
    (EqualStatus MustSaveEmbryos MustSaveChild : Prop)
    (greaterNumber : EqualStatus -> MustSaveEmbryos)
    (intuition : MustSaveChild)
    (exclusive : MustSaveEmbryos -> MustSaveChild -> False)
    (equal : EqualStatus) :
    False :=
  exclusive (greaterNumber equal) intuition

/-- NL1 (INCONSISTENT) Natural embryo loss (Ord 2008): a large share of embryos die
    naturally before birth. With equal status and a duty to prevent deaths of persons
    as strong as the duty not to kill, this would be among the largest causes of death
    and would demand priority; it gets none from those who hold equal status. The
    repair: the duty not to kill is stronger than the duty to prevent natural deaths -
    the killing/letting-die distinction again (Phase2Thomson.KL). -/
theorem NL1_natural_embryo_loss
    (EqualStatus DutyToPreventAsStrongAsNotToKill DemandsPriority GetsPriority : Prop)
    (implies : EqualStatus -> DutyToPreventAsStrongAsNotToKill -> DemandsPriority)
    (practice : Not GetsPriority)
    (ought : DemandsPriority -> GetsPriority)
    (equal : EqualStatus) (asStrong : DutyToPreventAsStrongAsNotToKill) :
    False :=
  practice (ought (implies equal asStrong))

/-- IVF1 (INCONSISTENT) A categorical prohibition on killing innocents
    (`noKillingInnocents`) + permission for the particular discard (`accepted`) + the
    premise that discarding spare embryos kills an innocent (`kills`, where equal status
    or root capacity enters). Root capacity is not itself a premise. Consistent
    positions: reject discarding (the Catholic position rejects IVF), or drop equal
    status. -/
theorem IVF1_ivf_with_discarding
    (KillsAnInnocent Permissible : Act -> Prop) (discardSpareEmbryos : Act)
    (noKillingInnocents : forall b, KillsAnInnocent b -> Not (Permissible b))
    (kills : KillsAnInnocent discardSpareEmbryos)
    (accepted : Permissible discardSpareEmbryos) :
    False :=
  noKillingInnocents discardSpareEmbryos kills accepted

/- ============ 5. arguments not yet covered: AGAINST the pro-choice views ============ -/

/-- SS1 (INCONSISTENT) "Abortion is a right for ANY reason" + "abortion chosen because
    the fetus is a girl (sex selection) is wrong", which many pro-choice authors hold.
    Repair: a right limited by reasons - which is no longer a right for any reason. -/
theorem SS1_sex_selection
    (Permissible : Act -> Prop) (sexSelectiveAbortion : Act)
    (anyReason : forall b, Permissible b)
    (sexSelectionWrong : Not (Permissible sexSelectiveAbortion)) :
    False :=
  sexSelectionWrong (anyReason sexSelectiveAbortion)

/-- QL1 (INCONSISTENT) "The child would have a hard life (poverty, unwanted), so
    abortion is permissible" proves too much: a born child in the same conditions
    would then be killable. -/
theorem QL1_hard_life_proves_too_much
    (HardLifeAhead MayBeKilled : Act -> Prop) (killPoorChild : Act)
    (principle : forall b, HardLifeAhead b -> MayBeKilled b)
    (hard : HardLifeAhead killPoorChild)
    (forbidden : Not (MayBeKilled killPoorChild)) :
    False :=
  forbidden (principle killPoorChild hard)

/-- PR1 (INCONSISTENT) Public reason: "where the status of a being is reasonably
    contested, the State may not protect it" proves too much: the status of slaves was
    contested, and the State should have protected them. The pro-choice reply ("that
    disagreement was not reasonable, this one is") needs a test of reasonableness that
    does not presuppose the answer. -/
theorem PR1_contested_status_proves_too_much
    (StatusContested StateMayProtect : Act -> Prop) (protectSlaves : Act)
    (principle : forall b, StatusContested b -> Not (StateMayProtect b))
    (contestedThen : StatusContested protectSlaves)
    (shouldHave : StateMayProtect protectSlaves) :
    False :=
  principle protectSlaves contestedThen shouldHave

/- ============ 6. the methods (the factual premise of KL) ============ -/

/-- ME1 (VALID) Thomson's OWN limit: the right she defends is a right to withdraw
    support, NOT a right to secure the death of the fetus. Feticide (late abortions,
    see sources) is done precisely to ensure death: outside her principle, so killing
    an innocent - not permissible unless necessary to save a life (DR8). -/
theorem ME1_feticide_is_outside_thomson
    (EnsuresDeath KillsAnInnocent NecessaryToSaveALife Permissible : Act -> Prop)
    (feticide : Act)
    (ensuringDeathIsKilling : forall b, EnsuresDeath b -> KillsAnInnocent b)
    (qualifiedNorm : forall b, KillsAnInnocent b -> Not (NecessaryToSaveALife b) ->
      Not (Permissible b))
    (ensures : EnsuresDeath feticide) (notNecessary : Not (NecessaryToSaveALife feticide)) :
    Not (Permissible feticide) :=
  qualifiedNorm feticide (ensuringDeathIsKilling feticide ensures) notNecessary

end Phase2Remaining
