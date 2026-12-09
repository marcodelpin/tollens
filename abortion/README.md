**English** | [Italiano](README.it.md)

# Abortion - positions, arguments and legal systems

Status of the analysis: depth 2: 3 rows, 1: 24 (criteria met on their own, of 27 rows: every premise sourced 3, objections and replies 2, calibrated against a published result 0); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root. Lean checks that each
conclusion FOLLOWS from its premises; it cannot check whether a premise is true. Biological premises
come from standard biology and embryology, moral premises from argument: both are declared
explicitly in every theorem, so a disagreement must name the premise it rejects.

Summary table of positions and verdicts: `abortion/POSITIONS.md`. Legal systems (31 rows, each checked against its own texts; 3 CONDITIONAL, 8 CS1, 4 T5, 8 TENSION, 4 C3, 10 COHERENT, overlapping; primary-source status per row in the ledger): `abortion/LAWS.md`, theorems in `Proofs/Abortion/Laws.lean`.

## Phase 1 - terms and facts (no moral judgement)

- `Proofs/Abortion/Definitions.lean` - neutral definition of homicide (the killing of a human being; whether it
  is justified is a separate question), the organism criterion of a human being, and the boundary
  theorems: for a decidable yes/no property of time steps that is false at step 0 and true at some step n,
  some step k < n has the property false at k and true at k + 1 (C1 proves existence of such a step, not
  that it is the first one); the transition is unique when the property does not switch off; and under
  the biological premise "the organism has begun to exist at t exactly when t is at or after
  fertilization" (C3; the premise reads "has begun to exist", it does not bound the lifetime or assert
  that the organism is alive at every later time) the transition is fertilization.
- `Proofs/Abortion/Twinning.lean` - twinning and the count of victims: an act that kills every being existing in its
  domain kills the embryo (T1, at least one victim); before the split, a twin that begins to exist at the
  split is not killed (T2); if two distinct beings are killed, there are at least two victims (T3, a lower
  bound: no split-time premise and no upper bound); counting the future twin before the split is
  inconsistent (T4).
- `Proofs/Abortion/NotYetHuman.lean` - "not homicide because it lacks the properties of a complete human being": false under the biological definition, valid only under a definition that builds the property in (a value judgement), inconsistent as biology, an equivocation when it slides between meanings, and it proves too much (a child).
- `Proofs/Abortion/Phase1Errors.lean` - errors about facts and terms made on both sides ("just a cluster of
  cells", "part of her body", "potential life", "life begins at birth", "parasite"; "life begins at
  conception", "unique DNA", "union of gametes") and the phase-1 conclusion.

## Phase 2 - is killing justified

- `Proofs/Abortion/Abortion.lean` - the arguments for and against (substance view, future like ours,
  potentiality, continuity, precaution, responsibility; personhood criteria, bodily autonomy, organ
  donation parity, harm reduction), invalid arguments on both sides, inconsistent positions, and a
  consistent repaired position shown by a model.

- `Proofs/Abortion/Phase2Criteria.lean` - "it lacks P, so killing it is justified": every occurrent criterion fails on born humans who lack P (marginal cases); the developed-capacity reply survives some of them and fails on others; a threshold on a graded property puts the boundary where the chosen number puts it; the root-capacity view meets both objections given its premises (every marginal case is a human organism; its boundary is fertilization, Definitions.C3), and its costs are in Phase2Remaining (BC1, NL1, IVF1).

- `Proofs/Abortion/Phase2Arbitrariness.lean` - an unjustified criterion supports nothing, but unsupported is not false; arbitrariness bites only near the line (clear cases fall on the same side of every reasonable threshold); the motive of whoever holds a claim does not decide its truth; unpunished or convenient is not permissible (theft).
- `Proofs/Abortion/Phase2Gradualism.lean` - status growing by degrees: if it grows strictly at every pair of ages, inconsistent with equal status of newborn and adult (G1); with a cutoff at birth, inconsistent with status depending on development alone (G2). These are not the only options: status that grows and then stops before birth (for example min(day, N)) escapes both G1 and G2 (see the A0012 row).

- `Proofs/Abortion/Phase2Thomson.lean` - the violinist: a prior wrong licenses nothing (but Thomson does not argue that way); harms add up; greater harm to avoid a lesser one vs refusing a kidney; the rape case vs the consensual case (responsibility, foreseeability); killing vs letting die, where the method of each abortion decides.

- `Proofs/Abortion/Phase2Rights.lean` - right vs excuse: no moral right without permissibility; the chain from phase 1 to "no right"; wrong but not punished is coherent; not punishable is not a right; a legal right is not moral permissibility unless the state must protect every innocent life; "in no case" vs self-defence when the mother's life is at risk.

- `Proofs/Abortion/Phase2AdHoc.lean` - is "has had consciousness" an escamotage: any verdicts can be fitted by some criterion, so fitting is no evidence for either side; from one direction of the has-had criterion (a right to life requires having been conscious) every never-conscious human lacks the right, and that premise does not say that everyone once conscious has it (F2); a boundary not fixed by a fact makes a criterion unsupported, not false.

- `Proofs/Abortion/Phase2Equality.lean` - equality before the law: proclaimed equality plus exclusion is inconsistent; exclusion alone is not; equality promised to persons protects no one declared a non-person (a statement about two predicates, person and human being: any argument that acts on the definition of person has this form, whatever criterion it uses, and the theorem says nothing about which criterion, if any, is justified); equality promised to every human being protects the embryo.

- `Proofs/Abortion/Phase2Remaining.lean` - the two surviving criteria compared case by case (computed); serious harm to health without danger to life (under the life-only norm); lethal fetal anomaly; burning clinic, natural embryo loss, IVF; sex selection, hard life, public reason; feticide is outside Thomson on her own terms.

- `Proofs/Abortion/Phase2UniversalRights.lean` - internal critique from premises a position itself accepts (here, the human-rights texts): universality excludes named exceptions but not criteria; "every human being has the inherent right to life" plus phase 1 contradicts "the fetus has no right"; the born reading of the texts contradicts their own word "inherent" under an added, contested premise (U4: a being at least as developed as one that has the right to life has it too; the word "inherent" does not itself state that rule, and the UN Human Rights Committee, General Comment 36 on article 6, paragraph 8, treats abortion under article 6 from the side of the pregnant woman: States may regulate it but must provide safe, legal and effective access where her life or health is at risk, or the pregnancy results from rape or incest or is not viable); what exit is left and its price.

- `Proofs/Abortion/Phase2Additional.lean` - arguments found by the systematic literature search: impairment argument, actual future principle, contractarianism, double effect vs the qualified norm on craniotomy, choice, fetus as patient, sex equality, conscience, consistent life ethic.

## Appendix - not part of the argument

- `Proofs/Abortion/CaseStudyItaly.lean` - one legal system checked for consistency with itself (law 194, Corte cost. 27/1975). The argument rests on facts and declared moral premises only: a law changes at a border, a fact does not.
