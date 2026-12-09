**English** | [Italiano](POSITIONS.it.md)

# Positions and their verdicts

Each row is a POSITION (a set of claims someone holds together), with its machine-checked verdict
and the theorems that establish it. CONSISTENT means a model exists in which all its claims hold;
it says nothing about whether the claims are true. INCONSISTENT means the claims imply False.
CONDITIONAL means the named premises imply False and no joint model of the whole position is given.

| # | Position | Verdict | Theorems | Price or condition |
|---|---|---|---|---|
| A0001 (was L1) | Root capacity; killing an innocent only to save a life; after rape: wrong but excused | CONSISTENT for the act-level claims (norm, life-saving permission, rape case, no right where not permissible), shown by a model; root capacity is not in that model, so the verdict does not cover it (M5 and EQ4 are separate VALID steps) | L1_qualified_norm_position_model, DR8, M5, EQ4 | answer BC1, NL1; reject IVF1; the model covers acts, permission, necessity and punishment, not root capacity itself; the method premise is shown for feticide only (ME1), and that feticide ensures death is a clinical premise taken from outside (`ensures`) |
| A0002 (was L2) | Absolute ban, no exception even for the mother's life | CONDITIONAL: INCONSISTENT when two premises are added together, self-defence is a full justification and the life-saving abortion counts as self-defence against an innocent threat (DR7); no joint model of the ban alone is given | DR7 | dropping either added premise removes the DR7 contradiction |
| A0003 (was L3) | Absolute ban plus a rape exception as a permission | INCONSISTENT | C1 | repaired by a consent-to-risk rule: repairedPositionModel |
| A0004 (was L4) | Root capacity plus IVF that discards embryos | INCONSISTENT with three premises: a categorical prohibition on killing innocents, permission for discarding spare embryos, and the premise that discarding spare embryos kills an innocent (IVF1) | IVF1 | root capacity enters only through the premise that discarding kills an innocent (`kills`); it is not itself a premise of IVF1 |
| A0005 (was L5) | Arguments: "life begins at conception" (literal), "unique DNA", "union of gametes", "if your mother had aborted you" | INCONSISTENT as stated (A8 only together with the premise that contraception is permissible) | E6, E7, E8, A8 | E6b states the narrower form "the life of this organism begins at fertilization"; as encoded, its existence premise has no end, so its conclusion also says the organism is alive at every later time: only the start (not alive before fertilization, alive from it) is the claim |
| A0006 (was C1) | "Not a human being", "cluster of cells", "part of her body", "potential life", "parasite" | INCONSISTENT with phase-1 facts | E1-E5, N2, N4 | |
| A0007 (was C2) | Lacks a property NOW (consciousness, heartbeat, viability) | INCONSISTENT | M1 | for each property P, given a born human who lacks P now and has the right to life |
| A0008 (was C3) | Developed rationality or self-awareness (Warren, Tooley) | INCONSISTENT with protecting newborns | M3, B1b, L1 | |
| A0009 (was C4) | Has HAD consciousness (McMahan, Boonin) | CONSISTENT | M2, L2, U5 | never-conscious born unprotected (F2); threshold boundary (M4); contradicts ICCPR 6.1 read literally (U2) |
| A0010 (was C5) | Birth as the line | INCONSISTENT with intrinsic or "inherent" status | G2, U4 | U4 adds a contested premise: a being at least as developed as one with the right has it too |
| A0011 (was C6) | Viability as the line | INCONSISTENT with intrinsic status | Abortion.C3 | |
| A0012 (was C7) | Gradualism | CONDITIONAL: if status grows strictly at every pair of ages, INCONSISTENT with equal status of newborn and adult (G1); a cutoff at birth is INCONSISTENT with intrinsic status (G2) | G1, G2, G3 | no joint model is given; status that grows and then stops before birth (for example min(day, N)) escapes both G1 and G2 |
| A0013 (was C8) | Bodily autonomy (Thomson), rape case | CONSISTENT | TR1, KS3, V4 | only where the act withdraws support; not feticide (ME1 of A0001, with the clinical premise that feticide ensures death) |
| A0014 (was C9) | Bodily autonomy, consensual sex with contraception | CONDITIONAL: "precautions remove responsibility" is INCONSISTENT with "an accepted residual risk keeps responsibility" (CR5) and with liability of a prudent driver (CL1) | CR5, CL1 | no joint model is given; the position must reject both of those premises |
| A0015 (was C10) | A right "for any reason" plus a ban on sex-selective abortion | INCONSISTENT | SS1 | |
| A0016 (was C11) | Wrong, but should not be criminalised (harm reduction) | CONSISTENT | DR3, B5, A10 | an empirical claim about the effects of bans |
| A0017 (was C12) | "Legal, so moral"; "it happens anyway, so moral" | INVALID inference | B6, B7, Q5, DR4 | |
| A0018 (was C13) | Relativism: right and wrong = what the local law says | CONSISTENT | Q8 | slavery was not wrong where legal (Q9) |
| A0019 (was L6) | Impairment argument (Hendricks 2019): grants the fetus is not a person | VALID | IA1 | contested premise: killing "impairs" |
| A0020 (was L7) | Double effect (death never intended as a means) | CONDITIONAL: no model of double effect is given; DE1 shows only that it contradicts the added life-saving permission (necessary to save a life => permissible) on the craniotomy case | DE1 | the conflict comes from that added permission, which A0001 adopts, not from DR8 alone, which only prohibits an unnecessary killing; stricter than A0001 |
| A0021 (was L8) | "Never kill a human being" (consistent life ethic) plus death penalty | INCONSISTENT | CL2 | with "never kill an INNOCENT": no contradiction (CL1) |
| A0022 (was L9) | "It's my choice" as an argument; "fetus as patient" | VALID critique | CQ1, WP1 | CQ1 is a countermodel to "chosen implies permissible": the inference is invalid; it does not show that anyone reasoned in a circle; WP1 is the CS1 form |
| A0023 (was C14) | Actual Future Principle (Harman 1999) | VALID | AF1 | status fixed by the act being judged |
| A0024 (was C15) | Contractarianism (rights only for parties to agreement) | INCONSISTENT with protecting infants | CT1 | |
| A0025 (was C16) | Sex equality (bans burden only women) | VALID with a sufficient premise: a burden on one sex not grounded in biology is discrimination (SE1); INVALID from incidence alone (SE2) | SE1, SE2 | contested premise; no necessity claim is proved |
| A0026 (was C17) | "Conscience decides" as a general principle | INCONSISTENT with an added premise: some act a conscience approves is impermissible (CN1) | CN1 | the principle alone is satisfiable; the contradiction needs that added case |
| A0027 (was C18) | Withdrawal of support after rape (Thomson, TR1) and self-defence against an innocent threat (McDonough, DR7); Little's role-based duty (1999) is not formalized | VALID for the withdrawal of support after rape, given Thomson's principle, the premise that without consent to the act there is no responsibility for the dependence, no consent to the act, and that the abortion withdraws support (TR1); INCONSISTENT with an absolute ban when self-defence is a justification and the life-saving abortion counts as self-defence (DR7) | TR1, DR7 | Little's thesis is named in the title only as the thesis not checked: no declaration states a role-based duty, so no verdict covers it; TR1 is the form of A0013, DR7 the form of A0002 |

Empirical premises used in public debate (not logic: their truth is disputed in the literature, see sources):
fetal pain before about 24 weeks (Lozier Institute vs Lee et al. JAMA 2005, RCOG 2010); mental-health harm
after abortion (Coleman 2011 vs APA 2008); outcomes for women denied abortion (Turnaway Study vs its
critics); effect of bans on abortion rates and on maternal mortality (WHO 2022, Guttmacher, NASEM 2018).

Rows A0001-A0005 and A0019-A0022 (was L1-L9) argue against abortion, the others (was C1-C18) for its permissibility. The legal-systems table is abortion/LAWS.md and stays separate: a law changes at a border, the verdicts
above do not.
