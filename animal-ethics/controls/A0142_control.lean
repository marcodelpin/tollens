/-
  NEGATIVE CONTROL for A0142 - the same threshold in the abortion domain

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorem, with ALL its premises and the same proof. They must compile: they show
  the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened,
  or the conclusion claimed for the beings of a countermodel. Each one MUST FAIL to compile.
  Run: `bash verify.sh`.
-/

namespace Phase2Criteria

variable {Being : Type}

/-- M1 (INCONSISTENT) "Whoever lacks P now has no right to life" + one born human
    who lacks P now and has the right to life. Instances, all real:
      consciousness  -> a sleeping person, a patient under general anaesthesia, coma
      heartbeat      -> a patient with a total artificial heart (heart removed)
      sentience      -> general anaesthesia
      viability      -> a patient alive only on a ventilator or on dialysis
      rationality    -> a newborn, advanced dementia, profound cognitive disability
    Objection (1) refutes an occurrent criterion P whenever some born human who lacks P
    now has the right to life (the witness `bornHuman`); the list above names a candidate
    witness for each criterion, and that witness is a premise, not a theorem. -/
theorem M1_marginal_case
    (P RightToLife : Being -> Prop) (bornHuman : Being)
    (criterion : forall x, Not (P x) -> Not (RightToLife x))
    (lacksP : Not (P bornHuman)) (hasRight : RightToLife bornHuman) :
    False :=
  criterion bornHuman lacksP hasRight

end Phase2Criteria

namespace AnimalEthics.CrossDomain

/-- A0142 (VALID) One capacity criterion for both domains: if status depends on P through a
    threshold t, the criterion that denies the status to an embryo below t grants it, with the
    SAME P and t, to every animal whose degree of P reaches t. -/
theorem same_threshold_both_domains {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (t : Nat) (embryo animal : Being)
    -- [moral premise] the capacity criterion of the abortion domain: status exactly when P reaches t
    (criterion : forall x, Status x <-> t <= deg x)
    -- [fact, stipulated] for P = sentience the early embryo is below the threshold (the premise of a sentience criterion in the abortion domain)
    (embryoLow : deg embryo < t)
    -- [fact] for P = sentience the animal reaches the threshold (F0167 sec. 1.4)
    (animalHigh : t <= deg animal) :
    Not (Status embryo) /\ Status animal := by
  rw [criterion embryo, criterion animal]
  omega

/-- A0142 (INCONSISTENT) A criterion of the same threshold FORM meets the marginal case of the
    abortion domain (M1, imported): with a newborn below t (P = rationality or self-awareness,
    abortion M3), the criterion and "the newborn has the status" cannot both hold. This theorem
    quantifies its own P and t: it does not assume the P (sentience) or the t of
    `same_threshold_both_domains`. The argument from marginal cases (A0136) and M1 are premise sets
    of the same form applied to two populations. -/
theorem same_threshold_newborn {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (t : Nat) (newborn : Being)
    -- [moral premise] the capacity criterion: status exactly when P reaches t
    (criterion : forall x, Status x <-> t <= deg x)
    -- [fact] the newborn is below the threshold for P = sophisticated cognitive capacities (F0168 sec. 5.1; abortion M3)
    (newbornLow : deg newborn < t)
    -- [moral premise] the newborn has the status
    (newbornStatus : Status newborn) :
    False :=
  Phase2Criteria.M1_marginal_case (fun x => t <= deg x) Status newborn
    (fun x hx hs => hx (Iff.mp (criterion x) hs))
    (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le newbornLow h)) newbornStatus

end AnimalEthics.CrossDomain

namespace AnimalEthics.CrossDomain

/-- Twin: the statement with all its premises and the proof of the control below. -/
theorem same_threshold_both_domains_twin {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (t : Nat) (embryo animal : Being)
    (criterion : forall x, Status x <-> t <= deg x)
    (embryoLow : deg embryo < t) (animalHigh : t <= deg animal) :
    Not (Status embryo) /\ Status animal := by
  rw [criterion embryo, criterion animal]
  omega

-- CONTROL A0142.1 same_threshold_both_domains without the premise that the animal's degree of P reaches the threshold
theorem same_threshold_both_domains_control {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (t : Nat) (embryo animal : Being)
    (criterion : forall x, Status x <-> t <= deg x)
    (embryoLow : deg embryo < t) :
    Not (Status embryo) /\ Status animal := by
  rw [criterion embryo, criterion animal]
  omega

end AnimalEthics.CrossDomain
