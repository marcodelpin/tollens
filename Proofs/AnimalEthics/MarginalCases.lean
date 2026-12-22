import Proofs.Abortion.Phase2Criteria

/-
  Animal ethics - the argument from marginal cases and its objections.

  A being has a property P (rationality, self-awareness, the capacity to suffer, ...) to a degree:
  a whole number `deg x` on a stated scale, with a threshold `t` on the same scale. `Status x` reads
  "x has the moral status at issue" (for example a right not to be used in research or killed for
  food). The argument and each reply are written as premise sets; a verdict says what FOLLOWS from
  which premises, never which premise is true. Sources are cited by id (F0167, ...) as on the
  topic page animal-ethics/README.md. Two criteria of the abortion domain
  (Proofs/Abortion/Phase2Criteria.lean: M1, the occurrent criterion with its marginal case, and
  M5, root capacity rooted in the kind) are imported and applied here, not restated.

  Each block below (one per id) is self-contained: the snippet `animal-ethics/snippets/<id>.lean`
  is the block copied unchanged, with the imported abortion declarations it uses copied too.
-/

/-! ## A0136 - the argument from marginal cases -/

namespace AnimalEthics.Marginal

/-- A0136 (VALID) The argument from marginal cases in its standard form (Singer 1975 and 1993;
    the name is Narveson's, 1977): if beings with P to the same degree have the same moral
    status, and some human has P to the same degree as some animal, then EITHER that human lacks
    the status OR that animal has it. The theorem covers EQUAL degrees only: for a human with a
    lower degree than the animal it says nothing, and extending it needs a further premise (status
    is monotone in P) not formalized here. The disjunction uses excluded middle
    (`Classical.choice` in the axiom report). -/
theorem amc_dilemma {Being : Type} (Status : Being -> Prop) (deg : Being -> Nat)
    (human animal : Being)
    -- [moral premise] consistency: equal degree of P, equal moral status
    (consistency : forall x y, deg x = deg y -> (Status x <-> Status y))
    -- [fact] some human has P to the same degree as some animal (F0167 sec. 1.3.1, F0168: the argument's premise as they state it, not measured here)
    (sameDegree : deg human = deg animal) :
    Not (Status human) \/ Status animal :=
  match Classical.em (Status human) with
  | Or.inl h => Or.inr (Iff.mp (consistency human animal sameDegree) h)
  | Or.inr h => Or.inl h

/-- A0136 (VALID) Where moral status depends on P alone, through a threshold t on its degree, the
    consistency premise of `amc_dilemma` follows: a criterion of this kind cannot grant the status
    to the human and deny it to the animal of equal degree. -/
theorem amc_threshold_gives_consistency {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (t : Nat)
    -- [moral premise] status depends on P alone: x has it exactly when its degree of P reaches t
    (dependsOnP : forall x, Status x <-> t <= deg x) :
    forall x y, deg x = deg y -> (Status x <-> Status y) := by
  intro x y h
  constructor
  . intro hx
    exact Iff.mpr (dependsOnP y) (by rw [<- h]; exact Iff.mp (dependsOnP x) hx)
  . intro hy
    exact Iff.mpr (dependsOnP x) (by rw [h]; exact Iff.mp (dependsOnP y) hy)

/-- A0136 model data: a human (`true`) and an animal (`false`) with P to the same degree 0; the
    human has the status, the animal does not. -/
abbrev amcStatus (b : Bool) : Prop := b = true
abbrev amcDeg (_ : Bool) : Nat := 0

/-- A0136 (countermodel) Without the consistency premise the dilemma does not follow: in the model
    the same-degree premise holds and the conclusion of `amc_dilemma` fails. -/
theorem amc_without_consistency_model :
    amcDeg true = amcDeg false /\ Not (Not (amcStatus true) \/ amcStatus false) := by
  refine And.intro rfl ?_
  decide

end AnimalEthics.Marginal

/-! ## A0137 - the kind-based (species-norm) view -/

namespace AnimalEthics.Kind

/-- A0137 (VALID) The reply of the kind-based view (Cohen 1986, as reported in F0168 sec. 5.4:
    rights for members of a kind whose members are capable of moral judgment; possibly Scanlon
    1998): a being has the status if its own degree of P reaches t OR the norm of its kind (the
    degree typical of its species, `norm x`) does (`routes`, the sufficient condition the source
    reports). To deny the status to the animal the proof also needs that these two routes are the
    ONLY ones (`onlyRoutes`), a RECONSTRUCTED premise of this formalization, not a claim the source
    attributes to Cohen. Then a human below t whose species norm reaches t has the status, and an
    animal of the same degree whose species norm is below t has not. -/
theorem kind_view_splits_equal_degree {Being : Type} (Status : Being -> Prop)
    (deg norm : Being -> Nat) (t : Nat) (human animal : Being)
    -- [Cohen's premise] status if the being's own degree of P or the norm of its kind reaches t (F0168 sec. 5.4)
    (routes : forall y, t <= deg y \/ t <= norm y -> Status y)
    -- [moral premise] RECONSTRUCTED: these are the only routes to the status (exhaustiveness, added here)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ t <= norm y)
    -- [fact] the norm of the human species reaches the threshold (F0168 sec. 5.4)
    (humanNorm : t <= norm human)
    -- [fact] the norm of the animal's species is below the threshold (F0168 sec. 5.4: "most animals still lack FMS")
    (animalNorm : norm animal < t)
    -- [fact] the human has P to the same degree as the animal (F0167 sec. 1.3.1)
    (sameDegree : deg human = deg animal)
    -- [fact] that degree is below the threshold (F0167 sec. 1.3.1)
    (lowDegree : deg human < t) :
    Status human /\ Not (Status animal) := by
  refine And.intro (routes human (by omega)) (fun h => ?_)
  have hr := onlyRoutes animal h
  omega

/-- A0137 (VALID) The same premises, the exhaustiveness premise `onlyRoutes` included, contradict
    the consistency premise of the argument from marginal cases (`amc_dilemma`, A0136): the
    kind-based view, so completed, answers the argument by rejecting consistency on the individual
    degree of P. -/
theorem kind_view_rejects_consistency {Being : Type} (Status : Being -> Prop)
    (deg norm : Being -> Nat) (t : Nat) (human animal : Being)
    -- [Cohen's premise] status if the being's own degree of P or the norm of its kind reaches t (F0168 sec. 5.4)
    (routes : forall y, t <= deg y \/ t <= norm y -> Status y)
    -- [moral premise] RECONSTRUCTED: these are the only routes to the status (exhaustiveness, added here)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ t <= norm y)
    -- [fact] the norm of the human species reaches the threshold (F0168 sec. 5.4)
    (humanNorm : t <= norm human)
    -- [fact] the norm of the animal's species is below the threshold (F0168 sec. 5.4)
    (animalNorm : norm animal < t)
    -- [fact] equal degree of P, below the threshold (F0167 sec. 1.3.1)
    (sameDegree : deg human = deg animal) (lowDegree : deg human < t) :
    Not (forall x y, deg x = deg y -> (Status x <-> Status y)) := by
  intro consistency
  have split := kind_view_splits_equal_degree Status deg norm t human animal routes onlyRoutes
    humanNorm animalNorm sameDegree lowDegree
  exact split.2 (Iff.mp (consistency human animal sameDegree) split.1)

/-- A0137 (VALID) The kind-based rule is the root-capacity view of the abortion domain (M5,
    imported): the capacity for P rooted in the kind protects every member of the human kind,
    whatever its own degree of P. The sufficient condition `routes` and `humanNorm` are used, not
    `onlyRoutes`. -/
theorem kind_view_protects_every_human {Being : Type} (Status : Being -> Prop)
    (deg norm : Being -> Nat) (t : Nat) (Human : Being -> Prop) (x : Being)
    -- [Cohen's premise] status if the being's own degree of P or the norm of its kind reaches t (F0168 sec. 5.4)
    (routes : forall y, t <= deg y \/ t <= norm y -> Status y)
    -- [fact] the norm of the human species reaches the threshold (F0168 sec. 5.4)
    (humanNorm : forall y, Human y -> t <= norm y)
    -- [definition] x is a member of the human species
    (human : Human x) :
    Status x :=
  Phase2Criteria.M5_root_capacity_protects_every_marginal_case Human (fun y => t <= norm y)
    Status x humanNorm (fun y hy => routes y (Or.inr hy)) human

/-- A0137 model data: a human (`true`) and an animal (`false`), both of degree 0, species norms
    1 and 0, threshold 1. -/
abbrev kDeg (_ : Bool) : Nat := 0
abbrev kNorm (b : Bool) : Nat := if b then 1 else 0
abbrev kStatus (b : Bool) : Prop := 1 <= kDeg b \/ 1 <= kNorm b

/-- A0137 (model) The premises of `kind_view_splits_equal_degree`, `onlyRoutes` included, hold
    together: the kind-based view is CONSISTENT with a human and an animal of equal degree. -/
theorem kind_view_model :
    (forall y, 1 <= kDeg y \/ 1 <= kNorm y -> kStatus y) /\
      (forall y, kStatus y -> 1 <= kDeg y \/ 1 <= kNorm y) /\ 1 <= kNorm true /\
      kNorm false < 1 /\ kDeg true = kDeg false /\ kDeg true < 1 :=
  And.intro (fun _ h => h) (And.intro (fun _ h => h) (by decide))

end AnimalEthics.Kind

/-! ## A0138 - the objection of arbitrariness to the kind-based view -/

namespace AnimalEthics.KindObjection

/-- A0138 (VALID) The objection of arbitrariness (Feinberg 1980, Sumner 1981, McMahan 2002, as
    reported in F0168 sec. 5.4, with McMahan's "Superchimps"): under the kind-based rule, a being
    whose own degree of P does not change, and which stays a member of the same species, gains
    the status when the NORM of its species, below t before (`norm1`), reaches t after other
    members of the species are enhanced (`norm2`), its own degree staying below t. Denying the status before the change uses the
    exhaustiveness premise of A0137 (`onlyRoutes1`). -/
theorem kind_view_status_moves_with_norm {Being : Type} (Status1 Status2 : Being -> Prop)
    (deg norm1 norm2 : Being -> Nat) (t : Nat) (c : Being)
    -- [moral premise] RECONSTRUCTED: before the change of the species norm, the kind-based routes are the only routes (A0137)
    (onlyRoutes1 : forall y, Status1 y -> t <= deg y \/ t <= norm1 y)
    -- [Cohen's premise] after the change, status if the own degree or the species norm reaches t (F0168 sec. 5.4)
    (routes2 : forall y, t <= deg y \/ t <= norm2 y -> Status2 y)
    -- [fact, stipulated] the being's own degree of P is below t, and the same in both situations (McMahan's example, as reported in F0168 sec. 5.4)
    (lowDegree : deg c < t)
    -- [fact, stipulated] the species norm is below t before the change (McMahan's example, as reported in F0168 sec. 5.4)
    (before : norm1 c < t)
    -- [fact, stipulated] and reaches t after it (McMahan's example, as reported in F0168 sec. 5.4)
    (after : t <= norm2 c) :
    Not (Status1 c) /\ Status2 c := by
  refine And.intro (fun h => ?_) (routes2 c (by omega))
  have hr := onlyRoutes1 c h
  omega

/-- A0138 (INCONSISTENT) The objection as a premise set: the kind-based rule (with its
    exhaustiveness premise), the case of `kind_view_status_moves_with_norm`, and the premise that a
    being's status does not change when nothing about the being itself changes, cannot all hold. -/
theorem kind_view_vs_own_properties {Being : Type} (Status1 Status2 : Being -> Prop)
    (deg norm1 norm2 : Being -> Nat) (t : Nat) (c : Being)
    -- [moral premise] RECONSTRUCTED: before the change, the kind-based routes are the only routes (A0137)
    (onlyRoutes1 : forall y, Status1 y -> t <= deg y \/ t <= norm1 y)
    -- [Cohen's premise] after the change, status if the own degree or the species norm reaches t (F0168 sec. 5.4)
    (routes2 : forall y, t <= deg y \/ t <= norm2 y -> Status2 y)
    -- [fact, stipulated] the case: own degree below t, species norm below t before and at t after (McMahan's example, as reported in F0168 sec. 5.4)
    (lowDegree : deg c < t) (before : norm1 c < t) (after : t <= norm2 c)
    -- [moral premise] status depends on the being itself: it does not change when only others change
    (ownProperties : Status1 c <-> Status2 c) :
    False := by
  have moves := kind_view_status_moves_with_norm Status1 Status2 deg norm1 norm2 t c onlyRoutes1
    routes2 lowDegree before after
  exact moves.1 (Iff.mpr ownProperties moves.2)

end AnimalEthics.KindObjection

/-! ## A0139 - the relational view -/

namespace AnimalEthics.Relational

/-- A0139 (VALID) The relational reply (Kittay 2005, as reported in F0168 sec. 5.5: the biosocial
    relation of being someone's child suffices; a community of the same species, Nozick 1997 and
    possibly Scanlon 1998): a being has the status if its degree of P reaches t OR it stands in
    the relation (`routes`, the sufficient condition the source reports). To deny the status to
    the animal the proof also needs that these two routes are the ONLY ones (`onlyRoutes`), a
    RECONSTRUCTED premise of this formalization, not a claim the source attributes to Kittay. A
    human and an animal of equal degree below t then differ in status when only the human stands
    in the relation. -/
theorem relational_view_splits_equal_degree {Being : Type} (Status Related : Being -> Prop)
    (deg : Being -> Nat) (t : Nat) (human animal : Being)
    -- [Kittay's premise] status if the degree of P reaches t or the being stands in the relation (F0168 sec. 5.5 attributes the relation to Kittay; the capacity route is the other disjunct of the accounts of that section)
    (routes : forall y, t <= deg y \/ Related y -> Status y)
    -- [moral premise] RECONSTRUCTED: these are the only routes to the status (exhaustiveness, added here)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ Related y)
    -- [fact, stipulated] the human stands in the relation (is someone's child)
    (humanRelated : Related human)
    -- [fact, stipulated] the animal does not stand in it
    (animalUnrelated : Not (Related animal))
    -- [fact] equal degree of P, below the threshold (F0167 sec. 1.3.1)
    (sameDegree : deg human = deg animal) (lowDegree : deg human < t) :
    Status human /\ Not (Status animal) := by
  constructor
  . exact routes human (Or.inr humanRelated)
  . intro h
    cases onlyRoutes animal h with
    | inl d => omega
    | inr r => exact animalUnrelated r

/-- A0139 (VALID) So the relational view, completed with the exhaustiveness premise `onlyRoutes`,
    like the kind-based one (A0137), answers the argument of A0136 by rejecting consistency on the
    individual degree of P. -/
theorem relational_view_rejects_consistency {Being : Type} (Status Related : Being -> Prop)
    (deg : Being -> Nat) (t : Nat) (human animal : Being)
    -- [Kittay's premise] status if the degree of P reaches t or the being stands in the relation (F0168 sec. 5.5 attributes the relation to Kittay; the capacity route is the other disjunct of the accounts of that section)
    (routes : forall y, t <= deg y \/ Related y -> Status y)
    -- [moral premise] RECONSTRUCTED: these are the only routes to the status (exhaustiveness, added here)
    (onlyRoutes : forall y, Status y -> t <= deg y \/ Related y)
    -- [fact, stipulated] only the human stands in the relation
    (humanRelated : Related human) (animalUnrelated : Not (Related animal))
    -- [fact] equal degree of P, below the threshold (F0167 sec. 1.3.1)
    (sameDegree : deg human = deg animal) (lowDegree : deg human < t) :
    Not (forall x y, deg x = deg y -> (Status x <-> Status y)) := by
  intro consistency
  have split := relational_view_splits_equal_degree Status Related deg t human animal routes
    onlyRoutes humanRelated animalUnrelated sameDegree lowDegree
  exact split.2 (Iff.mp (consistency human animal sameDegree) split.1)

end AnimalEthics.Relational

/-! ## A0140 - the potentiality reply and its limit -/

namespace AnimalEthics.Potentiality

/-- A0140 (VALID) The potentiality reply (the "potential" account, F0168 sec. 5.2): a being has
    the status if its degree of P reaches t OR the degree it can develop without losing its
    identity (`pot x`) does (`routes`). To deny the status to the animal the proof also needs that
    these are the ONLY routes (`onlyRoutes`), the necessary half of the account as F0168 sec. 5.2
    states it (necessary and sufficient). An
    infant below t with that potential has the status; an animal of the same degree without it
    has not. -/
theorem potentiality_covers_infant {Being : Type} (Status : Being -> Prop)
    (deg pot : Being -> Nat) (t : Nat) (infant animal : Being)
    -- [moral premise] status if the actual or the potential degree of P reaches t (F0168 sec. 5.2)
    (routes : forall y, t <= deg y \/ t <= pot y -> Status y)
    -- [moral premise] these are the only routes to the status: the necessary half of the potentiality account, which F0168 sec. 5.2 states as necessary and sufficient
    (onlyRoutes : forall y, Status y -> t <= deg y \/ t <= pot y)
    -- [fact] the infant will develop P to the threshold (F0168 sec. 5.2)
    (infantPotential : t <= pot infant)
    -- [fact] the animal will not (F0168 sec. 5.2)
    (animalPotential : pot animal < t)
    -- [fact] equal degree now, below the threshold (F0167 sec. 1.3.1)
    (sameDegree : deg infant = deg animal) (lowDegree : deg infant < t) :
    Status infant /\ Not (Status animal) := by
  refine And.intro (routes infant (by omega)) (fun h => ?_)
  have hr := onlyRoutes animal h
  omega

/-- A0140 (INCONSISTENT) The objection (F0168 sec. 5.2: the potentiality accounts are
    "underinclusive"): a human with severe and permanent cognitive impairment has no potential
    beyond its present degree; with that degree below t, the premise that actual and potential P
    are the ONLY routes to the status (`onlyRoutes`, the necessary half of the account) and "every human has the
    status" cannot both hold. The sufficient condition of the potentiality account alone does not
    exclude another route for this human. -/
theorem potentiality_vs_every_human {Being : Type} (Status : Being -> Prop)
    (deg pot : Being -> Nat) (t : Nat) (p : Being)
    -- [moral premise] actual or potential P reaching t are the only routes to the status: the necessary half of the potentiality account, which F0168 sec. 5.2 states as necessary and sufficient
    (onlyRoutes : forall y, Status y -> t <= deg y \/ t <= pot y)
    -- [fact] the impairment is permanent: no potential beyond the present degree (F0168 sec. 5.2)
    (permanent : pot p <= deg p)
    -- [fact] the present degree is below the threshold (F0168 sec. 5.2)
    (lowDegree : deg p < t)
    -- [moral premise] every human, so this one, has the status
    (everyHuman : Status p) :
    False := by
  have hr := onlyRoutes p everyHuman
  omega

end AnimalEthics.Potentiality

/-! ## A0141 - a reply reconstructed from Singer -/

namespace AnimalEthics.Singer

/-- A0141 (INCONSISTENT) A reply RECONSTRUCTED from Singer to the kind-based and relational views
    (Singer 1974, F0175; Singer 1993 as reported in F0168): species membership is not a morally
    relevant difference. Singer's own principle is equal consideration of interests, which he says
    "may lead to different treatment and different rights" (F0175); the premise used here is
    STRONGER and is this formalization's, not Singer's: equality on the one selected capacity P
    gives the same status (`ownCapacities`, the consistency premise of A0136). With that premise
    the split verdicts of A0137 and A0139 (the human has the status, the animal of equal degree has
    not) are INCONSISTENT. -/
theorem singer_reply_vs_split_verdicts {Being : Type} (Status : Being -> Prop)
    (deg : Being -> Nat) (human animal : Being)
    -- [moral premise] RECONSTRUCTED, stronger than Singer's equal consideration (F0175): equal degree of P, equal status
    (ownCapacities : forall x y, deg x = deg y -> (Status x <-> Status y))
    -- [fact] equal degree of P (F0167 sec. 1.3.1)
    (sameDegree : deg human = deg animal)
    -- [moral premise] the verdict of the kind-based and relational views: the human has the status
    (humanStatus : Status human)
    -- [moral premise] and the animal has not
    (animalNoStatus : Not (Status animal)) :
    False :=
  animalNoStatus (Iff.mp (ownCapacities human animal sameDegree) humanStatus)

end AnimalEthics.Singer

/-! ## A0142 - the same threshold in the abortion domain -/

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
