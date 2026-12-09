/-
  NEGATIVE CONTROL for A0125 - the court's finding against the absolute ban: in the four conditions the absolute ban on aid is unconstitutional in that part

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise weakened, or a
  claim that a model declared above refutes. Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Rulings.Cappato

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

theorem unconstitutional_in_part_twin {P : Type}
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

-- CONTROL A0125.1 unconstitutional_in_part: "ratio" weakened to a premise that says nothing (True)
theorem unconstitutional_in_part_control {P : Type}
    (Irreversible Intolerable Sustained Capable : P -> Prop)
    (MayChooseDeath BanRequired LimitsChoice AbsoluteBanUnconstitutional : P -> Prop)
    (lawful : forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> MayChooseDeath p)
    (ratio : forall p, MayChooseDeath p -> Capable p -> True)
    (limits : forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> LimitsChoice p)
    (test : forall p, LimitsChoice p -> Not (BanRequired p) -> AbsoluteBanUnconstitutional p) :
    forall p, Irreversible p -> Intolerable p -> Sustained p -> Capable p -> AbsoluteBanUnconstitutional p := by
  intro p hr hi hs hc
  exact test p (limits p hr hi hs hc) (ratio p (lawful p hr hi hs hc) hc)

-- CONTROL A0125.2 the conclusion of unconstitutional_in_part claimed in the model without "ratio" (without_ratio_countermodel is a countermodel)
theorem without_ratio_control : (fun (_ : Unit) => False) () := by
  decide

end Rulings.Cappato
