/-
  A0125 - the court's finding against the absolute ban: in the four conditions the absolute ban on aid is unconstitutional in that part
  Verdict: VALID (the equal-treatment premise `ratio` decides; without it the conclusion fails in a countermodel)

  STANDALONE: core Lean 4 only, no imports. The declarations below are copied
  unchanged from Proofs/Rulings/Cappato.lean of the repository (same statements, same proofs).
  Lean checks that each conclusion FOLLOWS from its premises. It does not check
  that a premise is TRUE, nor that it is a faithful reading of the ruling: every premise is
  declared, its comment says what it means and where it is taken from (F0156 sentenza
  n. 242/2019, F0157 ordinanza n. 207/2018, F0158 art. 580 c.p., F0159 law n. 219/2017).
  Check: `lean rulings/snippets/A0125.lean` (or paste the file in https://live.lean-lang.org).
  The `#print axioms` lines at the end must show no axiom beyond propext/Quot.sound/Classical.choice.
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

end Rulings.Cappato

-- Axioms used by the declarations above (expected: at most propext / Quot.sound / Classical.choice):
#print axioms Rulings.Cappato.unconstitutional_in_part
#print axioms Rulings.Cappato.without_ratio_countermodel
