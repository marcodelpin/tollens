/-
  NEGATIVE CONTROL for A0069 (was K42) - The third way: goodness grounded in God's nature (Adams, Alston), and the dilemma relocated

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and a generic automatic proof. They must
  compile: they show the generic tactic is strong enough.
  Part 2 (after each marker): nature_not_arbitrary without "nature_necessary" (relocated_arbitrariness gives the opposite), and the dilemma's conclusion in the model of third_way_consistent; same generic proof.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Classics.Euthyphro

/-- What grounds goodness: God's will, a standard independent of God, or God's nature. -/
inductive Ground where
  | will
  | external
  | nature

/-! ### A0069 - The third way: goodness grounded in God's nature

  Same vocabulary as A0068. `nature w x`: x accords with God's nature, as it is in world w.
  The reply: goodness is what accords with God's nature, God wills what accords with his
  nature, and his nature is the same in every world. -/

/-- A0069 (VALID) With goodness following the nature, and the nature the same in every world (`nature_necessary`), an act that does not accord with the nature in one
    world (`c` is cruelty) is good in no world: the first cost does not arise. -/
theorem nature_not_arbitrary {W X : Type} (good nature : W -> X -> Prop) (c : X) (w0 : W)
    (good_is_nature : forall w x, good w x <-> nature w x)
    (nature_necessary : forall w v x, nature w x <-> nature v x)
    (c_against_nature : Not (nature w0 c)) : Not (exists w, good w c) := by
  intro h
  cases h with
  | intro w hw => exact c_against_nature ((nature_necessary w w0 c).1 ((good_is_nature w c).1 hw))

/-- A0069 (CONSISTENT) The third way without exhaustiveness. Model: goodness grounded in the
    nature; two worlds, two acts (`true` kindness, `false` cruelty); the nature is the same in
    both worlds and accords with kindness only; God wills, and goodness is, what accords with
    the nature. Then: the dilemma's other premises hold (the two costs, as conditionals, hold
    vacuously), will and good coincide in every world, the nature is necessary, cruelty is good
    in no world (not arbitrary), and goodness is not independent of God; exhaustiveness fails
    and so does the dilemma's conclusion. -/
theorem third_way_consistent :
    let ground := Ground.nature
    let nature := fun (_ : Bool) (x : Bool) => x = true
    let willed := nature
    let good := nature
    let arbitrary := exists w, good w false
    let independent := ground = Ground.external
    (ground = Ground.will -> arbitrary) /\ (ground = Ground.external -> independent) /\
    (forall w x, willed w x <-> good w x) /\
    (forall w v x, nature w x <-> nature v x) /\
    Not (ground = Ground.will \/ ground = Ground.external) /\
    Not (arbitrary \/ independent) := by
  refine And.intro (fun h => Ground.noConfusion h) (And.intro id (And.intro ?_ (And.intro ?_ ?_)))
  case refine_1 => exact fun _ _ => Iff.intro id id
  case refine_2 => exact fun _ _ _ => Iff.intro id id
  case refine_3 =>
    refine And.intro ?_ ?_
    case refine_1 =>
      intro h
      cases h with
      | inl h1 => exact Ground.noConfusion h1
      | inr h2 => exact Ground.noConfusion h2
    case refine_2 =>
      intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | intro w hw => exact Bool.noConfusion hw
      | inr h2 => exact Ground.noConfusion h2

/-- A0069 (VALID) The dilemma relocated (IEP, Sec. 4.c: "is not arbitrariness still present?"):
    if God's nature could have been otherwise, so that in some world it accords with cruelty
    (`nature_could_differ`), then with goodness following the nature cruelty is good in some
    world. The decisive premise is the denial of `nature_necessary` in `nature_not_arbitrary`. -/
theorem relocated_arbitrariness {W X : Type} (good nature : W -> X -> Prop) (c : X)
    (good_is_nature : forall w x, good w x <-> nature w x)
    (nature_could_differ : exists w, nature w c) : exists w, good w c := by
  cases nature_could_differ with
  | intro w hw => exact Exists.intro w ((good_is_nature w c).2 hw)

theorem nature_not_arbitrary_twin {W X : Type} (good nature : W -> X -> Prop) (c : X) (w0 : W)
    (good_is_nature : forall w x, good w x <-> nature w x)
    (nature_necessary : forall w v x, nature w x <-> nature v x)
    (c_against_nature : Not (nature w0 c)) : Not (exists w, good w c) := by
  first | assumption | trivial | grind | solve_by_elim [nature_not_arbitrary] | (apply nature_not_arbitrary <;> assumption)

theorem relocated_arbitrariness_twin {W X : Type} (good nature : W -> X -> Prop) (c : X)
    (good_is_nature : forall w x, good w x <-> nature w x)
    (nature_could_differ : exists w, nature w c) : exists w, good w c := by
  first | assumption | trivial | grind | solve_by_elim [relocated_arbitrariness] | (apply relocated_arbitrariness <;> assumption)

-- CONTROL A0069.1 nature_not_arbitrary: drop premise "nature_necessary"
theorem nature_necessary_control {W X : Type} (good nature : W -> X -> Prop) (c : X) (w0 : W)
    (good_is_nature : forall w x, good w x <-> nature w x)
    (c_against_nature : Not (nature w0 c)) : Not (exists w, good w c) := by
  first | assumption | trivial | grind | solve_by_elim [nature_not_arbitrary] | (apply nature_not_arbitrary <;> assumption)

-- CONTROL A0069.2 the dilemma's conclusion in the model of third_way_consistent (ground = nature)
theorem third_way_control :
    let nature := fun (_ : Bool) (x : Bool) => x = true
    (exists w, nature w false) \/ (Ground.nature = Ground.external) := by
  first | assumption | trivial | grind | solve_by_elim [third_way_consistent] | (apply third_way_consistent <;> assumption)

end Classics.Euthyphro
