/-
  PHASE 1 - twinning and the COUNT of human beings killed.
  Lean 4, core only.

  Claim examined: twinning does not weaken "abortion is homicide",
  it strengthens it: at least one homicide, possibly a multiple one.

  Time in days; `split` = the day the embryo divides into two (monozygotic twins
  form up to about day 14). Premises are biological, declared below.
-/

namespace Twinning

variable {Being : Type}

/-- T1 (VALID) Twinning never lowers the count below one: whatever happens later,
    the act kills the organism that exists when it is done. "At least one" holds. -/
theorem T1_at_least_one
    (ExistsAt KilledAt : Being -> Nat -> Prop) (embryo : Being) (t : Nat)
    (exists_now : ExistsAt embryo t)
    (theActKillsWhatExists : forall x, ExistsAt x t -> KilledAt x t)
    : KilledAt embryo t :=
  theActKillsWhatExists embryo exists_now

/-- T2 (VALID) BEFORE the split, the second twin does not exist yet, and only what
    exists can be killed: killing the embryo then is ONE homicide, not two. -/
theorem T2_before_the_split_one_victim
    (ExistsAt KilledAt : Being -> Nat -> Prop) (twinB : Being) (split t : Nat)
    (killingNeedsExistence : forall x s, KilledAt x s -> ExistsAt x s)
    (twinBBeginsAtSplit : forall s, ExistsAt twinB s -> split <= s)
    (early : t < split) :
    Not (KilledAt twinB t) := by
  intro hk
  have h := twinBBeginsAtSplit t (killingNeedsExistence twinB t hk)
  omega

/-- T3 (VALID) AFTER the split there are two organisms; killing both is two
    homicides: a multiple homicide. -/
theorem T3_after_the_split_two_victims
    (KilledAt : Being -> Nat -> Prop) (twinA twinB : Being) (t : Nat)
    (two : Not (twinA = twinB))
    (killedA : KilledAt twinA t) (killedB : KilledAt twinB t) :
    Exists (fun x => Exists (fun y => Not (x = y) /\ KilledAt x t /\ KilledAt y t)) :=
  Exists.intro twinA (Exists.intro twinB (And.intro two (And.intro killedA killedB)))

/-- T4 (INCONSISTENT) "Before the split it is already a double homicide" + the
    premises of T2: to count the future twin, one must count a being that does not
    exist yet. That is the same step as A8 ("it prevents a valued existence"), which
    would make contraception a homicide too. -/
theorem T4_double_before_split_inconsistent
    (ExistsAt KilledAt : Being -> Nat -> Prop) (twinB : Being) (split t : Nat)
    (killingNeedsExistence : forall x s, KilledAt x s -> ExistsAt x s)
    (twinBBeginsAtSplit : forall s, ExistsAt twinB s -> split <= s)
    (early : t < split)
    (claim : KilledAt twinB t) :
    False :=
  T2_before_the_split_one_victim ExistsAt KilledAt twinB split t
    killingNeedsExistence twinBBeginsAtSplit early claim

end Twinning
