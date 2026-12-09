/-
  NEGATIVE CONTROL for A0144 - the delay: the same dates, two horizons

  Part 1 (before the first "-- CONTROL" marker): the declarations of the snippet and the
  "twin" theorems, each with ALL its premises and the same generic proof. They must
  compile: they show the proof method is not the reason for the failures below.
  Part 2 (after each marker): the same statement with its DECISIVE premise removed or weakened.
  Each one MUST FAIL to compile. Run: `bash verify.sh`.
-/

namespace Editorials.Delay

/-- A0144 (VALID only with the added premise) Ambrosi: the first reactor comes at the earliest
    eight years after the 2026 law (the minister's "2034-35", quoted by F0176), and a delay of
    eight years or more is too long for the goal she names (emission cuts): RECONSTRUCTED from
    "dieci anni per un clima che cambia velocemente ... sono tantissimi" as an acceptable
    horizon `H` below 8. So the delay is not acceptable for that goal. -/
theorem N2_delay_too_long (delay H : Nat)
    -- [fact] first reactor no earlier than 2034, eight years after the law: the minister's estimate quoted by F0176 (2026)
    (dates : 8 <= delay)
    -- [Ambrosi's premise] RECONSTRUCTED: the acceptable horizon for the goal is under eight years
    (horizon : H < 8) :
    Not (delay <= H) := by
  omega

/-- A0144 (VALID only with the added premise) Sola: the first reactor comes in 2033, "massimo il
    2034", at most eight years after the law (the government's schedule, as F0177 reports it),
    and eight years are an acceptable horizon for the goal he names (supply without fossil
    fuels): RECONSTRUCTED from "otto anni passano in fretta". So the delay is acceptable. -/
theorem N2_delay_acceptable (delay H : Nat)
    -- [fact] first reactor in 2033, at most 2034: the schedule as reported by F0177 (2026)
    (dates : delay <= 8)
    -- [Sola's premise] RECONSTRUCTED: an eight-year horizon is acceptable for the goal
    (horizon : 8 <= H) :
    delay <= H := by
  omega

/-- A0144 (countermodel) What `horizon` does for `N2_delay_too_long`: with the delay at 8 (the
    year 2034, inside both editorials' ranges) and a horizon of 8, the fact premise holds and
    the conclusion fails: the dates alone do not give it. -/
theorem N2_dates_alone_countermodel : (8 : Nat) <= 8 /\ (8 : Nat) <= 8 :=
  And.intro (Nat.le_refl 8) (Nat.le_refl 8)

/-- A0144 (countermodel) What `horizon` does for `N2_delay_acceptable`: with the delay at 8 and a
    horizon of 7, the fact premise (`delay <= 8`) holds and the conclusion (`delay <= H`) fails:
    the dates alone do not give Sola's conclusion either. -/
theorem N2_dates_alone_countermodel_acceptable : (8 : Nat) <= 8 /\ Not ((8 : Nat) <= 7) :=
  And.intro (Nat.le_refl 8) (by decide)

/-- A0144 (CONSISTENT) The two editorials' dates overlap: a delay of 8 (2034) satisfies both
    fact premises at once. Their opposite conclusions come from the horizons, not from the dates. -/
theorem N2_dates_overlap : Exists fun delay : Nat => 8 <= delay /\ delay <= 8 :=
  Exists.intro 8 (And.intro (Nat.le_refl 8) (Nat.le_refl 8))

-- CONTROL A0144.1 N2_delay_too_long without Ambrosi's `horizon` (N2_dates_alone_countermodel is a countermodel)
theorem N2_delay_too_long_control (delay H : Nat)
    (dates : 8 <= delay) :
    Not (delay <= H) := by
  omega

-- CONTROL A0144.2 N2_delay_acceptable without Sola's `horizon` (N2_dates_alone_countermodel_acceptable is a countermodel)
theorem N2_delay_acceptable_control (delay H : Nat)
    (dates : delay <= 8) :
    delay <= H := by
  omega

end Editorials.Delay
