import RamseyInterval.GapChecks

namespace RamseyInterval

private theorem upper0 : gapCheck 29 1 2 17 3 0 = true := by
  decide +kernel

private theorem upper1 : gapCheck 29 1 2 17 3 1 = true := by
  decide +kernel

private theorem upper2 : gapCheck 29 1 2 17 3 2 = true := by
  decide +kernel

private theorem upper3 : gapCheck 29 1 2 17 3 3 = true := by
  decide +kernel

private theorem upper4 : gapCheck 29 1 2 17 3 4 = true := by
  decide +kernel

private theorem upper5 : gapCheck 29 1 2 17 3 5 = true := by
  decide +kernel

private theorem upper6 : gapCheck 29 1 2 17 3 6 = true := by
  decide +kernel

private theorem upper7 : gapCheck 29 1 2 17 3 7 = true := by
  decide +kernel

private theorem upper8 : gapCheck 29 1 2 17 3 8 = true := by
  decide +kernel

private theorem upper9 : gapCheck 29 1 2 17 3 9 = true := by
  decide +kernel

private theorem upper10 : gapCheck 29 1 2 17 3 10 = true := by
  decide +kernel

private theorem upper11 : gapCheck 29 1 2 17 3 11 = true := by
  decide +kernel

private theorem upper12 : gapCheck 29 1 2 17 3 12 = true := by
  decide +kernel

private theorem upper13 : gapCheck 29 1 2 17 3 13 = true := by
  decide +kernel

private theorem upper14 : gapCheck 29 1 2 17 3 14 = true := by
  decide +kernel

private theorem upper15 : gapCheck 29 1 2 17 3 15 = true := by
  decide +kernel

private theorem upper16 : gapCheck 29 1 2 17 3 16 = true := by
  decide +kernel

private theorem upper17 : gapCheck 29 1 2 17 3 17 = true := by
  decide +kernel

private theorem upper18 : gapCheck 29 1 2 17 3 18 = true := by
  decide +kernel

private theorem upper19 : gapCheck 29 1 2 17 3 19 = true := by
  decide +kernel

private theorem upper20 : gapCheck 29 1 2 17 3 20 = true := by
  decide +kernel

private theorem upper21 : gapCheck 29 1 2 17 3 21 = true := by
  decide +kernel

theorem half : ramseyMaxGap 29 22 (1/2) = (17/3) := by
  have upper : ∀ j : Fin 22, gapCheck 29 1 2 17 3 j.val = true := by
    intro j
    fin_cases j
    · exact upper0
    · exact upper1
    · exact upper2
    · exact upper3
    · exact upper4
    · exact upper5
    · exact upper6
    · exact upper7
    · exact upper8
    · exact upper9
    · exact upper10
    · exact upper11
    · exact upper12
    · exact upper13
    · exact upper14
    · exact upper15
    · exact upper16
    · exact upper17
    · exact upper18
    · exact upper19
    · exact upper20
    · exact upper21
  have lower : (17 : ℤ)*((2*(8-2) : ℕ) : ℤ) ≤
      (3 : ℤ)*gapTicks 29 1 2 22 2 8 4 := by
    decide +kernel
  simpa only [Nat.cast_ofNat, Nat.cast_one] using le_antisymm
    (maximum_le 29 1 2 17 3 (by decide) (by decide) (by decide) upper)
    (maximum_ge 29 1 2 17 3 2 8 4 (by decide) (by decide) (by decide) (by decide) lower)

end RamseyInterval
