import RamseyInterval.GapChecks

namespace RamseyInterval

private theorem upper0 : gapCheck 33 1003 1600 178 25 0 = true := by
  decide +kernel

private theorem upper1 : gapCheck 33 1003 1600 178 25 1 = true := by
  decide +kernel

private theorem upper2 : gapCheck 33 1003 1600 178 25 2 = true := by
  decide +kernel

private theorem upper3 : gapCheck 33 1003 1600 178 25 3 = true := by
  decide +kernel

private theorem upper4 : gapCheck 33 1003 1600 178 25 4 = true := by
  decide +kernel

private theorem upper5 : gapCheck 33 1003 1600 178 25 5 = true := by
  decide +kernel

private theorem upper6 : gapCheck 33 1003 1600 178 25 6 = true := by
  decide +kernel

private theorem upper7 : gapCheck 33 1003 1600 178 25 7 = true := by
  decide +kernel

private theorem upper8 : gapCheck 33 1003 1600 178 25 8 = true := by
  decide +kernel

private theorem upper9 : gapCheck 33 1003 1600 178 25 9 = true := by
  decide +kernel

private theorem upper10 : gapCheck 33 1003 1600 178 25 10 = true := by
  decide +kernel

private theorem upper11 : gapCheck 33 1003 1600 178 25 11 = true := by
  decide +kernel

private theorem upper12 : gapCheck 33 1003 1600 178 25 12 = true := by
  decide +kernel

private theorem upper13 : gapCheck 33 1003 1600 178 25 13 = true := by
  decide +kernel

private theorem upper14 : gapCheck 33 1003 1600 178 25 14 = true := by
  decide +kernel

private theorem upper15 : gapCheck 33 1003 1600 178 25 15 = true := by
  decide +kernel

private theorem upper16 : gapCheck 33 1003 1600 178 25 16 = true := by
  decide +kernel

private theorem upper17 : gapCheck 33 1003 1600 178 25 17 = true := by
  decide +kernel

private theorem upper18 : gapCheck 33 1003 1600 178 25 18 = true := by
  decide +kernel

private theorem upper19 : gapCheck 33 1003 1600 178 25 19 = true := by
  decide +kernel

private theorem upper20 : gapCheck 33 1003 1600 178 25 20 = true := by
  decide +kernel

private theorem upper21 : gapCheck 33 1003 1600 178 25 21 = true := by
  decide +kernel

theorem sample28 : ramseyMaxGap 33 22 (1003/1600) ≤ (178/25) := by
  have upper : ∀ j : Fin 22, gapCheck 33 1003 1600 178 25 j.val = true := by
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
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    (maximum_le 33 1003 1600 178 25 (by decide) (by decide) (by decide) upper)

end RamseyInterval
