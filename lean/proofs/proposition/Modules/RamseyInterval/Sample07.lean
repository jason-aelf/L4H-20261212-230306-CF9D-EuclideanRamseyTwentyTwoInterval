import RamseyInterval.GapChecks

namespace RamseyInterval

private theorem upper0 : gapCheck 33 2507 6400 2507 320 0 = true := by
  decide +kernel

private theorem upper1 : gapCheck 33 2507 6400 2507 320 1 = true := by
  decide +kernel

private theorem upper2 : gapCheck 33 2507 6400 2507 320 2 = true := by
  decide +kernel

private theorem upper3 : gapCheck 33 2507 6400 2507 320 3 = true := by
  decide +kernel

private theorem upper4 : gapCheck 33 2507 6400 2507 320 4 = true := by
  decide +kernel

private theorem upper5 : gapCheck 33 2507 6400 2507 320 5 = true := by
  decide +kernel

private theorem upper6 : gapCheck 33 2507 6400 2507 320 6 = true := by
  decide +kernel

private theorem upper7 : gapCheck 33 2507 6400 2507 320 7 = true := by
  decide +kernel

private theorem upper8 : gapCheck 33 2507 6400 2507 320 8 = true := by
  decide +kernel

private theorem upper9 : gapCheck 33 2507 6400 2507 320 9 = true := by
  decide +kernel

private theorem upper10 : gapCheck 33 2507 6400 2507 320 10 = true := by
  decide +kernel

private theorem upper11 : gapCheck 33 2507 6400 2507 320 11 = true := by
  decide +kernel

private theorem upper12 : gapCheck 33 2507 6400 2507 320 12 = true := by
  decide +kernel

private theorem upper13 : gapCheck 33 2507 6400 2507 320 13 = true := by
  decide +kernel

private theorem upper14 : gapCheck 33 2507 6400 2507 320 14 = true := by
  decide +kernel

private theorem upper15 : gapCheck 33 2507 6400 2507 320 15 = true := by
  decide +kernel

private theorem upper16 : gapCheck 33 2507 6400 2507 320 16 = true := by
  decide +kernel

private theorem upper17 : gapCheck 33 2507 6400 2507 320 17 = true := by
  decide +kernel

private theorem upper18 : gapCheck 33 2507 6400 2507 320 18 = true := by
  decide +kernel

private theorem upper19 : gapCheck 33 2507 6400 2507 320 19 = true := by
  decide +kernel

private theorem upper20 : gapCheck 33 2507 6400 2507 320 20 = true := by
  decide +kernel

private theorem upper21 : gapCheck 33 2507 6400 2507 320 21 = true := by
  decide +kernel

theorem sample07 : ramseyMaxGap 33 22 (2507/6400) ≤ (2507/320) := by
  have upper : ∀ j : Fin 22, gapCheck 33 2507 6400 2507 320 j.val = true := by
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
    (maximum_le 33 2507 6400 2507 320 (by decide) (by decide) (by decide) upper)

end RamseyInterval
