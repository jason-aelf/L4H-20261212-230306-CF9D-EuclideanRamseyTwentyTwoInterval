import RamseyInterval.GapChecks

namespace RamseyInterval

private theorem upper0 : gapCheck 33 163 256 31 4 0 = true := by
  decide +kernel

private theorem upper1 : gapCheck 33 163 256 31 4 1 = true := by
  decide +kernel

private theorem upper2 : gapCheck 33 163 256 31 4 2 = true := by
  decide +kernel

private theorem upper3 : gapCheck 33 163 256 31 4 3 = true := by
  decide +kernel

private theorem upper4 : gapCheck 33 163 256 31 4 4 = true := by
  decide +kernel

private theorem upper5 : gapCheck 33 163 256 31 4 5 = true := by
  decide +kernel

private theorem upper6 : gapCheck 33 163 256 31 4 6 = true := by
  decide +kernel

private theorem upper7 : gapCheck 33 163 256 31 4 7 = true := by
  decide +kernel

private theorem upper8 : gapCheck 33 163 256 31 4 8 = true := by
  decide +kernel

private theorem upper9 : gapCheck 33 163 256 31 4 9 = true := by
  decide +kernel

private theorem upper10 : gapCheck 33 163 256 31 4 10 = true := by
  decide +kernel

private theorem upper11 : gapCheck 33 163 256 31 4 11 = true := by
  decide +kernel

private theorem upper12 : gapCheck 33 163 256 31 4 12 = true := by
  decide +kernel

private theorem upper13 : gapCheck 33 163 256 31 4 13 = true := by
  decide +kernel

private theorem upper14 : gapCheck 33 163 256 31 4 14 = true := by
  decide +kernel

private theorem upper15 : gapCheck 33 163 256 31 4 15 = true := by
  decide +kernel

private theorem upper16 : gapCheck 33 163 256 31 4 16 = true := by
  decide +kernel

private theorem upper17 : gapCheck 33 163 256 31 4 17 = true := by
  decide +kernel

private theorem upper18 : gapCheck 33 163 256 31 4 18 = true := by
  decide +kernel

private theorem upper19 : gapCheck 33 163 256 31 4 19 = true := by
  decide +kernel

private theorem upper20 : gapCheck 33 163 256 31 4 20 = true := by
  decide +kernel

private theorem upper21 : gapCheck 33 163 256 31 4 21 = true := by
  decide +kernel

theorem sample30 : ramseyMaxGap 33 22 (163/256) ≤ (31/4) := by
  have upper : ∀ j : Fin 22, gapCheck 33 163 256 31 4 j.val = true := by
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
    (maximum_le 33 163 256 31 4 (by decide) (by decide) (by decide) upper)

end RamseyInterval
