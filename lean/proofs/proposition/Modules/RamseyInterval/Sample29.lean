import RamseyInterval.GapChecks

namespace RamseyInterval

private theorem upper0 : gapCheck 33 2027 3200 377 50 0 = true := by
  decide +kernel

private theorem upper1 : gapCheck 33 2027 3200 377 50 1 = true := by
  decide +kernel

private theorem upper2 : gapCheck 33 2027 3200 377 50 2 = true := by
  decide +kernel

private theorem upper3 : gapCheck 33 2027 3200 377 50 3 = true := by
  decide +kernel

private theorem upper4 : gapCheck 33 2027 3200 377 50 4 = true := by
  decide +kernel

private theorem upper5 : gapCheck 33 2027 3200 377 50 5 = true := by
  decide +kernel

private theorem upper6 : gapCheck 33 2027 3200 377 50 6 = true := by
  decide +kernel

private theorem upper7 : gapCheck 33 2027 3200 377 50 7 = true := by
  decide +kernel

private theorem upper8 : gapCheck 33 2027 3200 377 50 8 = true := by
  decide +kernel

private theorem upper9 : gapCheck 33 2027 3200 377 50 9 = true := by
  decide +kernel

private theorem upper10 : gapCheck 33 2027 3200 377 50 10 = true := by
  decide +kernel

private theorem upper11 : gapCheck 33 2027 3200 377 50 11 = true := by
  decide +kernel

private theorem upper12 : gapCheck 33 2027 3200 377 50 12 = true := by
  decide +kernel

private theorem upper13 : gapCheck 33 2027 3200 377 50 13 = true := by
  decide +kernel

private theorem upper14 : gapCheck 33 2027 3200 377 50 14 = true := by
  decide +kernel

private theorem upper15 : gapCheck 33 2027 3200 377 50 15 = true := by
  decide +kernel

private theorem upper16 : gapCheck 33 2027 3200 377 50 16 = true := by
  decide +kernel

private theorem upper17 : gapCheck 33 2027 3200 377 50 17 = true := by
  decide +kernel

private theorem upper18 : gapCheck 33 2027 3200 377 50 18 = true := by
  decide +kernel

private theorem upper19 : gapCheck 33 2027 3200 377 50 19 = true := by
  decide +kernel

private theorem upper20 : gapCheck 33 2027 3200 377 50 20 = true := by
  decide +kernel

private theorem upper21 : gapCheck 33 2027 3200 377 50 21 = true := by
  decide +kernel

theorem sample29 : ramseyMaxGap 33 22 (2027/3200) ≤ (377/50) := by
  have upper : ∀ j : Fin 22, gapCheck 33 2027 3200 377 50 j.val = true := by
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
    (maximum_le 33 2027 3200 377 50 (by decide) (by decide) (by decide) upper)

end RamseyInterval
