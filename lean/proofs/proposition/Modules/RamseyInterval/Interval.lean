import RamseyGap.Stability
import RamseyInterval.Sample01
import RamseyInterval.Sample02
import RamseyInterval.Sample03
import RamseyInterval.Sample04
import RamseyInterval.Sample05
import RamseyInterval.Sample06
import RamseyInterval.Sample07
import RamseyInterval.Sample08
import RamseyInterval.Sample09
import RamseyInterval.Sample10
import RamseyInterval.Sample11
import RamseyInterval.Sample12
import RamseyInterval.Sample13
import RamseyInterval.Sample14
import RamseyInterval.Sample15
import RamseyInterval.Sample16
import RamseyInterval.Sample17
import RamseyInterval.Sample18
import RamseyInterval.Sample19
import RamseyInterval.Sample20
import RamseyInterval.Sample21
import RamseyInterval.Sample22
import RamseyInterval.Sample23
import RamseyInterval.Sample24
import RamseyInterval.Sample25
import RamseyInterval.Sample26
import RamseyInterval.Sample27
import RamseyInterval.Sample28
import RamseyInterval.Sample29
import RamseyInterval.Sample30
import RamseyInterval.Sample31
import RamseyInterval.Sample32

namespace RamseyInterval

private theorem bound_from {lo hi c d radius : ℝ}
    (hg : ramseyMaxGap 33 22 c ≤ d) (hd : d + 110*radius ≤ 8)
    (hl : c-radius ≤ lo) (hh : hi ≤ c+radius) :
    ∀ u ∈ Set.Icc lo hi, ramseyMaxGap 33 22 u ≤ 8 := by
  intro u hu
  have h := RamseyGap.max_stability (p := 33) (m := 22) (by norm_num) (by decide) u c
  norm_num at h
  have hu' : |u-c| ≤ radius := by
    apply abs_le.mpr
    exact ⟨by linarith only [hl, hu.1], by linarith only [hh, hu.2]⟩
  linarith only [(abs_le.mp h).2, hg, hd, hu']

private theorem split_bound {lo mid hi : ℝ}
    (left : ∀ u ∈ Set.Icc lo mid, ramseyMaxGap 33 22 u ≤ 8)
    (right : ∀ u ∈ Set.Icc mid hi, ramseyMaxGap 33 22 u ≤ 8) :
    ∀ u ∈ Set.Icc lo hi, ramseyMaxGap 33 22 u ≤ 8 := by
  intro u hu
  rcases le_total u mid with h | h
  · exact left u ⟨hu.1, h⟩
  · exact right u ⟨h, hu.2⟩

private theorem bound01 : ∀ u ∈ Set.Icc (9/25) (59/160), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/1600)) sample01 (by norm_num) (by norm_num) (by norm_num)

private theorem bound02 : ∀ u ∈ Set.Icc (59/160) (151/400), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/1600)) sample02 (by norm_num) (by norm_num) (by norm_num)

private theorem bound03 : ∀ u ∈ Set.Icc (151/400) (611/1600), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/3200)) sample03 (by norm_num) (by norm_num) (by norm_num)

private theorem bound04 : ∀ u ∈ Set.Icc (611/1600) (309/800), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/3200)) sample04 (by norm_num) (by norm_num) (by norm_num)

private theorem bound05 : ∀ u ∈ Set.Icc (309/800) (1243/3200), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/6400)) sample05 (by norm_num) (by norm_num) (by norm_num)

private theorem bound06 : ∀ u ∈ Set.Icc (1243/3200) (25/64), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/6400)) sample06 (by norm_num) (by norm_num) (by norm_num)

private theorem bound07 : ∀ u ∈ Set.Icc (25/64) (1257/3200), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/6400)) sample07 (by norm_num) (by norm_num) (by norm_num)

private theorem bound08 : ∀ u ∈ Set.Icc (1257/3200) (79/200), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/6400)) sample08 (by norm_num) (by norm_num) (by norm_num)

private theorem bound09 : ∀ u ∈ Set.Icc (79/200) (639/1600), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/3200)) sample09 (by norm_num) (by norm_num) (by norm_num)

private theorem bound10 : ∀ u ∈ Set.Icc (639/1600) (323/800), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/3200)) sample10 (by norm_num) (by norm_num) (by norm_num)

private theorem bound11 : ∀ u ∈ Set.Icc (323/800) (33/80), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/1600)) sample11 (by norm_num) (by norm_num) (by norm_num)

private theorem bound12 : ∀ u ∈ Set.Icc (33/80) (43/100), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/800)) sample12 (by norm_num) (by norm_num) (by norm_num)

private theorem bound13 : ∀ u ∈ Set.Icc (43/100) (179/400), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/800)) sample13 (by norm_num) (by norm_num) (by norm_num)

private theorem bound14 : ∀ u ∈ Set.Icc (179/400) (73/160), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/1600)) sample14 (by norm_num) (by norm_num) (by norm_num)

private theorem bound15 : ∀ u ∈ Set.Icc (73/160) (93/200), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/1600)) sample15 (by norm_num) (by norm_num) (by norm_num)

private theorem bound16 : ∀ u ∈ Set.Icc (93/200) (193/400), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/800)) sample16 (by norm_num) (by norm_num) (by norm_num)

private theorem bound17 : ∀ u ∈ Set.Icc (193/400) (1/2), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/800)) sample17 (by norm_num) (by norm_num) (by norm_num)

private theorem bound18 : ∀ u ∈ Set.Icc (1/2) (207/400), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/800)) sample18 (by norm_num) (by norm_num) (by norm_num)

private theorem bound19 : ∀ u ∈ Set.Icc (207/400) (107/200), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/800)) sample19 (by norm_num) (by norm_num) (by norm_num)

private theorem bound20 : ∀ u ∈ Set.Icc (107/200) (221/400), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/800)) sample20 (by norm_num) (by norm_num) (by norm_num)

private theorem bound21 : ∀ u ∈ Set.Icc (221/400) (57/100), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/800)) sample21 (by norm_num) (by norm_num) (by norm_num)

private theorem bound22 : ∀ u ∈ Set.Icc (57/100) (47/80), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/800)) sample22 (by norm_num) (by norm_num) (by norm_num)

private theorem bound23 : ∀ u ∈ Set.Icc (47/80) (477/800), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/1600)) sample23 (by norm_num) (by norm_num) (by norm_num)

private theorem bound24 : ∀ u ∈ Set.Icc (477/800) (961/1600), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/3200)) sample24 (by norm_num) (by norm_num) (by norm_num)

private theorem bound25 : ∀ u ∈ Set.Icc (961/1600) (121/200), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/3200)) sample25 (by norm_num) (by norm_num) (by norm_num)

private theorem bound26 : ∀ u ∈ Set.Icc (121/200) (491/800), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/1600)) sample26 (by norm_num) (by norm_num) (by norm_num)

private theorem bound27 : ∀ u ∈ Set.Icc (491/800) (249/400), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/1600)) sample27 (by norm_num) (by norm_num) (by norm_num)

private theorem bound28 : ∀ u ∈ Set.Icc (249/400) (101/160), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/1600)) sample28 (by norm_num) (by norm_num) (by norm_num)

private theorem bound29 : ∀ u ∈ Set.Icc (101/160) (1017/1600), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/3200)) sample29 (by norm_num) (by norm_num) (by norm_num)

private theorem bound30 : ∀ u ∈ Set.Icc (1017/1600) (2041/3200), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/6400)) sample30 (by norm_num) (by norm_num) (by norm_num)

private theorem bound31 : ∀ u ∈ Set.Icc (2041/3200) (4089/6400), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/12800)) sample31 (by norm_num) (by norm_num) (by norm_num)

private theorem bound32 : ∀ u ∈ Set.Icc (4089/6400) (16/25), ramseyMaxGap 33 22 u ≤ 8 :=
  bound_from (radius := (7/12800)) sample32 (by norm_num) (by norm_num) (by norm_num)

theorem interval_bound : ∀ u ∈ Set.Icc ((9 : ℝ)/25) (16/25), ramseyMaxGap 33 22 u ≤ 8 :=
  (split_bound (mid := (1/2))
    (split_bound (mid := (43/100))
      (split_bound (mid := (79/200))
        (split_bound (mid := (151/400))
          (split_bound (mid := (59/160))
            bound01
            bound02)
          (split_bound (mid := (309/800))
            (split_bound (mid := (611/1600))
              bound03
              bound04)
            (split_bound (mid := (25/64))
              (split_bound (mid := (1243/3200))
                bound05
                bound06)
              (split_bound (mid := (1257/3200))
                bound07
                bound08))))
        (split_bound (mid := (33/80))
          (split_bound (mid := (323/800))
            (split_bound (mid := (639/1600))
              bound09
              bound10)
            bound11)
          bound12))
      (split_bound (mid := (93/200))
        (split_bound (mid := (179/400))
          bound13
          (split_bound (mid := (73/160))
            bound14
            bound15))
        (split_bound (mid := (193/400))
          bound16
          bound17)))
    (split_bound (mid := (57/100))
      (split_bound (mid := (107/200))
        (split_bound (mid := (207/400))
          bound18
          bound19)
        (split_bound (mid := (221/400))
          bound20
          bound21))
      (split_bound (mid := (121/200))
        (split_bound (mid := (47/80))
          bound22
          (split_bound (mid := (477/800))
            bound23
            (split_bound (mid := (961/1600))
              bound24
              bound25)))
        (split_bound (mid := (249/400))
          (split_bound (mid := (491/800))
            bound26
            bound27)
          (split_bound (mid := (101/160))
            bound28
            (split_bound (mid := (1017/1600))
              bound29
              (split_bound (mid := (2041/3200))
                bound30
                (split_bound (mid := (4089/6400))
                  bound31
                  bound32))))))))

end RamseyInterval
