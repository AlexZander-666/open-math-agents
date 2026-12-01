import OMAReductions.R_oeis_a236374_R1

-- Step oeis-a236374.R1.H1: the finite range 32 <= n <= 100.
-- Credit: @AlexZander-666
-- SPDX-License-Identifier: Apache-2.0

private lemma good_of_sum (n k m t : ℕ)
    (hs : 4 * Nat.totient k + Nat.totient (n - k) = 8 * m)
    (ht : Nat.totient m = t)
    (hp : Nat.Prime (2 ^ (m - 1) * t - 1)) :
    OMA.S_oeis_a236374.Good n k := by
  unfold OMA.S_oeis_a236374.Good
  rw [hs]
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 8), ht]
  exact ⟨dvd_mul_right 8 m, hp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a236374_R1.H1 := by
  intro n hn h31
  interval_cases n
  · exact ⟨8, by decide, by decide,
      good_of_sum 32 8 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨13, by decide, by decide,
      good_of_sum 33 13 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, by decide,
      good_of_sum 34 1 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨2, by decide, by decide,
      good_of_sum 35 2 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨4, by decide, by decide,
      good_of_sum 36 4 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨3, by decide, by decide,
      good_of_sum 37 3 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨4, by decide, by decide,
      good_of_sum 38 4 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨22, by decide, by decide,
      good_of_sum 39 22 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨6, by decide, by decide,
      good_of_sum 40 6 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨21, by decide, by decide,
      good_of_sum 41 21 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨12, by decide, by decide,
      good_of_sum 42 12 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨3, by decide, by decide,
      good_of_sum 43 3 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨4, by decide, by decide,
      good_of_sum 44 4 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, by decide,
      good_of_sum 45 1 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨2, by decide, by decide,
      good_of_sum 46 2 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨23, by decide, by decide,
      good_of_sum 47 23 12 4 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨28, by decide, by decide,
      good_of_sum 48 28 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨8, by decide, by decide,
      good_of_sum 49 8 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨15, by decide, by decide,
      good_of_sum 50 15 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, by decide,
      good_of_sum 51 1 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨2, by decide, by decide,
      good_of_sum 52 2 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨12, by decide, by decide,
      good_of_sum 53 12 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨6, by decide, by decide,
      good_of_sum 54 6 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨2, by decide, by decide,
      good_of_sum 55 2 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨22, by decide, by decide,
      good_of_sum 56 22 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨42, by decide, by decide,
      good_of_sum 57 42 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨7, by decide, by decide,
      good_of_sum 58 7 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨11, by decide, by decide,
      good_of_sum 59 11 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨5, by decide, by decide,
      good_of_sum 60 5 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨16, by decide, by decide,
      good_of_sum 61 16 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨22, by decide, by decide,
      good_of_sum 62 22 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨3, by decide, by decide,
      good_of_sum 63 3 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨4, by decide, by decide,
      good_of_sum 64 4 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨10, by decide, by decide,
      good_of_sum 65 10 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨6, by decide, by decide,
      good_of_sum 66 6 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, by decide,
      good_of_sum 67 1 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨2, by decide, by decide,
      good_of_sum 68 2 3 2 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨4, by decide, by decide,
      good_of_sum 69 4 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨22, by decide, by decide,
      good_of_sum 70 22 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨6, by decide, by decide,
      good_of_sum 71 6 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨16, by decide, by decide,
      good_of_sum 72 16 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨9, by decide, by decide,
      good_of_sum 73 9 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨23, by decide, by decide,
      good_of_sum 74 23 15 8 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨7, by decide, by decide,
      good_of_sum 75 7 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨20, by decide, by decide,
      good_of_sum 76 20 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨9, by decide, by decide,
      good_of_sum 77 9 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨14, by decide, by decide,
      good_of_sum 78 14 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨27, by decide, by decide,
      good_of_sum 79 27 12 4 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨5, by decide, by decide,
      good_of_sum 80 5 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨17, by decide, by decide,
      good_of_sum 81 17 12 4 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨14, by decide, by decide,
      good_of_sum 82 14 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨8, by decide, by decide,
      good_of_sum 83 8 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨44, by decide, by decide,
      good_of_sum 84 44 12 4 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨10, by decide, by decide,
      good_of_sum 85 10 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨16, by decide, by decide,
      good_of_sum 86 16 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨5, by decide, by decide,
      good_of_sum 87 5 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨16, by decide, by decide,
      good_of_sum 88 16 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨9, by decide, by decide,
      good_of_sum 89 9 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨8, by decide, by decide,
      good_of_sum 90 8 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨18, by decide, by decide,
      good_of_sum 91 18 12 4 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨10, by decide, by decide,
      good_of_sum 92 10 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨5, by decide, by decide,
      good_of_sum 93 5 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨12, by decide, by decide,
      good_of_sum 94 12 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨6, by decide, by decide,
      good_of_sum 95 6 12 4 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨8, by decide, by decide,
      good_of_sum 96 8 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨17, by decide, by decide,
      good_of_sum 97 17 12 4 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨10, by decide, by decide,
      good_of_sum 98 10 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨15, by decide, by decide,
      good_of_sum 99 15 7 6 (by decide) (by decide) (by norm_num)⟩
  · exact ⟨12, by decide, by decide,
      good_of_sum 100 12 7 6 (by decide) (by decide) (by norm_num)⟩
