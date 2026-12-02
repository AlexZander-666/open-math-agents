import OMAReductions.R_oeis_a071558_R1

-- Source of the statement: reductions/oeis-a071558.R1.lean (Apache-2.0).
-- Each successive entry supplies one multiplier. The two gcds test divisibility
-- by all possible least prime factors of a composite in the certified range.

namespace A071558Finite

private def trialMultiple : ℕ := Nat.factorialBinarySplitting 5000

private theorem prime_of_test {p : ℕ} (hp : 1 < p) (hb : p ≤ 25000000)
    (hg : Nat.gcd p trialMultiple = 1) : Nat.Prime p := by
  have hcop : Nat.Coprime p (Nat.factorial 5000) := by
    rw [Nat.factorial_eq_factorialBinarySplitting]
    exact hg
  have hmin := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hcop
  by_contra h
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) h
  nlinarith

private def test (n k : ℕ) : Bool :=
  decide (0 < k ∧ 25 * k ^ 2 < 2304 * n ∧ n * k + 1 ≤ 25000000 ∧
    Nat.gcd (n * k - 1) trialMultiple = 1 ∧ Nat.gcd (n * k + 1) trialMultiple = 1)

private def scan (start : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => test start k && scan (start + 1) ks

private def Covered (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → ∃ k, test n k = true

private theorem fromList (lo hi : ℕ) (ks : List ℕ)
    (hlen : hi = lo + ks.length) (hc : scan lo ks = true) : Covered lo hi := by
  subst hi
  induction ks generalizing lo with
  | nil =>
    intro n hn hn'
    simp at hn'
    omega
  | cons k ks ih =>
    obtain ⟨hk, ht⟩ := Bool.and_eq_true_iff.mp hc
    intro n hn hn'
    by_cases he : n = lo
    · subst n
      exact ⟨k, hk⟩
    · simp only [List.length_cons] at hn'
      exact ih (lo + 1) ht n (by omega) (by omega)

private theorem join {lo mid hi : ℕ} (hl : Covered lo mid) (hr : Covered mid hi) :
    Covered lo hi := by
  intro n hn hn'
  by_cases h : n < mid
  · exact hl n hn h
  · exact hr n (by omega) hn'

private theorem block17262 : Covered 17262 17310 :=
  fromList 17262 17310
    [64, 24, 33, 52, 27, 54, 11, 72, 12, 30, 69, 210, 5, 144, 3, 26, 69, 300, 8, 30, 9, 34,
      105, 120, 17, 36, 54, 42, 3, 462, 1, 36, 18, 2, 147, 186, 4, 72, 39, 22, 6, 24, 17, 42,
      12, 6, 15, 72] rfl (by decide +kernel)

private theorem block17310 : Covered 17310 17358 :=
  fromList 17310 17358
    [7, 42, 84, 20, 27, 84, 42, 24, 9, 10, 63, 48, 20, 174, 3, 2, 18, 120, 6, 90, 6, 12, 6,
      126, 13, 18, 60, 50, 84, 78, 9, 48, 36, 10, 210, 12, 15, 30, 6, 18, 24, 642, 40, 36, 42,
      44, 3, 90] rfl (by decide +kernel)

private theorem block17358 : Covered 17358 17406 :=
  fromList 17358 17406
    [6, 72, 33, 68, 9, 204, 18, 42, 12, 10, 30, 48, 15, 18, 6, 4, 33, 12, 7, 570, 45, 2, 9,
      72, 35, 210, 27, 6, 33, 156, 1, 30, 132, 28, 99, 30, 3, 42, 18, 6, 150, 102, 8, 198, 30,
      46, 15, 24] rfl (by decide +kernel)

private theorem block17406 : Covered 17406 17454 :=
  fromList 17406 17454
    [17, 114, 21, 40, 63, 12, 6, 60, 90, 24, 12, 24, 1, 120, 48, 2, 9, 66, 2, 6, 150, 64, 90,
      252, 3, 528, 30, 10, 165, 36, 5, 90, 9, 12, 39, 612, 61, 24, 18, 16, 78, 6, 34, 78, 9,
      98, 105, 90] rfl (by decide +kernel)

private theorem block17454 : Covered 17454 17502 :=
  fromList 17454 17502
    [3, 216, 63, 4, 75, 18, 6, 78, 21, 44, 12, 12, 25, 6, 39, 20, 9, 108, 11, 54, 15, 6, 102,
      210, 46, 48, 75, 2, 21, 126, 7, 12, 255, 74, 36, 48, 1, 282, 9, 10, 12, 54, 8, 24, 30,
      10, 24, 102] rfl (by decide +kernel)

private theorem block17502 : Covered 17502 17550 :=
  fromList 17502 17550
    [5, 144, 60, 40, 45, 150, 5, 138, 15, 80, 30, 180, 3, 54, 12, 34, 60, 78, 24, 90, 66, 26,
      183, 18, 2, 60, 54, 30, 9, 108, 36, 294, 45, 4, 33, 126, 6, 18, 33, 2, 6, 30, 5, 24, 27,
      224, 9, 18] rfl (by decide +kernel)

private theorem block17550 : Covered 17550 17598 :=
  fromList 17550 17598
    [4, 48, 216, 20, 33, 30, 30, 126, 30, 22, 6, 30, 11, 54, 33, 14, 15, 24, 15, 18, 3, 32,
      30, 36, 15, 390, 12, 26, 54, 42, 1, 42, 111, 114, 15, 180, 13, 24, 6, 40, 30, 198, 5,
      204, 15, 4, 12, 66] rfl (by decide +kernel)

private theorem block17598 : Covered 17598 17646 :=
  fromList 17598 17646
    [1, 402, 42, 18, 15, 1230, 35, 66, 102, 40, 60, 510, 75, 228, 51, 96, 33, 24, 10, 30, 75,
      50, 3, 30, 4, 396, 63, 12, 18, 606, 6, 18, 36, 12, 66, 264, 3, 30, 42, 20, 120, 60, 2,
      12, 54, 4, 18, 90] rfl (by decide +kernel)

private theorem block17646 : Covered 17646 17694 :=
  fromList 17646 17694
    [10, 36, 345, 50, 60, 42, 5, 84, 18, 4, 57, 66, 1, 42, 129, 10, 51, 90, 15, 18, 30, 14,
      21, 270, 21, 78, 6, 16, 135, 30, 7, 114, 24, 10, 27, 150, 1, 114, 12, 32, 18, 6, 9, 132,
      198, 100, 45, 216] rfl (by decide +kernel)

private theorem block17694 : Covered 17694 17742 :=
  fromList 17694 17742
    [5, 534, 3, 24, 6, 120, 22, 78, 96, 6, 105, 96, 22, 120, 15, 40, 27, 360, 19, 6, 15, 34,
      3, 120, 5, 30, 6, 8, 261, 54, 2, 192, 162, 14, 24, 222, 4, 108, 60, 140, 90, 462, 22,
      114, 66, 12, 75, 78] rfl (by decide +kernel)

private theorem block17742 : Covered 17742 17790 :=
  fromList 17742 17790
    [6, 54, 3, 4, 255, 114, 1, 60, 54, 30, 69, 114, 2, 18, 3, 6, 54, 210, 3, 12, 69, 64, 48,
      30, 2, 30, 54, 60, 6, 330, 21, 24, 12, 20, 27, 6, 14, 222, 12, 28, 36, 60, 10, 36, 63,
      16, 9, 342] rfl (by decide +kernel)

private theorem block17790 : Covered 17790 17838 :=
  fromList 17790 17838
    [1, 18, 6, 56, 18, 24, 2, 6, 141, 30, 45, 12, 16, 120, 87, 46, 72, 816, 29, 18, 6, 48,
      60, 156, 5, 54, 42, 14, 45, 90, 15, 30, 30, 44, 75, 60, 7, 6, 30, 12, 18, 48, 4, 24, 12,
      4, 12, 126] rfl (by decide +kernel)

private theorem block17838 : Covered 17838 17886 :=
  fromList 17838 17886
    [1, 60, 21, 20, 21, 84, 7, 6, 273, 4, 15, 108, 3, 12, 51, 4, 267, 198, 10, 24, 21, 8, 15,
      42, 20, 180, 3, 2, 48, 24, 4, 48, 3, 32, 54, 30, 7, 84, 30, 26, 111, 18, 12, 228, 39,
      20, 102, 102] rfl (by decide +kernel)

private theorem block17886 : Covered 17886 17934 :=
  fromList 17886 17934
    [18, 294, 186, 8, 57, 18, 40, 144, 75, 18, 42, 126, 16, 12, 21, 2, 15, 276, 5, 54, 3, 46,
      69, 192, 1, 78, 24, 36, 33, 84, 50, 24, 6, 2, 69, 42, 1, 66, 18, 14, 315, 60, 4, 132,
      21, 150, 75, 96] rfl (by decide +kernel)

private theorem block17934 : Covered 17934 17982 :=
  fromList 17934 17982
    [5, 30, 15, 90, 24, 42, 9, 132, 66, 14, 27, 42, 8, 144, 15, 2, 90, 102, 4, 6, 165, 12,
      45, 30, 1, 48, 9, 220, 15, 96, 5, 18, 3, 34, 21, 18, 4, 78, 36, 6, 12, 66, 13, 24, 99,
      8, 39, 210] rfl (by decide +kernel)

private theorem block17982 : Covered 17982 18030 :=
  fromList 17982 18030
    [10, 144, 63, 8, 90, 90, 1, 18, 27, 102, 51, 24, 13, 42, 93, 36, 135, 78, 10, 48, 6, 54,
      3, 168, 2, 90, 39, 8, 42, 582, 25, 30, 27, 60, 15, 30, 6, 72, 51, 8, 105, 30, 10, 18,
      30, 44, 60, 120] rfl (by decide +kernel)

private theorem block18030 : Covered 18030 18078 :=
  fromList 18030 18078
    [36, 12, 6, 16, 132, 132, 32, 300, 51, 20, 24, 372, 1, 60, 33, 18, 12, 54, 1, 480, 36, 8,
      39, 54, 2, 48, 63, 4, 141, 168, 1, 492, 75, 4, 78, 12, 18, 216, 81, 22, 24, 120, 75, 54,
      102, 10, 222, 6] rfl (by decide +kernel)

private theorem block18078 : Covered 18078 18126 :=
  fromList 18078 18126
    [49, 180, 21, 270, 21, 6, 32, 42, 78, 44, 24, 252, 69, 150, 69, 54, 18, 48, 17, 114, 120,
      18, 12, 192, 26, 66, 90, 18, 63, 174, 9, 12, 21, 8, 144, 414, 12, 96, 108, 4, 6, 18, 1,
      48, 30, 56, 147, 42] rfl (by decide +kernel)

private theorem block18126 : Covered 18126 18174 :=
  fromList 18126 18174
    [8, 204, 36, 40, 9, 222, 1, 510, 3, 28, 33, 36, 80, 138, 3, 18, 36, 150, 25, 18, 15, 6,
      84, 198, 10, 102, 24, 20, 87, 126, 33, 66, 6, 12, 6, 498, 4, 54, 75, 12, 3, 204, 4, 342,
      48, 2, 54, 114] rfl (by decide +kernel)

private theorem block18174 : Covered 18174 18222 :=
  fromList 18174 18222
    [7, 186, 273, 50, 21, 132, 3, 78, 84, 64, 15, 30, 43, 54, 84, 8, 6, 162, 35, 30, 3, 6,
      45, 24, 16, 18, 6, 10, 105, 120, 15, 12, 192, 26, 30, 78, 3, 18, 54, 10, 18, 18, 5, 84,
      15, 12, 9, 162] rfl (by decide +kernel)

private theorem block18222 : Covered 18222 18270 :=
  fromList 18222 18270
    [21, 156, 78, 46, 132, 270, 5, 252, 33, 92, 21, 120, 2, 60, 117, 114, 69, 300, 7, 102, 6,
      170, 72, 6, 8, 240, 9, 12, 9, 42, 1, 6, 48, 16, 78, 1290, 21, 48, 15, 268, 54, 60, 2,
      48, 18, 196, 75, 108] rfl (by decide +kernel)

private theorem block18270 : Covered 18270 18318 :=
  fromList 18270 18318
    [6, 252, 9, 74, 27, 42, 12, 6, 21, 22, 15, 60, 20, 306, 12, 38, 72, 234, 1, 48, 39, 110,
      24, 36, 27, 480, 162, 46, 21, 270, 21, 42, 36, 26, 12, 6, 3, 6, 6, 10, 51, 198, 1, 186,
      15, 8, 48, 30] rfl (by decide +kernel)

private theorem block18318 : Covered 18318 18366 :=
  fromList 18318 18366
    [11, 258, 39, 22, 15, 120, 62, 30, 45, 14, 114, 192, 10, 510, 39, 50, 33, 12, 17, 186,
      195, 40, 21, 198, 15, 36, 15, 56, 18, 150, 11, 30, 3, 10, 21, 180, 27, 84, 27, 10, 39,
      252, 7, 90, 30, 20, 15, 162] rfl (by decide +kernel)

private theorem block18366 : Covered 18366 18414 :=
  fromList 18366 18414
    [15, 24, 9, 18, 54, 132, 15, 126, 93, 16, 12, 54, 20, 18, 48, 18, 39, 24, 47, 90, 78, 6,
      60, 60, 2, 30, 81, 14, 33, 102, 2, 30, 84, 50, 63, 30, 4, 30, 357, 12, 3, 570, 14, 138,
      21, 12, 9, 6] rfl (by decide +kernel)

private theorem block18414 : Covered 18414 18462 :=
  fromList 18414 18462
    [35, 36, 168, 6, 24, 120, 4, 18, 111, 66, 33, 30, 7, 330, 6, 22, 117, 12, 11, 36, 57, 36,
      27, 24, 21, 912, 33, 22, 39, 126, 3, 18, 3, 84, 174, 48, 2, 12, 15, 30, 27, 6, 63, 156,
      75, 8, 24, 42] rfl (by decide +kernel)

private theorem block18462 : Covered 18462 18510 :=
  fromList 18462 18510
    [4, 36, 30, 2, 57, 450, 26, 78, 6, 48, 21, 84, 52, 54, 18, 34, 9, 42, 3, 480, 54, 10, 15,
      120, 7, 6, 30, 68, 24, 48, 5, 30, 90, 24, 12, 66, 20, 12, 24, 70, 51, 126, 7, 6, 27, 10,
      54, 12] rfl (by decide +kernel)

private theorem block18510 : Covered 18510 18558 :=
  fromList 18510 18558
    [2, 78, 24, 100, 30, 18, 25, 156, 36, 8, 6, 390, 1, 564, 63, 4, 15, 126, 5, 12, 54, 70,
      21, 24, 5, 66, 27, 10, 6, 48, 1, 162, 189, 24, 3, 6, 45, 84, 156, 28, 78, 348, 16, 174,
      3, 22, 42, 84] rfl (by decide +kernel)

private theorem block18558 : Covered 18558 18606 :=
  fromList 18558 18606
    [5, 132, 87, 42, 30, 576, 23, 96, 12, 20, 24, 90, 12, 42, 84, 26, 15, 270, 23, 144, 171,
      18, 57, 48, 6, 90, 12, 14, 18, 210, 34, 108, 9, 28, 15, 60, 15, 276, 78, 20, 39, 102, 2,
      348, 69, 4, 42, 18] rfl (by decide +kernel)

private theorem block18606 : Covered 18606 18654 :=
  fromList 18606 18654
    [3, 264, 15, 98, 87, 90, 19, 66, 63, 58, 27, 606, 30, 42, 12, 98, 6, 90, 7, 84, 33, 4,
      54, 12, 6, 132, 15, 14, 3, 30, 57, 300, 6, 8, 12, 108, 9, 174, 3, 6, 48, 420, 5, 42, 27,
      28, 21, 90] rfl (by decide +kernel)

private theorem block18654 : Covered 18654 18702 :=
  fromList 18654 18702
    [2, 66, 18, 44, 24, 228, 7, 150, 96, 150, 27, 36, 17, 96, 189, 2, 39, 42, 21, 36, 42, 16,
      48, 570, 6, 18, 3, 2, 159, 30, 23, 54, 27, 10, 30, 780, 4, 150, 69, 20, 15, 348, 5, 36,
      30, 28, 3, 48] rfl (by decide +kernel)

private theorem block18702 : Covered 18702 18750 :=
  fromList 18702 18750
    [20, 24, 33, 26, 15, 606, 6, 42, 75, 38, 171, 36, 8, 6, 147, 16, 15, 72, 33, 192, 66, 6,
      87, 102, 23, 6, 84, 22, 27, 42, 20, 240, 30, 80, 3, 54, 39, 120, 21, 100, 21, 246, 13,
      30, 3, 10, 105, 78] rfl (by decide +kernel)

private theorem block18750 : Covered 18750 18798 :=
  fromList 18750 18798
    [7, 198, 126, 4, 180, 54, 3, 36, 69, 38, 45, 168, 5, 186, 42, 26, 33, 6, 30, 78, 15, 48,
      15, 276, 2, 24, 48, 90, 36, 12, 19, 12, 291, 40, 132, 24, 2, 96, 66, 70, 63, 300, 4, 6,
      12, 2, 93, 264] rfl (by decide +kernel)

private theorem block18798 : Covered 18798 18846 :=
  fromList 18798 18846
    [29, 192, 96, 12, 9, 54, 55, 36, 15, 50, 21, 30, 11, 72, 36, 60, 12, 12, 7, 66, 99, 22,
      6, 90, 5, 114, 60, 42, 3, 120, 34, 42, 21, 38, 54, 66, 3, 78, 213, 6, 84, 90, 6, 18, 30,
      16, 3, 186] rfl (by decide +kernel)

private theorem block18846 : Covered 18846 18894 :=
  fromList 18846 18894
    [2, 6, 39, 22, 12, 138, 25, 84, 63, 24, 33, 60, 6, 30, 6, 62, 6, 30, 7, 12, 3, 14, 90,
      60, 5, 12, 210, 44, 63, 18, 8, 744, 54, 12, 18, 30, 36, 90, 78, 4, 57, 180, 5, 78, 63,
      2, 150, 6] rfl (by decide +kernel)

private theorem block18894 : Covered 18894 18942 :=
  fromList 18894 18942
    [10, 72, 18, 6, 69, 522, 9, 42, 54, 36, 3, 42, 2, 54, 39, 68, 66, 132, 1, 54, 18, 10, 42,
      60, 1, 90, 102, 18, 30, 6, 15, 78, 12, 4, 9, 210, 5, 42, 60, 54, 408, 48, 3, 6, 39, 10,
      36, 18] rfl (by decide +kernel)

private theorem block18942 : Covered 18942 18990 :=
  fromList 18942 18990
    [15, 96, 15, 34, 78, 114, 14, 72, 45, 8, 24, 6, 28, 24, 12, 24, 21, 210, 6, 12, 45, 6, 3,
      126, 7, 336, 75, 12, 3, 12, 16, 66, 3, 20, 108, 510, 16, 210, 111, 8, 15, 306, 20, 192,
      30, 104, 45, 132] rfl (by decide +kernel)

private theorem block18990 : Covered 18990 19038 :=
  fromList 18990 19038
    [5, 30, 60, 50, 258, 36, 2, 186, 75, 40, 27, 48, 14, 294, 18, 8, 45, 6, 15, 168, 69, 72,
      39, 30, 30, 78, 45, 26, 9, 18, 4, 90, 36, 20, 63, 12, 13, 24, 9, 38, 81, 42, 14, 6, 60,
      12, 60, 204] rfl (by decide +kernel)

private theorem block19038 : Covered 19038 19086 :=
  fromList 19038 19086
    [5, 282, 27, 30, 15, 120, 20, 120, 165, 70, 24, 90, 7, 192, 9, 16, 33, 138, 15, 84, 36,
      152, 9, 12, 26, 36, 3, 4, 153, 24, 19, 60, 57, 10, 45, 330, 3, 102, 12, 34, 84, 150, 1,
      648, 21, 44, 30, 18] rfl (by decide +kernel)

private theorem block19086 : Covered 19086 19134 :=
  fromList 19086 19134
    [13, 156, 156, 10, 3, 78, 4, 90, 42, 28, 30, 84, 30, 78, 6, 82, 66, 66, 12, 48, 15, 6,
      90, 108, 3, 570, 51, 60, 318, 6, 3, 30, 45, 2, 81, 78, 65, 474, 45, 10, 195, 234, 35,
      12, 9, 52, 21, 6] rfl (by decide +kernel)

private theorem block19134 : Covered 19134 19182 :=
  fromList 19134 19182
    [8, 126, 72, 16, 66, 72, 1, 420, 120, 34, 33, 72, 10, 264, 120, 18, 57, 60, 15, 396, 12,
      20, 162, 54, 5, 72, 9, 20, 69, 36, 2, 12, 57, 10, 21, 42, 6, 30, 156, 54, 123, 30, 3,
      90, 15, 30, 33, 30] rfl (by decide +kernel)

private theorem block19182 : Covered 19182 19230 :=
  fromList 19182 19230
    [1, 66, 435, 44, 3, 186, 21, 120, 15, 90, 6, 84, 27, 12, 33, 14, 60, 12, 7, 30, 21, 14,
      363, 48, 33, 60, 45, 38, 48, 102, 1, 216, 45, 20, 18, 6, 4, 48, 6, 38, 84, 54, 2, 78,
      42, 6, 39, 378] rfl (by decide +kernel)

private theorem block19230 : Covered 19230 19278 :=
  fromList 19230 19278
    [2, 12, 186, 36, 72, 42, 5, 24, 51, 8, 63, 78, 11, 60, 18, 6, 150, 60, 36, 138, 12, 30,
      195, 330, 17, 138, 117, 20, 66, 12, 8, 48, 9, 10, 3, 60, 5, 6, 15, 58, 9, 102, 19, 36,
      15, 76, 15, 30] rfl (by decide +kernel)

private theorem block19278 : Covered 19278 19326 :=
  fromList 19278 19326
    [15, 12, 30, 18, 84, 54, 2, 18, 12, 20, 21, 60, 12, 138, 36, 24, 30, 6, 25, 6, 75, 48, 3,
      12, 20, 144, 93, 2, 57, 144, 16, 18, 6, 22, 51, 6, 47, 168, 120, 4, 21, 30, 12, 192, 6,
      230, 105, 42] rfl (by decide +kernel)

private theorem block19326 : Covered 19326 19374 :=
  fromList 19326 19374
    [2, 126, 75, 62, 6, 18, 16, 66, 60, 2, 15, 60, 10, 48, 12, 28, 9, 84, 17, 24, 30, 54, 66,
      12, 6, 120, 69, 54, 45, 114, 2, 36, 36, 8, 21, 312, 9, 30, 27, 6, 27, 456, 60, 30, 3,
      22, 195, 24] rfl (by decide +kernel)

private theorem block19374 : Covered 19374 19422 :=
  fromList 19374 19422
    [2, 210, 78, 14, 15, 252, 1, 48, 24, 16, 3, 30, 10, 696, 84, 122, 3, 30, 35, 84, 27, 68,
      12, 114, 14, 78, 66, 52, 90, 60, 28, 72, 78, 10, 165, 162, 3, 18, 45, 90, 102, 252, 7,
      30, 9, 98, 93, 48] rfl (by decide +kernel)

private theorem block19422 : Covered 19422 19470 :=
  fromList 19422 19470
    [1, 6, 30, 26, 165, 390, 1, 168, 12, 110, 60, 270, 5, 18, 57, 64, 66, 30, 33, 222, 45,
      14, 12, 42, 15, 270, 6, 22, 36, 132, 9, 84, 30, 68, 3, 480, 50, 42, 15, 2, 21, 126, 3,
      6, 75, 14, 75, 222] rfl (by decide +kernel)

private theorem block19470 : Covered 19470 19518 :=
  fromList 19470 19518
    [1, 270, 15, 16, 12, 138, 5, 60, 24, 68, 3, 78, 16, 174, 3, 18, 180, 150, 6, 168, 12, 28,
      69, 30, 33, 12, 60, 34, 15, 18, 5, 150, 66, 26, 72, 144, 25, 6, 180, 30, 21, 222, 34,
      60, 15, 74, 12, 126] rfl (by decide +kernel)

private theorem block19518 : Covered 19518 19566 :=
  fromList 19518 19566
    [40, 18, 18, 2, 390, 96, 17, 210, 105, 46, 30, 318, 5, 168, 6, 34, 3, 48, 7, 24, 81, 58,
      6, 330, 1, 870, 12, 12, 105, 234, 4, 12, 30, 20, 51, 114, 10, 6, 132, 24, 9, 42, 13,
      102, 6, 50, 30, 48] rfl (by decide +kernel)

private theorem block19566 : Covered 19566 19614 :=
  fromList 19566 19614
    [30, 264, 36, 80, 42, 108, 5, 66, 72, 38, 18, 210, 40, 18, 12, 2, 216, 6, 7, 30, 27, 24,
      36, 420, 6, 42, 9, 10, 102, 90, 3, 36, 120, 30, 15, 18, 5, 6, 120, 20, 18, 384, 11, 12,
      42, 130, 6, 474] rfl (by decide +kernel)

private theorem block19614 : Covered 19614 19662 :=
  fromList 19614 19662
    [2, 42, 198, 6, 111, 30, 2, 72, 9, 124, 57, 312, 78, 60, 21, 52, 54, 552, 31, 84, 60, 4,
      3, 30, 20, 210, 6, 52, 9, 30, 42, 60, 18, 6, 54, 12, 10, 12, 69, 24, 138, 24, 27, 60, 9,
      8, 90, 258] rfl (by decide +kernel)

private theorem block19662 : Covered 19662 19710 :=
  fromList 19662 19710
    [21, 6, 123, 6, 15, 204, 9, 18, 3, 2, 15, 150, 3, 42, 42, 10, 201, 78, 13, 18, 69, 24, 3,
      66, 2, 66, 45, 92, 9, 102, 70, 96, 225, 4, 15, 114, 1, 492, 75, 38, 6, 30, 47, 78, 87,
      34, 6, 342] rfl (by decide +kernel)

private theorem block19710 : Covered 19710 19758 :=
  fromList 19710 19758
    [14, 150, 84, 16, 42, 36, 10, 84, 51, 48, 30, 162, 4, 24, 42, 12, 27, 144, 5, 192, 15,
      12, 51, 84, 10, 6, 3, 10, 90, 12, 3, 12, 9, 56, 105, 114, 5, 24, 21, 40, 15, 18, 1, 60,
      18, 2, 12, 66] rfl (by decide +kernel)

private theorem block19758 : Covered 19758 19806 :=
  fromList 19758 19806
    [11, 138, 9, 32, 366, 174, 115, 84, 57, 250, 81, 312, 6, 372, 15, 14, 33, 42, 18, 96,
      144, 8, 21, 198, 5, 276, 48, 50, 3, 54, 4, 60, 51, 22, 39, 144, 15, 60, 42, 10, 15, 60,
      6, 138, 129, 24, 108, 384] rfl (by decide +kernel)

private theorem block19806 : Covered 19806 19854 :=
  fromList 19806 19854
    [3, 24, 99, 18, 81, 102, 40, 276, 3, 20, 33, 6, 16, 30, 24, 92, 180, 24, 3, 30, 48, 14,
      21, 132, 25, 12, 9, 124, 147, 24, 13, 24, 30, 102, 9, 90, 1, 504, 72, 8, 30, 306, 6, 18,
      6, 28, 45, 450] rfl (by decide +kernel)

private theorem block19854 : Covered 19854 19902 :=
  fromList 19854 19902
    [15, 6, 90, 30, 21, 180, 11, 300, 81, 76, 63, 18, 15, 96, 84, 88, 18, 72, 14, 54, 192,
      40, 3, 126, 15, 222, 36, 128, 6, 6, 10, 54, 45, 156, 54, 30, 1, 78, 21, 14, 12, 72, 8,
      84, 24, 8, 72, 90] rfl (by decide +kernel)

private theorem block19902 : Covered 19902 19950 :=
  fromList 19902 19950
    [39, 6, 63, 18, 252, 24, 4, 30, 12, 48, 15, 366, 2, 60, 60, 20, 129, 90, 2, 318, 66, 4,
      33, 6, 18, 126, 24, 32, 30, 180, 50, 234, 537, 30, 12, 780, 19, 18, 60, 20, 51, 6, 5,
      180, 102, 24, 6, 12] rfl (by decide +kernel)

private theorem block19950 : Covered 19950 19998 :=
  fromList 19950 19998
    [6, 252, 51, 4, 120, 30, 18, 90, 39, 8, 66, 18, 1, 84, 90, 16, 48, 120, 11, 132, 102, 18,
      150, 300, 8, 6, 12, 44, 75, 108, 9, 402, 36, 16, 72, 78, 53, 6, 36, 48, 21, 60, 1, 516,
      27, 24, 57, 6] rfl (by decide +kernel)

private theorem block19998 : Covered 19998 20001 :=
  fromList 19998 20001
    [5, 42, 9] rfl (by decide +kernel)

private theorem fullRange : Covered 17262 20001 :=
  (join (join (join (join (join block17262 (join block17310 block17358)) (join (join
    block17406 block17454) (join block17502 block17550))) (join (join block17598 (join
    block17646 block17694)) (join (join block17742 block17790) (join block17838 block17886))))
    (join (join (join block17934 (join block17982 block18030)) (join (join block18078
    block18126) (join block18174 block18222))) (join (join (join block18270 block18318) (join
    block18366 block18414)) (join (join block18462 block18510) (join block18558 block18606)))))
    (join (join (join (join block18654 (join block18702 block18750)) (join (join block18798
    block18846) (join block18894 block18942))) (join (join block18990 (join block19038
    block19086)) (join (join block19134 block19182) (join block19230 block19278)))) (join (join
    (join block19326 (join block19374 block19422)) (join (join block19470 block19518) (join
    block19566 block19614))) (join (join (join block19662 block19710) (join block19758
    block19806)) (join (join block19854 block19902) (join block19950 block19998))))))


private theorem mul_bound {n k : ℕ} (hn : 17261 < n) (hk : 25 * k ^ 2 < 2304 * n) :
    (k : ℝ) < Real.sqrt n * Real.log n := by
  have hn' : (2 : ℝ) ^ 14 ≤ n := by
    norm_num
    exact_mod_cast (by omega : 16384 ≤ n)
  have hl := Real.log_le_log (by positivity) hn'
  rw [Real.log_pow] at hl
  norm_num at hl
  have hlog : (48 : ℝ) / 5 ≤ Real.log n := by
    linarith [Real.log_two_gt_d9]
  have hsq : 25 * (k : ℝ) ^ 2 < 2304 * n := by exact_mod_cast hk
  have hs := Real.sq_sqrt (Nat.cast_nonneg n)
  have hr := Real.sqrt_nonneg (n : ℝ)
  have hlt : (k : ℝ) < Real.sqrt n * (48 / 5) := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ Real.sqrt n * (48 / 5)) h]
  exact hlt.trans_le (mul_le_mul_of_nonneg_left hlog hr)

end A071558Finite

open A071558Finite OMA.S_oeis_a071558

theorem OMA.solution : OMA.R_oeis_a071558_R1.H1 := by
  intro n hn hn'
  obtain ⟨k, hk⟩ := fullRange n (by omega) (by omega)
  obtain ⟨hkpos, hsq, hb, hm, hp⟩ := of_decide_eq_true hk
  have hnle : n ≤ n * k := Nat.le_mul_of_pos_right _ hkpos
  have hw : 1 ≤ k ∧ Nat.Prime (n * k - 1) ∧ Nat.Prime (n * k + 1) :=
    ⟨hkpos, prime_of_test (by omega) (by omega) hm, prime_of_test (by omega) hb hp⟩
  have ha : a n ≤ k := Nat.sInf_le hw
  exact ⟨⟨k, hw⟩, (Nat.cast_le.mpr ha).trans_lt (mul_bound hn hsq)⟩
