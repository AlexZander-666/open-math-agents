import OMAReductions.R_oeis_a275235_R1

/-! Finite prime-gap certificate using dyadic logarithmic bounds. -/

private def primeChain (d b a : ℕ) : List ℕ → Prop
  | [] => b ≤ a
  | p :: ps =>
      Nat.Prime p ∧
      p ≤ a + d ∧
      primeChain d b p ps

private theorem primeChain_cover
    (d b : ℕ) (ps : List ℕ) (a : ℕ)
    (h : primeChain d b a ps) :
    ∀ n : ℕ, a ≤ n → n < b →
      ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n + d := by
  induction ps generalizing a with
  | nil =>
    intro n ha hb
    have hba : b ≤ a := h
    omega
  | cons p ps ih =>
    change Nat.Prime p ∧
      p ≤ a + d ∧ primeChain d b p ps at h
    intro n ha hb
    by_cases hnp : n < p
    · have hpd := h.2.1
      exact ⟨p, h.1, hnp, by omega⟩
    · exact ih p h.2.2 n (by omega) hb

private theorem log_two_lower :
    (2 : ℝ) / 3 < Real.log 2 := by
  exact lt_trans (by norm_num) Real.log_two_gt_d9

private theorem dyadic_log_square
    (k n : ℕ) (hk : 0 < k)
    (hn : 2 ^ k ≤ n) :
    ((k : ℝ) * (2 / 3)) ^ 2 <
      Real.log (n : ℝ) ^ 2 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast hk
  have hnR : (2 : ℝ) ^ k ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hlog :=
    Real.log_le_log
      (by positivity : 0 < (2 : ℝ) ^ k) hnR
  rw [Real.log_pow] at hlog
  have hlt :
      (k : ℝ) * (2 / 3) <
        Real.log (n : ℝ) :=
    lt_of_lt_of_le
      (mul_lt_mul_of_pos_left log_two_lower hkR)
      hlog
  have hnonneg :
      0 ≤ (k : ℝ) * (2 / 3) := by
    positivity
  have hsum :
      0 < Real.log (n : ℝ) +
        (k : ℝ) * (2 / 3) := by
    linarith
  have hdiff :
      0 < Real.log (n : ℝ) -
        (k : ℝ) * (2 / 3) :=
    sub_pos.mpr hlt
  have hprod := mul_pos hdiff hsum
  nlinarith only [hprod]

private theorem primeChain_log
    (k d b : ℕ) (ps : List ℕ)
    (hk : 0 < k)
    (hd : (d : ℝ) ≤
      ((k : ℝ) * (2 / 3)) ^ 2)
    (hc : primeChain d b (2 ^ k) ps)
    (n : ℕ) (ha : 2 ^ k ≤ n)
    (hb : n < b) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧
      (p : ℝ) < n + Real.log n ^ 2 := by
  obtain ⟨p, hp, hnp, hpd⟩ :=
    primeChain_cover d b ps (2 ^ k) hc n ha hb
  have hs := dyadic_log_square k n hk ha
  have hpR : (p : ℝ) ≤
      (n : ℝ) + (d : ℝ) := by
    exact_mod_cast hpd
  refine ⟨p, hp, hnp, ?_⟩
  linarith only [hpR, hd, hs]

set_option maxHeartbeats 2000000 in
private theorem chain3 :
    primeChain 4 16 (2 ^ 3)
      [11, 13, 17] := by
  norm_num [primeChain]

set_option maxHeartbeats 2000000 in
private theorem chain4 :
    primeChain 7 32 (2 ^ 4)
      [23, 29, 31, 37] := by
  norm_num [primeChain]

set_option maxHeartbeats 2000000 in
private theorem chain5 :
    primeChain 11 64 (2 ^ 5)
      [43, 53, 61, 71] := by
  norm_num [primeChain]

set_option maxHeartbeats 2000000 in
private theorem chain6 :
    primeChain 16 128 (2 ^ 6)
      [79, 89, 103, 113, 127, 139] := by
  norm_num [primeChain]

set_option maxHeartbeats 2000000 in
private theorem chain7 :
    primeChain 21 256 (2 ^ 7)
      [149, 167, 181, 199, 211,
       229, 241, 257] := by
  norm_num [primeChain]

set_option maxHeartbeats 2000000 in
private theorem chain8 :
    primeChain 28 512 (2 ^ 8)
      [283, 311, 337, 359, 383, 409,
       433, 461, 487, 509, 523] := by
  norm_num [primeChain]

set_option maxHeartbeats 2000000 in
private theorem chain9 :
    primeChain 36 1024 (2 ^ 9)
      [547, 577, 613, 647, 683, 719,
       751, 787, 823, 859, 887, 919,
       953, 983, 1019, 1051] := by
  norm_num [primeChain]

set_option maxHeartbeats 2000000 in
private theorem chain10 :
    primeChain 44 2048 (2 ^ 10)
      [1063, 1103, 1129, 1171, 1213,
       1249, 1291, 1327, 1367, 1409,
       1453, 1493, 1531, 1571, 1613,
       1657, 1699, 1741, 1783, 1823,
       1867, 1907, 1951, 1993, 2029,
       2069] := by
  norm_num [primeChain]

set_option maxHeartbeats 2000000 in
private theorem chain11 :
    primeChain 53 3001 (2 ^ 11)
      [2099, 2143, 2179, 2221, 2273,
       2311, 2357, 2399, 2447, 2477,
       2521, 2557, 2609, 2659, 2711,
       2753, 2803, 2851, 2903, 2953,
       3001] := by
  norm_num [primeChain]

set_option maxHeartbeats 2000000 in
theorem OMA.solution :
    OMA.R_oeis_a275235_R1.H1 := by
  unfold OMA.R_oeis_a275235_R1.H1
  intro n hn hnmax
  by_cases h16 : n < 16
  · exact primeChain_log 3 4 16 _
      (by norm_num) (by norm_num)
      chain3 n (by norm_num <;> omega) h16
  by_cases h32 : n < 32
  · exact primeChain_log 4 7 32 _
      (by norm_num) (by norm_num)
      chain4 n (by norm_num <;> omega) h32
  by_cases h64 : n < 64
  · exact primeChain_log 5 11 64 _
      (by norm_num) (by norm_num)
      chain5 n (by norm_num <;> omega) h64
  by_cases h128 : n < 128
  · exact primeChain_log 6 16 128 _
      (by norm_num) (by norm_num)
      chain6 n (by norm_num <;> omega) h128
  by_cases h256 : n < 256
  · exact primeChain_log 7 21 256 _
      (by norm_num) (by norm_num)
      chain7 n (by norm_num <;> omega) h256
  by_cases h512 : n < 512
  · exact primeChain_log 8 28 512 _
      (by norm_num) (by norm_num)
      chain8 n (by norm_num <;> omega) h512
  by_cases h1024 : n < 1024
  · exact primeChain_log 9 36 1024 _
      (by norm_num) (by norm_num)
      chain9 n (by norm_num <;> omega) h1024
  by_cases h2048 : n < 2048
  · exact primeChain_log 10 44 2048 _
      (by norm_num) (by norm_num)
      chain10 n (by norm_num <;> omega) h2048
  exact primeChain_log 11 53 3001 _
    (by norm_num) (by norm_num)
    chain11 n (by norm_num <;> omega) (by omega)
