import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1

/-!
Copyright 2026. Licensed under the Apache License, Version 2.0.

The dyadic logarithm bounds the natural logarithm. Choosing `k > 1 / ε`
and taking square roots of the discrete budget proves the claim.
-/

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := (one_div_pos.mpr hε).trans hk
  have hek : 1 ≤ ε * (k : ℝ) := by
    have := (div_lt_iff₀ hε).mp hk
    linarith
  refine ⟨k, Nat.cast_pos.mp hkpos, ?_⟩
  intro n d hn hbudget
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hnreal
  have hlog : Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    have hpow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have hlt := Real.log_lt_log (lt_trans zero_lt_one hnreal) hpow
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlt
    have htwo : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hL : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by positivity
    calc
      Real.log (n : ℝ) ≤ ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := hlt.le
      _ ≤ ((Nat.log 2 n : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left htwo hL
      _ = (Nat.log 2 n : ℝ) + 1 := mul_one _
  have hb : ((k : ℝ) * d) ^ 2 * ((Nat.log 2 n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast hbudget
  have hsq : ((k : ℝ) * d * (Real.log (n : ℝ)).sqrt) ^ 2 ≤ (n : ℝ) ^ 2 := by
    calc
      ((k : ℝ) * d * (Real.log (n : ℝ)).sqrt) ^ 2
          = ((k : ℝ) * d) ^ 2 * Real.log (n : ℝ) := by
            rw [mul_pow, Real.sq_sqrt hlogpos.le]
      _ ≤ ((k : ℝ) * d) ^ 2 * ((Nat.log 2 n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
      _ ≤ (n : ℝ) ^ 2 := hb
  have hbound : (k : ℝ) * d * (Real.log (n : ℝ)).sqrt ≤ n :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hlogpos)).mpr
  calc
    (d : ℝ) * (Real.log (n : ℝ)).sqrt
        ≤ (ε * k) * ((d : ℝ) * (Real.log (n : ℝ)).sqrt) := by
          exact le_mul_of_one_le_left (by positivity) hek
    _ = ε * ((k : ℝ) * d * (Real.log (n : ℝ)).sqrt) := by ring
    _ ≤ ε * n := mul_le_mul_of_nonneg_left hbound hε.le
