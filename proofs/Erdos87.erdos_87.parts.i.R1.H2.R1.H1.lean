import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R1

/-!
Choose an integer denominator so that scaling by its power bounds both Ramsey thresholds.
The statement comes from reductions/Erdos87.erdos_87.parts.i.R1.H2.R1.lean (Apache-2.0).
-/

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1.H1 := by
  intro h ε hε hε₁
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 : ℝ) (1 / ε))
  have hm₁ : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm₂ : 1 < m := by exact_mod_cast hm₁
  have hprod := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hm)
  have hbase : (m : ℝ) * (1 - ε) ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    linarith
  obtain ⟨K, hK⟩ := h m hm₂
  filter_upwards [eventually_ge_atTop K] with k hk V _ G hχ hfree hcard
  have hmpos : 0 < (m : ℝ) ^ k := pow_pos (by linarith) _
  have hscale := pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hε₁.le)) hbase k
  rw [mul_pow] at hscale
  have hbound :
      (m : ℝ) ^ k * ((1 - ε) ^ k * (diagonalRamsey k : ℝ)) ≤
        ((m - 1 : ℕ) : ℝ) ^ k * (diagonalRamsey k : ℝ) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hscale (by positivity)
  have hv := (mul_le_mul_of_nonneg_left hcard hmpos.le).trans hbound
  have hr := hK k hk V G hχ hfree (by exact_mod_cast hv)
  apply (mul_lt_mul_iff_right₀ hmpos).mp
  exact hbound.trans_lt (by exact_mod_cast hr)
