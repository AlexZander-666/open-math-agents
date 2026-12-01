/- SPDX-License-Identifier: Apache-2.0 -/
import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R1_H2_R1.H1 := by
  intro P hP δ hδ L
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨M, hM, S, hS, hbound⟩ := hP (n + 1) (by omega) L
  refine ⟨M, hM, S, hS, ?_⟩
  have hnpos : 0 < (n : ℝ) + 1 := by positivity
  have hcoeff : ((n : ℝ) + 1) * (1 - δ) ≤ n := by
    have h := (div_lt_iff₀ hnpos).mp hn
    nlinarith
  have hbound' : (n : ℝ)^2 * (M : ℝ) ≤
      (((n : ℝ) + 1) * (S.card : ℝ))^2 := by
    exact_mod_cast hbound
  have hsquare : ((n : ℝ) * Real.sqrt M)^2 ≤
      (((n : ℝ) + 1) * (S.card : ℝ))^2 := by
    calc
      ((n : ℝ) * Real.sqrt M)^2 = (n : ℝ)^2 * (M : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
      _ ≤ _ := hbound'
  have hlinear : (n : ℝ) * Real.sqrt M ≤
      ((n : ℝ) + 1) * (S.card : ℝ) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsquare
  apply (mul_le_mul_iff_right₀ hnpos).mp
  calc
    ((n : ℝ) + 1) * ((1 - δ) * Real.sqrt M) =
        (((n : ℝ) + 1) * (1 - δ)) * Real.sqrt M := by ring
    _ ≤ (n : ℝ) * Real.sqrt M :=
      mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
    _ ≤ ((n : ℝ) + 1) * (S.card : ℝ) := hlinear
