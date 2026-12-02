import OMAReductions.R_OeisA2_density_one_R1_H2_R1

/-!
Convert eventual prefix count bounds into a lower bound on the partial density.
The statement comes from reductions/OeisA2.density_one.R1.H2.R1.lean by @Oceanswave.
SPDX-License-Identifier: Apache-2.0
-/

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : 0 < (k : ℝ) := (div_pos zero_lt_one hε).trans hk
  have hscale := (div_lt_iff₀ hε).mp hk
  obtain ⟨B, hB⟩ := h k (Nat.cast_pos.mp hkpos)
  apply Filter.eventually_atTop.mpr
  refine ⟨max B 1, fun b hb ↦ ?_⟩
  have hbpos : 0 < (b : ℝ) := Nat.cast_pos.mpr ((le_max_right B 1).trans hb)
  let s := (Finset.range b).filter (fun n ↦ OeisA2.a n = 1)
  have hcount : (k : ℝ) * b ≤ 2 * (k * (s.card : ℝ) + b) := by
    exact_mod_cast hB b ((le_max_left B 1).trans hb)
  have hs : {n : ℕ | OeisA2.a n = 1} ∩ Set.Iio b = (s : Set ℕ) := by
    ext n
    simp [s, and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hs, Set.ncard_coe_finset,
    Nat.ncard_Iio]
  apply (le_div_iff₀ hbpos).mpr
  apply (mul_le_mul_iff_right₀ hkpos).mp
  nlinarith only [hcount, mul_le_mul_of_nonneg_right hscale.le hbpos.le]
