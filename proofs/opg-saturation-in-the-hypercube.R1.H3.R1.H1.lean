import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H3_R1

open OMA.S_opg_saturation_in_the_hypercube

private lemma cast_nat_distance (a b : ℕ) :
    (Nat.dist a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, Nat.cast_sub hab,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right hba, Nat.cast_sub hba,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))]

private lemma normalized_distance (a b i j : ℕ) :
    dist ((a : ℝ) / 2 ^ i) ((b : ℝ) / 2 ^ (i + j)) =
      (Nat.dist (2 ^ j * a) b : ℝ) / 2 ^ (i + j) := by
  rw [Real.dist_eq, cast_nat_distance, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have common_denominator :
      (a : ℝ) / 2 ^ i - (b : ℝ) / 2 ^ (i + j) =
        (2 ^ j * a - b) / 2 ^ (i + j) := by
    rw [pow_add]
    field_simp
  rw [common_denominator, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (i + j))]

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H3_R1.H1 := by
  intro bound seed m hm
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨D, hD⟩ := bound seed m (k + 1) hm (by omega)
  refine ⟨D, ?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have step := hD D (D + j) le_rfl (Nat.le_add_right D j)
  rw [Nat.add_sub_cancel_left] at step
  rw [dist_comm, normalized_distance]
  apply lt_of_le_of_lt _ hk
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul, mul_comm]
  exact_mod_cast step
