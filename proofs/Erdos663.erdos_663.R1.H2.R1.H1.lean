import OMAReductions.R_Erdos663_erdos_663_R1_H2_R1

/-!
Proof of the logarithmic reformulation from the exponential bound.
-/

theorem OMA.solution : OMA.R_Erdos663_erdos_663_R1_H2_R1.H1 := by
  intro h
  intro k hk m hm
  obtain ⟨N, hN⟩ := h k hk m hm
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨q, hq, havoid, hexp⟩ := hN n hn
  refine ⟨q, hq, havoid, ?_⟩
  have hlog :
      Real.log (Real.exp ((m * q : ℕ) : ℝ)) <
        Real.log ((n : ℝ) ^ (m + 1)) :=
    Real.log_lt_log (Real.exp_pos _) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  have hmul :
      (m : ℝ) * (q : ℝ) <
        ((m : ℝ) + 1) * Real.log (n : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hlog
  have hmR : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hcoeff :
      (m : ℝ) * ((1 + 1 / (m : ℝ)) * Real.log (n : ℝ)) =
        ((m : ℝ) + 1) * Real.log (n : ℝ) := by
    field_simp [ne_of_gt hmR]
    <;> ring
  have hmul' :
      (m : ℝ) * (q : ℝ) <
        (m : ℝ) * ((1 + 1 / (m : ℝ)) * Real.log (n : ℝ)) := by
    calc
      (m : ℝ) * (q : ℝ) <
          ((m : ℝ) + 1) * Real.log (n : ℝ) := hmul
      _ = (m : ℝ) * ((1 + 1 / (m : ℝ)) * Real.log (n : ℝ)) :=
        hcoeff.symm
  by_contra hq'
  have hq'' :
      (1 + 1 / (m : ℝ)) * Real.log (n : ℝ) ≤ (q : ℝ) :=
    le_of_not_gt hq'
  have hle :
      (m : ℝ) * ((1 + 1 / (m : ℝ)) * Real.log (n : ℝ)) ≤
        (m : ℝ) * (q : ℝ) :=
    mul_le_mul_of_nonneg_left hq'' (le_of_lt hmR)
  exact (lt_irrefl ((m : ℝ) * (q : ℝ)))
    (lt_of_lt_of_le hmul' hle)
