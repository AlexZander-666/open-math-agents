import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1

private lemma product_bound (e : ℕ → ℕ) (S : Finset ℕ) :
    ∀ m : ℕ, 2 ≤ m → (∀ p ∈ S, m ≤ p ∧ 2 ≤ e p) →
      (∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p)) ≤ (m : ℚ) / ((m : ℚ) - 1) := by
  induction S using Finset.induction_on_min with
  | empty =>
      intro m hm _
      have hmQ : (2 : ℚ) ≤ m := by exact_mod_cast hm
      simp only [Finset.prod_empty]
      apply (le_div_iff₀ (by linarith : (0 : ℚ) < m - 1)).2
      linarith
  | insert a S hmin ih =>
      intro m hm hS
      have ha := hS a (Finset.mem_insert_self a S)
      have haQ : (2 : ℚ) ≤ a := by exact_mod_cast (hm.trans ha.1)
      have hmQ : (2 : ℚ) ≤ m := by exact_mod_cast hm
      have hma : (m : ℚ) ≤ a := by exact_mod_cast ha.1
      have ha0 : (0 : ℚ) < a := by linarith
      have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by linarith
      have hpow : (a : ℚ) ^ 2 ≤ (a : ℚ) ^ e a :=
        pow_le_pow_right₀ (by linarith) ha.2
      have hfac : 1 + 1 / (a : ℚ) ^ e a ≤ 1 + 1 / (a : ℚ) ^ 2 := by
        exact add_le_add (le_refl (1 : ℚ))
          (one_div_le_one_div_of_le (sq_pos_of_pos ha0) hpow)
      have hi := ih (a + 1) (by omega) (by
        intro p hp
        exact ⟨by have := hmin p hp; omega, (hS p (Finset.mem_insert_of_mem hp)).2⟩)
      have hnmem : a ∉ S := by
        intro haS
        exact (lt_irrefl a) (hmin a haS)
      rw [Finset.prod_insert hnmem]
      have hrat : (((a + 1 : ℕ) : ℚ) / (((a + 1 : ℕ) : ℚ) - 1)) =
          ((a : ℚ) + 1) / a := by push_cast; ring
      rw [hrat] at hi
      calc
        (1 + 1 / (a : ℚ) ^ e a) * ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p)
            ≤ (1 + 1 / (a : ℚ) ^ 2) * (((a : ℚ) + 1) / a) :=
          mul_le_mul hfac hi
            (Finset.prod_nonneg (fun p _ => by positivity)) (by positivity)
        _ ≤ (a : ℚ) / ((a : ℚ) - 1) := by
          apply (le_div_iff₀ ha1).2
          field_simp
          nlinarith
        _ ≤ (m : ℚ) / ((m : ℚ) - 1) := by
          apply (div_le_div_iff₀ ha1 (by linarith : (0 : ℚ) < m - 1)).2
          nlinarith


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1.H1 := by
  intro S e h
  convert product_bound e S 5 (by norm_num) h using 1 <;> norm_num
