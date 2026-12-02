import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

/-!
Finite classification of prime powers and exceptional
orders between two and eleven.
-/

theorem OMA.solution :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n hn hupper
  interval_cases n
  · left
    exact (isPrimePow_nat_iff 2).2
      ⟨2, 1, by norm_num, by norm_num, by norm_num⟩
  · left
    exact (isPrimePow_nat_iff 3).2
      ⟨3, 1, by norm_num, by norm_num, by norm_num⟩
  · left
    exact (isPrimePow_nat_iff 4).2
      ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
  · left
    exact (isPrimePow_nat_iff 5).2
      ⟨5, 1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr (Or.inl rfl)
  · left
    exact (isPrimePow_nat_iff 7).2
      ⟨7, 1, by norm_num, by norm_num, by norm_num⟩
  · left
    exact (isPrimePow_nat_iff 8).2
      ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
  · left
    exact (isPrimePow_nat_iff 9).2
      ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr (Or.inr rfl)
  · left
    exact (isPrimePow_nat_iff 11).2
      ⟨11, 1, by norm_num, by norm_num, by norm_num⟩
