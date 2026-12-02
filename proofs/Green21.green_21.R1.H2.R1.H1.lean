import OMAReductions.R_Green21_green_21_R1_H2_R1

/-! The uniform bound extends from mixed signs to all non-Rado tuples. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Green21_green_21_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_Green21_green_21_R1_H2_R1.H1
  rintro ⟨B, hB⟩
  refine ⟨fun k => B k + 1, ?_⟩
  intro k a hk hn
  change Green21.minColours a ≤ B k + 1
  have hs : ∀ I : Finset (Fin k), I.Nonempty →
      ∑ i ∈ I, a i ≠ 0 := by
    intro I hI hz
    exact hn ⟨I, hI, hz⟩
  have hne (i : Fin k) : a i ≠ 0 := by
    simpa using hs {i} (by simp)
  have hu : (Finset.univ : Finset (Fin k)).Nonempty := by
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  by_cases hp : ∃ i : Fin k, 0 < a i
  · by_cases hm : ∃ i : Fin k, a i < 0
    · obtain ⟨col, hcol⟩ := hB k a hk hs hp hm
      have hc : Green21.minColours a ≤ B k := by
        unfold Green21.minColours
        apply Nat.sInf_le
        exact ⟨col, hcol⟩
      exact le_trans hc (Nat.le_succ (B k))
    · have ha (i : Fin k) : 0 < a i := by
        have hnot : ¬ a i < 0 := fun hi => hm ⟨i, hi⟩
        have hz := hne i
        omega
      have hc : Green21.minColours a ≤ 1 := by
        unfold Green21.minColours
        apply Nat.sInf_le
        refine ⟨fun _ => (0 : Fin 1), ?_⟩
        intro x hx _
        have hsum : 0 < ∑ i : Fin k, a i * (x i : ℤ) := by
          apply Finset.sum_pos _ hu
          intro i _
          exact mul_pos (ha i) (by exact_mod_cast hx i)
        exact ne_of_gt hsum
      exact le_trans hc (Nat.succ_le_succ (Nat.zero_le (B k)))
  · have ha (i : Fin k) : a i < 0 := by
      have hnot : ¬ 0 < a i := fun hi => hp ⟨i, hi⟩
      have hz := hne i
      omega
    have hc : Green21.minColours a ≤ 1 := by
      unfold Green21.minColours
      apply Nat.sInf_le
      refine ⟨fun _ => (0 : Fin 1), ?_⟩
      intro x hx _
      have hsum : (∑ i : Fin k, a i * (x i : ℤ)) < 0 := by
        apply Finset.sum_neg _ hu
        intro i _
        exact mul_neg_of_neg_of_pos (ha i)
          (by exact_mod_cast hx i)
      exact ne_of_lt hsum
    exact le_trans hc (Nat.succ_le_succ (Nat.zero_le (B k)))
