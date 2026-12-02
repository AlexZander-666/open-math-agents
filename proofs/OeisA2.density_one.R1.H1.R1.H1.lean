import OMAReductions.R_OeisA2_density_one_R1_H1_R1

/-!
Conversion of the natural number counting inequality
into the eventual real valued upper density bound.
-/

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H1_R1.H1 := by
  unfold OMA.R_OeisA2_density_one_R1_H1_R1.H1
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : 0 < (k : ℝ) :=
    lt_trans (by positivity) hk
  have hk0 : 0 < k := by
    exact_mod_cast hkpos
  have hk1 : 1 ≤ k := by omega
  have he : 1 < (k : ℝ) * ε :=
    (div_lt_iff₀ hε).mp hk
  obtain ⟨B, hB⟩ := h k hk1
  refine Filter.eventually_atTop.2 ⟨max B 1, ?_⟩
  intro b hb
  have hbB : B ≤ b :=
    le_trans (le_max_left B 1) hb
  have hb1 : 1 ≤ b :=
    le_trans (le_max_right B 1) hb
  have hbpos : 0 < (b : ℝ) := by
    exact_mod_cast (show 0 < b by omega)
  let C : Finset ℕ :=
    (Finset.range b).filter (fun n => OeisA2.a n = 1)
  have hc : 2 * k * C.card ≤ (k + 2) * b := by
    simpa only [C] using hB b hbB
  have hcr :
      (2 : ℝ) * (k : ℝ) * (C.card : ℝ) ≤
        ((k : ℝ) + 2) * (b : ℝ) := by
    exact_mod_cast hc
  have hset :
      (C : Set ℕ) =
        {n : ℕ | OeisA2.a n = 1} ∩ Set.Iio b := by
    ext n
    simp [C, and_comm]
  have hk2 : 0 < (2 : ℝ) * (k : ℝ) := by
    positivity
  have hprod :
      0 ≤ ((k : ℝ) * ε - 1) * (b : ℝ) :=
    mul_nonneg (sub_nonneg.mpr (le_of_lt he))
      (le_of_lt hbpos)
  have hm :
      (2 : ℝ) * (k : ℝ) * (C.card : ℝ) ≤
        (2 : ℝ) * (k : ℝ) *
          ((1 / 2 + ε) * (b : ℝ)) := by
    nlinarith only [hcr, hprod]
  have hfinal :
      (C.card : ℝ) ≤
        (1 / 2 + ε) * (b : ℝ) := by
    by_contra! hbad
    have hpositive :
        0 < ((2 : ℝ) * (k : ℝ)) *
          ((C.card : ℝ) -
            (1 / 2 + ε) * (b : ℝ)) :=
      mul_pos hk2 (sub_pos.mpr hbad)
    nlinarith only [hm, hpositive]
  simp only [Set.partialDensity, Set.inter_univ,
    Set.univ_inter, Set.ncard_Iio_nat]
  rw [← hset, Set.ncard_coe_finset]
  exact (div_le_iff₀ hbpos).2 hfinal
