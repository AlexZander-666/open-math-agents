import OMAReductions.R_OeisA5258_conjecture_R2

/-! A factor-degree bound obtained by reduction modulo a prime. -/

open Polynomial

private theorem oma_factor_positive_degree
    (a b : ℤ[X])
    (hc : a.coeff 0 * b.coeff 0 = 1)
    (ha : ¬ IsUnit a) :
    0 < a.natDegree := by
  by_contra h
  have hd : a.natDegree = 0 := by omega
  have he : a = C (a.coeff 0) := by
    ext k
    cases k with
    | zero =>
      exact (Polynomial.coeff_C_zero).symm
    | succ k =>
      calc
        a.coeff (k + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt
            (show a.natDegree < k + 1 by omega)
        _ = (C (a.coeff 0)).coeff (k + 1) :=
          (Polynomial.coeff_C_succ
            (r := a.coeff 0) (n := k)).symm
  have hu : IsUnit (a.coeff 0) := by
    exact ⟨⟨a.coeff 0, b.coeff 0, hc,
      by simpa only [mul_comm] using hc⟩, rfl⟩
  apply ha
  rw [he]
  exact hu.map (C : ℤ →+* ℤ[X])

private theorem oma_int_rat_degree
    (a : ℤ[X]) (ha : a ≠ 0) :
    (a.map (Int.castRingHom ℚ)).natDegree =
      a.natDegree := by
  apply natDegree_map_of_leadingCoeff_ne_zero
  change (a.leadingCoeff : ℚ) ≠ 0
  exact_mod_cast (leadingCoeff_ne_zero.mpr ha)

set_option maxHeartbeats 1000000 in
theorem OMA.solution :
    OMA.R_OeisA5258_conjecture_R2.H1 := by
  classical
  intro p d f hp hzero hdvd hnot hcoeff hirr
  letI : Fact p.Prime := ⟨hp⟩
  let ρ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)

  have hzmod (a : ℤ) :
      ρ a = 0 ↔ (p : ℤ) ∣ a := by
    exact ZMod.intCast_zmod_eq_zero_iff_dvd a p

  have hprimitive : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    obtain ⟨q, hq⟩ := hr
    have hc : r * q.coeff 0 = 1 := by
      have hh := congrArg
        (fun t : ℤ[X] => t.coeff 0) hq
      simpa only [hzero, coeff_C_mul] using hh.symm
    exact ⟨⟨r, q.coeff 0, hc,
      by simpa only [mul_comm] using hc⟩, rfl⟩

  have hfunit : ¬ IsUnit f := by
    intro hu
    have hd := natDegree_eq_zero_of_isUnit hu
    have hl : f.leadingCoeff = 1 := by
      simpa only [leadingCoeff, hd] using hzero
    have hz := (hzmod f.leadingCoeff).2 hdvd
    rw [hl, map_one] at hz
    exact one_ne_zero hz

  have hf_nonirr : ¬ Irreducible f := by
    intro hi
    apply hirr
    exact
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
        hprimitive).mp hi

  have hfactor :
      ∃ a b : ℤ[X],
        f = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra hn
    apply hf_nonirr
    refine ⟨hfunit, ?_⟩
    intro a b hab
    by_cases ha : IsUnit a
    · exact Or.inl ha
    · right
      by_contra hb
      exact hn ⟨a, b, hab, ha, hb⟩

  obtain ⟨a, b, hab, hna, hnb⟩ := hfactor

  have hc : a.coeff 0 * b.coeff 0 = 1 := by
    simpa only [hab, Polynomial.mul_coeff_zero]
      using hzero

  have hap : 0 < a.natDegree :=
    oma_factor_positive_degree a b hc hna

  have hbp : 0 < b.natDegree :=
    oma_factor_positive_degree b a
      (by simpa only [mul_comm] using hc) hnb

  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at hap

  have hb0 : b ≠ 0 := by
    intro h
    simp [h] at hbp

  have hcm :
      (a.map ρ).coeff 0 * (b.map ρ).coeff 0 = 1 := by
    simpa only [coeff_map, map_mul, map_one]
      using congrArg ρ hc

  have ham : a.map ρ ≠ 0 := by
    intro h
    simp [h] at hcm

  have hbm : b.map ρ ≠ 0 := by
    intro h
    simp [h] at hcm

  have hsurvive :
      ρ a.leadingCoeff ≠ 0 ∨
      ρ b.leadingCoeff ≠ 0 := by
    by_cases ha : ρ a.leadingCoeff = 0
    · right
      intro hb
      obtain ⟨u, hu⟩ := (hzmod a.leadingCoeff).mp ha
      obtain ⟨v, hv⟩ := (hzmod b.leadingCoeff).mp hb
      apply hnot
      refine ⟨u * v, ?_⟩
      rw [hab, leadingCoeff_mul, hu, hv]
      ring
    · exact Or.inl ha

  have hred : (f.map ρ).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_map]
    exact (hzmod (f.coeff k)).mpr (hcoeff k hk)

  have hsum :
      (f.map ρ).natDegree =
        (a.map ρ).natDegree + (b.map ρ).natDegree := by
    rw [hab, Polynomial.map_mul, natDegree_mul ham hbm]

  have hqa :
      (a.map (Int.castRingHom ℚ)).natDegree =
        a.natDegree :=
    oma_int_rat_degree a ha0

  have hqb :
      (b.map (Int.castRingHom ℚ)).natDegree =
        b.natDegree :=
    oma_int_rat_degree b hb0

  have hqprod :
      f.map (Int.castRingHom ℚ) =
        a.map (Int.castRingHom ℚ) *
          b.map (Int.castRingHom ℚ) := by
    rw [hab, Polynomial.map_mul]

  rcases hsurvive with hsa | hsb
  · have hdeg :
        (a.map ρ).natDegree = a.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero ρ hsa
    refine ⟨a.map (Int.castRingHom ℚ),
      ⟨b.map (Int.castRingHom ℚ), hqprod⟩, ?_, ?_⟩
    · omega
    · omega
  · have hdeg :
        (b.map ρ).natDegree = b.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero ρ hsb
    refine ⟨b.map (Int.castRingHom ℚ),
      ⟨a.map (Int.castRingHom ℚ), ?_⟩, ?_, ?_⟩
    · simpa only [mul_comm] using hqprod
    · omega
    · omega
