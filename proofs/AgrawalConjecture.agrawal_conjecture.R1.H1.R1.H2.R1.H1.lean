import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1

/-! Normalize the residue window and package the local prime-power witness. -/

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro localObstruction n p hn hc ho hp hlarge hcop hsize hbad
  have hfac : 3 ≤ n.minFac := by
    have htwo := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hne : n.minFac ≠ 2 := fun e ↦ ho.not_two_dvd_nat ((Nat.minFac_eq_two_iff n).mp e)
    omega
  have hn21 : 21 ≤ n :=
    le_trans (Nat.mul_le_mul (show 7 ≤ p + 2 by omega) hfac) hsize
  have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have avoid (d : ℕ) (hd : 1 < d) (hlt : d < p) : ¬ d ∣ p := by
      intro hdvd
      rcases (Nat.dvd_prime hp).mp hdvd with e | e <;> omega
    have h2 := avoid 2 (by decide) (by omega)
    have h3 := avoid 3 (by decide) (by omega)
    have := Nat.mod_add_div p 6
    omega
  have hr0 : n % p ≠ 0 := fun e ↦ hp.coprime_iff_not_dvd.mp hcop.symm (Nat.dvd_of_mod_eq_zero e)
  have hrlt := Nat.mod_lt n hp.pos
  have hdiv := Nat.mod_add_div n p
  have hsub : n - 1 + 1 = n := by omega
  have hprod : n ^ 2 - 1 = (n - 1) * (n + 1) := by
    have hs : 1 ≤ n ^ 2 := by nlinarith
    have := Nat.sub_add_cancel hs
    nlinarith [congrArg (fun a : ℕ ↦ a * (n + 1)) hsub]
  have hr1 : n % p ≠ 1 := by
    intro e
    apply hbad
    rw [hprod]
    apply dvd_mul_of_dvd_left _ _
    exact ⟨n / p, by omega⟩
  have hlast : n % p + 1 ≠ p := by
    intro e
    apply hbad
    rw [hprod]
    apply dvd_mul_of_dvd_right _ _
    exact ⟨n / p + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
  obtain ⟨q, k, hq, hk, hd, hw⟩ :=
    localObstruction n p hn21 hc ho hfac hp hmod6 (by omega) (by omega) hsize
  exact ⟨q ^ k, (isPrimePow_nat_iff _).mpr ⟨q, k, hq, hk, rfl⟩, hd, hw⟩
