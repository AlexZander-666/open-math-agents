import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1

-- Source of the construction and tot_mul_sub: reductions/oeis-a014197.R1.H1.R1.H2.R1.lean
-- SPDX-License-Identifier: Apache-2.0

open OMA.R_oeis_a014197_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H2 := by
  intro x hx _ h8 hsq h5 h11
  have h25 : 25 ∣ x := hsq 5 (by decide) h5
  have h100 : 100 ∣ x :=
    (by decide : 100 ∣ Nat.lcm 8 25).trans (Nat.lcm_dvd h8 h25)
  obtain ⟨k, rfl⟩ := h100
  let m := 10 * k
  have hk : 0 < k := Nat.pos_of_ne_zero (fun hz ↦ by simp [hz] at hx)
  have hm : 0 < m := Nat.mul_pos (by decide : 0 < 10) hk
  have hx' : 100 * k = 10 * m := by simp [m, ← Nat.mul_assoc]
  rw [hx'] at h11 ⊢
  have h11m : ¬ 11 ∣ m := fun h ↦ h11 (h.trans (dvd_mul_left m 10))
  have hfac := Nat.primeFactors_mono (dvd_mul_right 10 k) hm.ne'
  refine ⟨11 * m, Nat.mul_pos (by decide) hm, ?_, ?_⟩
  · intro heq
    exact h11 (heq ▸ dvd_mul_right 11 m)
  · rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 11) h11m,
    tot_mul_sub 10 m (by decide) hm.ne' hfac]
