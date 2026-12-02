import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R3

/-! Divisibility and the strict product bound after removing the power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R3.H3 := by
  intro n hn heven hprod
  let x := 2 ^ n.factorization 2
  let m := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
  let s := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn.ne'⟩
  have hsplit : x * m = n :=
    (Finset.mul_prod_erase _ (fun p ↦ p ^ n.factorization p) hmem).trans
      (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have heq : (x + 1) * s = 2 * (x * m) := by
    rw [hsplit, add_comm x 1]
    exact (Finset.mul_prod_erase _ (fun p ↦ 1 + p ^ n.factorization p) hmem).trans hprod
  have hx : 0 < x := pow_pos (by decide : 0 < 2) _
  have hs : 0 < s := Finset.prod_pos fun _ _ ↦ Nat.add_pos_left Nat.one_pos _
  change (x + 1 ∣ n / x) ∧ s < 2 * m
  constructor
  · rw [← hsplit, Nat.mul_div_cancel_left _ hx]
    have hcop : (x + 1).Coprime x := Nat.coprime_self_add_left.mpr (by simp)
    have htwo : 2 ∣ x := dvd_pow_self 2
      (Nat.prime_two.factorization_pos_of_dvd hn.ne' heven).ne'
    apply hcop.dvd_of_dvd_mul_left
    apply (hcop.coprime_dvd_right htwo).dvd_of_dvd_mul_left
    exact ⟨s, heq.symm⟩
  · apply lt_of_not_ge
    intro h
    have hle := Nat.mul_le_mul_left x h
    nlinarith only [hle, heq, hs]
