import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators

private theorem oma1052_prod_bound (a k : ℕ) (S : Finset ℕ)
    (h : ∀ p ∈ S, a ≤ p ^ k) :
    a ^ S.card ≤ (∏ p ∈ S, p) ^ k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp
  | @insert p T hp ih =>
      rw [Finset.card_insert_of_notMem hp, Finset.prod_insert hp,
        mul_pow, pow_succ']
      exact Nat.mul_le_mul
        (h p (Finset.mem_insert_self p T))
        (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro k d hk hd S hS
  have hA : 1 < (2 : ℕ) ^ d := by
    cases d with
    | zero => omega
    | succ e =>
        rw [pow_succ]
        have he : 0 < (2 : ℕ) ^ e := by positivity
        omega
  have hN : 0 < (2 : ℕ) ^ d - 1 := by omega
  have hdiv : ∀ p ∈ S, p ∣ (2 : ℕ) ^ d - 1 := by
    intro p hp
    have ho := (hS p hp).2.1
    have hpow : (2 : ZMod p) ^ d = 1 := by
      rw [← ho]
      exact pow_orderOf_eq_one _
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (by omega : 1 ≤ (2 : ℕ) ^ d)]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      hpow, sub_self]
  have hsub : S ⊆ ((2 : ℕ) ^ d - 1).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨(hS p hp).1, hdiv p hp, Nat.ne_of_gt hN⟩
  have hprod :
      (∏ p ∈ S, p) ≤ (2 : ℕ) ^ d - 1 := by
    calc
      (∏ p ∈ S, p) ≤
          ∏ p ∈ ((2 : ℕ) ^ d - 1).primeFactors, p := by
        apply Finset.prod_le_prod_of_subset_of_one_le hsub
        · intro p hp
          exact Nat.zero_le p
        · intro p hp _
          exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
      _ ≤ (2 : ℕ) ^ d - 1 :=
        Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd _)
  have hlt : (∏ p ∈ S, p) < (2 : ℕ) ^ d := by
    omega
  have hlow :
      ((2 : ℕ) ^ d) ^ S.card ≤ (∏ p ∈ S, p) ^ k :=
    oma1052_prod_bound ((2 : ℕ) ^ d) k S
      (fun p hp => (hS p hp).2.2.le)
  have hhigh :
      (∏ p ∈ S, p) ^ k < ((2 : ℕ) ^ d) ^ k := by
    first
    | exact Nat.pow_lt_pow_left hlt (Nat.ne_of_gt hk)
    | exact Nat.pow_lt_pow_left hlt hk
    | gcongr
  by_contra hn
  have hcard : k ≤ S.card := by omega
  have hmono :
      ((2 : ℕ) ^ d) ^ k ≤ ((2 : ℕ) ^ d) ^ S.card := by
    first
    | exact Nat.pow_le_pow_right (by omega) hcard
    | gcongr
  exact (not_lt_of_ge (hmono.trans hlow)) hhigh
