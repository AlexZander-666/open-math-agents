import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2_H2_R1

/-!
A valuation budget for exceptional least odd prime factors.
-/

open scoped BigOperators

private theorem oma1052_prime_mem_prod
    (r : ℕ) (hr : r.Prime) (s : Finset ℕ) :
    (∀ p ∈ s, p.Prime) →
    r ∣ (∏ p ∈ s, p) → r ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _ hd
      simp only [Finset.prod_empty] at hd
      exact (hr.not_dvd_one hd).elim
  | @insert p s hp ih =>
      intro hpr hd
      rw [Finset.prod_insert hp] at hd
      rcases hr.dvd_mul.mp hd with hd | hd
      · have he : r = p :=
          (Nat.prime_dvd_prime_iff_eq hr
            (hpr p (Finset.mem_insert_self p s))).mp hd
        exact Finset.mem_insert.mpr (Or.inl he)
      · apply Finset.mem_insert.mpr
        right
        exact ih
          (fun q hq => hpr q (Finset.mem_insert_of_mem hq)) hd

set_option maxHeartbeats 1000000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2_H2_R1.H1
  intro a c S hc hpr hd

  let P : ℕ := ∏ p ∈ S, (1 + p)
  let Q : ℕ := ∏ p ∈ S, p
  let A := S.filter (fun p => p % 3 = 2)
  let T := S.image (fun p => (ordCompl[2] (1 + p)).minFac)

  change (T.filter (fun q => ¬ (q ∈ S ∧ q % 3 = 1))).card ≤
    c + c.factorization 3 + 5

  have hd' : P ∣ 2 ^ (a + 1) * c * Q := hd

  have hc0 : c ≠ 0 := Nat.ne_of_gt hc

  have hP0 : P ≠ 0 := by
    dsimp [P]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    omega

  have hQ0 : Q ≠ 0 := by
    dsimp [Q]
    exact Finset.prod_ne_zero_iff.mpr
      (fun p hp => (hpr p hp).ne_zero)

  have hpw : (2 ^ (a + 1) : ℕ) ≠ 0 := by
    positivity

  have hR0 : 2 ^ (a + 1) * c * Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero hpw hc0) hQ0

  have hfac :
      P.factorization 3 ≤
        (2 ^ (a + 1) * c * Q).factorization 3 :=
    (Finsupp.le_def.mp
      ((Nat.factorization_le_iff_dvd hP0 hR0).mpr hd')) 3

  have hpw3 :
      (2 ^ (a + 1) : ℕ).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hbad : 3 ∣ (2 : ℕ) :=
      Nat.prime_three.dvd_of_dvd_pow h
    norm_num at hbad

  have hRfac :
      (2 ^ (a + 1) * c * Q).factorization 3 =
        c.factorization 3 + Q.factorization 3 := by
    rw [Nat.factorization_mul (mul_ne_zero hpw hc0) hQ0,
      Nat.factorization_mul hpw hc0]
    simp only [Finsupp.add_apply, hpw3, zero_add]

  have hQfac : Q.factorization 3 ≤ 1 := by
    have hf :
        Q.factorization 3 =
          ∑ p ∈ S, p.factorization 3 := by
      dsimp [Q]
      exact Nat.factorization_prod_apply
        (fun p hp => (hpr p hp).ne_zero)
    rw [hf]
    calc
      (∑ p ∈ S, p.factorization 3) =
          ∑ p ∈ S, (if p = 3 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases he : p = 3
        · subst p
          simp [Nat.prime_three.factorization_self]
        · rw [if_neg he]
          apply Nat.factorization_eq_zero_of_not_dvd
          intro h
          exact he
            ((Nat.prime_dvd_prime_iff_eq
              Nat.prime_three (hpr p hp)).mp h).symm
      _ = (if 3 ∈ S then 1 else 0) :=
        Finset.sum_ite_eq' S 3 (fun _ => 1)
      _ ≤ 1 := by
        split <;> omega

  have hA : A.card ≤ P.factorization 3 := by
    have hf :
        P.factorization 3 =
          ∑ p ∈ S, (1 + p).factorization 3 := by
      dsimp [P]
      apply Nat.factorization_prod_apply
      intro p hp
      omega
    rw [Finset.card_eq_sum_ones, hf]
    calc
      (∑ p ∈ A, (1 : ℕ)) ≤
          ∑ p ∈ A, (1 + p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        have hm : p % 3 = 2 :=
          (Finset.mem_filter.mp hp).2
        have hdiv : 3 ∣ 1 + p := by omega
        exact
          (Nat.prime_three.dvd_iff_one_le_factorization
            (by omega : 1 + p ≠ 0)).mp hdiv
      _ ≤ ∑ p ∈ S, (1 + p).factorization 3 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact (Finset.mem_filter.mp hp).1
        · intro p hp hnp
          exact Nat.zero_le _

  have hAbound : A.card ≤ c.factorization 3 + 1 := by
    omega

  have hsmall : ∀ q ∈ T, q ∉ S → q ≤ c := by
    intro q hq hqS
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hq

    let m : ℕ := ordCompl[2] (1 + p)

    have heq' : m.minFac = q := heq

    by_cases hm : m = 1
    · have hq1 : q = 1 := by
        simpa [hm] using heq'.symm
      omega

    have hqp : q.Prime := by
      rw [← heq']
      exact Nat.minFac_prime hm

    have hqm : q ∣ m := by
      rw [← heq']
      exact Nat.minFac_dvd m

    have hq2 : q ≠ 2 := by
      intro he
      rw [he] at hqm
      exact
        (Nat.not_dvd_ordCompl
          (n := 1 + p) Nat.prime_two
          (by omega)) hqm

    have hshift : q ∣ 1 + p :=
      hqm.trans (Nat.ordCompl_dvd (1 + p) 2)

    have hprod : q ∣ P := by
      dsimp [P]
      exact hshift.trans
        (Finset.dvd_prod_of_mem (fun r : ℕ => 1 + r) hp)

    have htotal : q ∣ 2 ^ (a + 1) * c * Q :=
      hprod.trans hd'

    rcases hqp.dvd_mul.mp htotal with hleft | hright
    · rcases hqp.dvd_mul.mp hleft with hpower | hcore
      · have hbad : q ∣ (2 : ℕ) :=
          hqp.dvd_of_dvd_pow hpower
        exact
          (hq2 ((Nat.prime_dvd_prime_iff_eq
            hqp Nat.prime_two).mp hbad)).elim
      · exact Nat.le_of_dvd hc hcore
    · have hin : q ∈ S :=
        oma1052_prime_mem_prod q hqp S hpr hright
      exact (hqS hin).elim

  have hsubset :
      T.filter (fun q => ¬ (q ∈ S ∧ q % 3 = 1)) ⊆
        Finset.range (c + 1) ∪ insert 3 A := by
    intro q hq
    obtain ⟨ht, hn⟩ := Finset.mem_filter.mp hq

    by_cases hqs : q ∈ S
    · have hr : q % 3 ≠ 1 :=
        fun he => hn ⟨hqs, he⟩
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_insert.mpr
      by_cases hz : q % 3 = 0
      · left
        have hdiv : 3 ∣ q := by omega
        exact
          ((Nat.prime_dvd_prime_iff_eq
            Nat.prime_three (hpr q hqs)).mp hdiv).symm
      · right
        apply Finset.mem_filter.mpr
        exact ⟨hqs, by omega⟩
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_range.mpr
      have hle := hsmall q ht hqs
      omega

  have hcard := Finset.card_le_card hsubset
  have hunion :=
    Finset.card_union_le (Finset.range (c + 1)) (insert 3 A)
  have hinsert := Finset.card_insert_le 3 A

  rw [Finset.card_range] at hunion
  omega
