import OMAReductions.R_oeis_a236241_R1

open OMA.S_oeis_a236241

private def witnessK (n : ℕ) : ℕ :=
  ([5, 5, 5, 8, 8, 5, 10, 12, 8, 5, 10, 7, 8, 9, 10,
    5, 12, 5, 3, 4, 10, 6, 3, 4, 10, 6, 12, 6, 3, 4,
    10, 6, 1, 2, 3, 3, 4, 2, 6, 3, 4, 5, 6, 12, 8,
    1, 2, 3, 4, 1, 2, 3, 4, 3, 4, 3, 4, 2, 6, 4,
    8, 1, 2, 1, 6, 3, 6, 3, 4, 1, 6, 3, 4, 3, 4,
    5, 6, 1, 2, 3, 4, 1, 2, 1, 2, 3, 4, 2, 6, 4,
    6, 1, 2, 1, 2, 3, 6, 1, 2, 7, 24, 1, 2, 3, 4,
    5, 6, 4, 8, 6, 10, 1, 2, 1, 2, 3, 4, 7, 6, 9,
    12, 1, 2, 3, 4, 1, 2, 3, 4, 9, 6, 1, 2, 3, 4,
    2, 6, 1, 2, 3, 4] : List ℕ).getD (n - 20) 0

private def witnessM (n : ℕ) : ℕ :=
  Nat.totient (witnessK n) +
    Nat.totient (n - witnessK n) / 8

private def smallM (m : ℕ) : Prop :=
  m = 5 ∨ m = 6 ∨ m = 7 ∨
    m = 8 ∨ m = 12 ∨ m = 13

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem witness_data (n : ℕ)
    (hn : 20 ≤ n) (hn' : n ≤ 160) :
    0 < witnessK n ∧ witnessK n < n ∧
      Nat.totient (n - witnessK n) % 8 = 0 ∧
      (witnessM n = 5 ∨ witnessM n = 6 ∨
       witnessM n = 7 ∨ witnessM n = 8 ∨
       witnessM n = 12 ∨ witnessM n = 13) := by
  interval_cases n <;> decide

private theorem nth_prime_cert (p i : ℕ)
    (hp : Nat.Prime p)
    (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  have h := Nat.nth_count hp
  rw [hc] at h
  exact h

private theorem nth_prime_4 :
    Nat.nth Nat.Prime 4 = 11 :=
  nth_prime_cert 11 4 (by decide) (by decide)

private theorem nth_prime_5 :
    Nat.nth Nat.Prime 5 = 13 :=
  nth_prime_cert 13 5 (by decide) (by decide)

private theorem nth_prime_6 :
    Nat.nth Nat.Prime 6 = 17 :=
  nth_prime_cert 17 6 (by decide) (by decide)

private theorem nth_prime_7 :
    Nat.nth Nat.Prime 7 = 19 :=
  nth_prime_cert 19 7 (by decide) (by decide)

private theorem nth_prime_11 :
    Nat.nth Nat.Prime 11 = 37 :=
  nth_prime_cert 37 11 (by decide) (by decide)

private theorem nth_prime_12 :
    Nat.nth Nat.Prime 12 = 41 :=
  nth_prime_cert 41 12 (by decide) (by decide)

private theorem prime_by_blocks (p B : ℕ)
    (hp : 2 ≤ p)
    (hs : p < (64 * B) * (64 * B))
    (hc : ∀ b : Fin B, ∀ i : Fin 64,
      2 ≤ 64 * b.val + i.val →
        ¬ ((64 * b.val + i.val) ∣ p)) :
    Nat.Prime p := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp, ?_⟩
  intro d hd hds
  have hsqrt : p.sqrt < 64 * B :=
    Nat.sqrt_lt.mpr hs
  have hb : d / 64 < B := by
    omega
  have hi : d % 64 < 64 :=
    Nat.mod_lt d (by decide)
  let b : Fin B := ⟨d / 64, hb⟩
  let i : Fin 64 := ⟨d % 64, hi⟩
  have he : 64 * b.val + i.val = d := by
    change 64 * (d / 64) + d % 64 = d
    omega
  have hlow : 2 ≤ 64 * b.val + i.val := by
    rw [he]
    exact hd
  have h := hc b i hlow
  rw [he] at h
  exact h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem prime_cert_5 :
    Nat.Prime 263 := by
  refine prime_by_blocks 263 1
    (by decide) (by decide) ?_
  intro b
  fin_cases b <;> decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem prime_cert_6 :
    Nat.Prime 937 := by
  refine prime_by_blocks 937 1
    (by decide) (by decide) ?_
  intro b
  fin_cases b <;> decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem prime_cert_7 :
    Nat.Prime 3449 := by
  refine prime_by_blocks 3449 1
    (by decide) (by decide) ?_
  intro b
  fin_cases b <;> decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem prime_cert_8 :
    Nat.Prime 12889 := by
  refine prime_by_blocks 12889 2
    (by decide) (by decide) ?_
  intro b
  fin_cases b <;> decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem prime_cert_12 :
    Nat.Prime 2704193 := by
  refine prime_by_blocks 2704193 26
    (by decide) (by decide) ?_
  intro b
  fin_cases b <;> decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem prime_cert_13 :
    Nat.Prime 10400641 := by
  refine prime_by_blocks 10400641 51
    (by decide) (by decide) ?_
  intro b
  fin_cases b <;> decide

private theorem smallM_prime (m : ℕ)
    (hm : smallM m) :
    Nat.Prime
      ((2 * m).choose m + Nat.nth Nat.Prime (m - 1)) := by
  rw [Nat.choose_eq_factorial_div_factorial
    (by omega : m ≤ 2 * m)]
  unfold smallM at hm
  rcases hm with h | h | h | h | h | h
  · subst m
    change Nat.Prime (252 + Nat.nth Nat.Prime 4)
    rw [nth_prime_4]
    exact prime_cert_5
  · subst m
    change Nat.Prime (924 + Nat.nth Nat.Prime 5)
    rw [nth_prime_5]
    exact prime_cert_6
  · subst m
    change Nat.Prime (3432 + Nat.nth Nat.Prime 6)
    rw [nth_prime_6]
    exact prime_cert_7
  · subst m
    change Nat.Prime (12870 + Nat.nth Nat.Prime 7)
    rw [nth_prime_7]
    exact prime_cert_8
  · subst m
    change Nat.Prime (2704156 + Nat.nth Nat.Prime 11)
    rw [nth_prime_11]
    exact prime_cert_12
  · subst m
    change Nat.Prime (10400600 + Nat.nth Nat.Prime 12)
    rw [nth_prime_12]
    exact prime_cert_13

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a236241_R1.H1 := by
  intro n hn hn'
  obtain ⟨hkpos, hklt, hmod, hsmall⟩ :=
    witness_data n hn hn'
  let k := witnessK n
  let m := witnessM n
  change 0 < k at hkpos
  change k < n at hklt
  change Nat.totient (n - k) % 8 = 0 at hmod
  have hm : smallM m := hsmall
  have hmpos : 0 < m := by
    unfold smallM at hm
    omega
  have hdiv : 8 ∣ Nat.totient (n - k) := by
    refine ⟨Nat.totient (n - k) / 8, ?_⟩
    omega
  have hmeq :
      m = Nat.totient k + Nat.totient (n - k) / 8 := by
    rfl
  have hlin :
      8 * m = 8 * Nat.totient k + Nat.totient (n - k) := by
    omega
  have hsumdiv :
      8 ∣ 8 * Nat.totient k + Nat.totient (n - k) :=
    ⟨m, hlin.symm⟩
  have hsummod :
      (8 * Nat.totient k + Nat.totient (n - k)) % 8 = 0 := by
    omega
  have hquot :
      (8 * Nat.totient k + Nat.totient (n - k)) / 8 = m := by
    omega
  have hp :
      Nat.Prime
        ((2 * m).choose m + Nat.nth Nat.Prime (m - 1)) :=
    smallM_prime m hm
  have hpAdd :
      Nat.Prime
        ((m + m).choose m + Nat.nth Nat.Prime (m - 1)) := by
    simpa only [two_mul] using hp
  have hpTot :
      Nat.Prime
        ((2 * (Nat.totient k + Nat.totient (n - k) / 8)).choose
          (Nat.totient k + Nat.totient (n - k) / 8) +
          Nat.nth Nat.Prime
            (Nat.totient k + Nat.totient (n - k) / 8 - 1)) := by
    rw [← hmeq]
    exact hp
  have hpSum :
      Nat.Prime
        ((2 * ((8 * Nat.totient k +
          Nat.totient (n - k)) / 8)).choose
          ((8 * Nat.totient k + Nat.totient (n - k)) / 8) +
          Nat.nth Nat.Prime
            ((8 * Nat.totient k +
              Nat.totient (n - k)) / 8 - 1)) := by
    rw [hquot]
    exact hp
  classical
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨k, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Ioo]
  repeat' first
    | assumption
    | exact hp
    | exact hpAdd
    | exact hpTot
    | exact hpSum
    | exact hdiv
    | exact hsumdiv
    | exact hmod
    | exact hsummod
    | exact hmpos
    | exact hmeq
    | exact hlin
    | exact hquot
    | apply And.intro
