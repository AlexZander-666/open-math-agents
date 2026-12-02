import OMAReductions.R_oeis_a319178_R1

-- Counting predicate and reduction from main, by @trnorga and @goldjoshua81-dev (Apache-2.0).
open OMA.S_oeis_a319178

private def candidates : List ℕ :=
  [11, 13, 17, 19, 23, 29, 37, 43, 47, 53, 59, 67, 73, 79, 89, 103, 107, 109, 113,
   137, 157, 163, 173, 197, 199, 229, 277]

private theorem candidate_spec {p : ℕ} (hp : p ∈ candidates) :
    5 ≤ p ∧ p.Prime ∧ (p - 6).Prime := by
  have h : candidates.all (fun k ↦ decide (5 ≤ k ∧ k.Prime ∧ (k - 6).Prime)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

-- A composite number at most 6000 has a prime factor at most 77.
private def testPrime (q : ℕ) : Bool :=
  if q ≤ 77 then decide (5 ≤ q ∧ q.Prime) else q.gcd (Nat.factorial 77) == 1

private theorem testPrime_spec {q : ℕ} (hq : q ≤ 6000) (ht : testPrime q = true) :
    5 ≤ q ∧ q.Prime := by
  unfold testPrime at ht
  split at ht
  · exact of_decide_eq_true ht
  · rename_i h
    have hc : q.Coprime (Nat.factorial 77) := eq_of_beq ht
    have hf := (Nat.coprime_factorial_iff (m := q) (by omega)).mp hc
    refine ⟨by omega, ?_⟩
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
    nlinarith [Nat.mul_self_le_mul_self (by omega : 78 ≤ q.minFac)]

private def covered (n : ℕ) : Bool :=
  candidates.any (fun p ↦ testPrime (2 * n - p))

set_option maxRecDepth 10000 in
private theorem coverage : (List.range' 8 2993).all covered = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a319178_R1.H1 := by
  intro n hlo hhi
  have hn : n ∈ List.range' 8 2993 := List.mem_range'_1.mpr ⟨hlo, by omega⟩
  obtain ⟨p, hp, ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage n hn)
  obtain ⟨hp5, hpp, hp6⟩ := candidate_spec hp
  let q := 2 * n - p
  obtain ⟨hq5, hqp⟩ := testPrime_spec (q := q) (by dsimp [q]; omega) ht
  have hsum : p + q = 2 * n := by dsimp [q] at *; omega
  classical
  apply Finset.card_pos.mpr
  by_cases h : p ≤ q
  · refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, by omega⟩, ?_⟩⟩
    exact ⟨hpp, by omega, hqp, by change 3 < q; omega, Or.inl hp6⟩
  · refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq5, by omega⟩, ?_⟩⟩
    unfold IsCounted
    rw [show 2 * n - q = p by omega]
    exact ⟨hqp, by omega, hpp, by omega, Or.inr hp6⟩
