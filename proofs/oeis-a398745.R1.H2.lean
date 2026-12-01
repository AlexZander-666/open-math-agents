/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OMAReductions.R_oeis_a398745_R1

/-!
The equation for consecutive legs has the descent
  (n, p) ↦ (3*n + 1 - 2*p, 3*p - 4*n - 2).
Its nonnegative solutions have exactly four possible pairs of residues modulo 24.
This makes the arithmetic assumptions of H2 inconsistent.
The proof is independent of the orbit condition and of primality.
-/

namespace OeisH2

theorem residues (n p : ℕ) (heq : p ^ 2 = n ^ 2 + (n + 1) ^ 2) :
    (n % 24 = 0 ∧ p % 24 = 1) ∨
    (n % 24 = 3 ∧ p % 24 = 5) ∨
    (n % 24 = 20 ∧ p % 24 = 5) ∨
    (n % 24 = 23 ∧ p % 24 = 1) := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn : n < 3
    · interval_cases n
      · have hp : p = 1 := by nlinarith
        simp [hp]
      · have hp : p < 3 := by
          by_contra h
          have hs := Nat.pow_le_pow_left (show 3 ≤ p by omega) 2
          norm_num at heq hs
          omega
        interval_cases p <;> norm_num at heq
      · have hp : p < 4 := by
          by_contra h
          have hs := Nat.pow_le_pow_left (show 4 ≤ p by omega) 2
          norm_num at heq hs
          omega
        interval_cases p <;> norm_num at heq
    · have hn : 3 ≤ n := by omega
      have hA : 2 * p ≤ 3 * n + 1 := by
        by_contra h
        have hh : 3 * n + 2 ≤ 2 * p := by omega
        have hs := Nat.pow_le_pow_left hh 2
        nlinarith
      have hB : 4 * n + 2 ≤ 3 * p := by
        by_contra h
        have hh : 3 * p ≤ 4 * n + 1 := by omega
        have hs := Nat.pow_le_pow_left hh 2
        nlinarith
      let a := 3 * n + 1 - 2 * p
      let b := 3 * p - (4 * n + 2)
      have ha : a + 2 * p = 3 * n + 1 := Nat.sub_add_cancel hA
      have hb : b + (4 * n + 2) = 3 * p := Nat.sub_add_cancel hB
      have hpn : n < p := by
        by_contra hh
        have hs := Nat.pow_le_pow_left (show p ≤ n by omega) 2
        nlinarith
      have hal : a < n := by omega
      have heq' : b ^ 2 = a ^ 2 + (a + 1) ^ 2 := by
        have haz : (a : ℤ) = 3 * (n : ℤ) + 1 - 2 * p := by omega
        have hbz : (b : ℤ) = 3 * (p : ℤ) - 4 * n - 2 := by omega
        have heqz : (p : ℤ) ^ 2 = (n : ℤ) ^ 2 + ((n : ℤ) + 1) ^ 2 := by
          exact_mod_cast heq
        have hres : (b : ℤ) ^ 2 = (a : ℤ) ^ 2 + ((a : ℤ) + 1) ^ 2 := by
          rw [haz, hbz]
          nlinarith only [heqz]
        exact_mod_cast hres
      have hn' : n = 3 * a + 2 * b + 1 := by omega
      have hp' : p = 4 * a + 3 * b + 2 := by omega
      obtain h | h | h | h := ih a hal b heq'
      · right; left; omega
      · right; right; left; omega
      · right; right; right; omega
      · left; omega

end OeisH2

theorem OMA.solution : OMA.R_oeis_a398745_R1.H2 := by
  intro n p _ _ heq h3 h8
  exfalso
  have h := OeisH2.residues n p heq
  omega
