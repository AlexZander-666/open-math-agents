/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Original proof and explicit primality certificates developed for
mo-239499.R2.H1.R1.H1. No unmerged proof is used.
The imported reduction is the merged reduction by @AndrewG179.
-/
import OMAReductions.R_mo_239499_R2_H1_R1

/-!
Every putative counterexample has k = 2 mod 4 and 2*k dividing n^2+3.
A kernel-checked residue computation leaves eighteen values of k.
The explicit complete factorizations below are justified by Lucas primality
certificates. A second kernel computation excludes squares for every pair.
-/

namespace MO239499Finite


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_dvd_prod_powers {q : ℕ} (hq : q.Prime)
    (fs : List (ℕ × ℕ)) (hfs : ∀ f ∈ fs, f.1.Prime)
    (hd : q ∣ (fs.map (fun f => f.1 ^ f.2)).prod) :
    ∃ f ∈ fs, q = f.1 := by
  induction fs with
  | nil => exact False.elim (hq.not_dvd_one (by simpa using hd))
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have h := hq.dvd_of_dvd_pow hd
      have he := (Nat.dvd_prime (hfs f (by simp))).mp h
      rcases he with he | he
      · exact False.elim (hq.ne_one he)
      · exact ⟨f, by simp, he⟩
    · obtain ⟨g, hg, he⟩ := ih (fun g hg => hfs g (by simp [hg])) hd
      exact ⟨g, by simp [hg], he⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_from_certificate (p a : ℕ) (fs : List (ℕ × ℕ))
    (hfs : ∀ f ∈ fs, f.1.Prime)
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (ha : (a : ZMod p) ^ (p - 1) = 1)
    (hsmall : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) ha
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨f, hf, rfl⟩ := prime_dvd_prod_powers hq fs hfs hd
  exact hsmall f hf

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_10607 : (10607 : ℕ).Prime := by
  apply prime_from_certificate 10607 5 [(2,1),(5303,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_12503 : (12503 : ℕ).Prime := by
  apply prime_from_certificate 12503 5 [(2,1),(7,1),(19,1),(47,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_12973 : (12973 : ℕ).Prime := by
  apply prime_from_certificate 12973 14 [(2,2),(3,1),(23,1),(47,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_14449 : (14449 : ℕ).Prime := by
  apply prime_from_certificate 14449 22 [(2,4),(3,1),(7,1),(43,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_14831 : (14831 : ℕ).Prime := by
  apply prime_from_certificate 14831 11 [(2,1),(5,1),(1483,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_15727 : (15727 : ℕ).Prime := by
  apply prime_from_certificate 15727 3 [(2,1),(3,1),(2621,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_21841 : (21841 : ℕ).Prime := by
  apply prime_from_certificate 21841 11 [(2,4),(3,1),(5,1),(7,1),(13,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_25391 : (25391 : ℕ).Prime := by
  apply prime_from_certificate 25391 7 [(2,1),(5,1),(2539,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_34283 : (34283 : ℕ).Prime := by
  apply prime_from_certificate 34283 2 [(2,1),(61,1),(281,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_38767 : (38767 : ℕ).Prime := by
  apply prime_from_certificate 38767 5 [(2,1),(3,1),(7,1),(13,1),(71,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_41201 : (41201 : ℕ).Prime := by
  apply prime_from_certificate 41201 3 [(2,4),(5,2),(103,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_49477 : (49477 : ℕ).Prime := by
  apply prime_from_certificate 49477 11 [(2,2),(3,1),(7,1),(19,1),(31,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_68567 : (68567 : ℕ).Prime := by
  apply prime_from_certificate 68567 5 [(2,1),(34283,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_34283, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_78941 : (78941 : ℕ).Prime := by
  apply prime_from_certificate 78941 2 [(2,2),(5,1),(3947,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_83761 : (83761 : ℕ).Prime := by
  apply prime_from_certificate 83761 11 [(2,4),(3,1),(5,1),(349,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_101653 : (101653 : ℕ).Prime := by
  apply prime_from_certificate 101653 5 [(2,2),(3,1),(43,1),(197,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_107843 : (107843 : ℕ).Prime := by
  apply prime_from_certificate 107843 2 [(2,1),(7,1),(7703,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_109097 : (109097 : ℕ).Prime := by
  apply prime_from_certificate 109097 3 [(2,3),(13,1),(1049,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_109717 : (109717 : ℕ).Prime := by
  apply prime_from_certificate 109717 5 [(2,2),(3,1),(41,1),(223,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_121369 : (121369 : ℕ).Prime := by
  apply prime_from_certificate 121369 7 [(2,3),(3,1),(13,1),(389,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_131101 : (131101 : ℕ).Prime := by
  apply prime_from_certificate 131101 17 [(2,2),(3,1),(5,2),(19,1),(23,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_148471 : (148471 : ℕ).Prime := by
  apply prime_from_certificate 148471 3 [(2,1),(3,1),(5,1),(7,2),(101,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_160969 : (160969 : ℕ).Prime := by
  apply prime_from_certificate 160969 11 [(2,3),(3,1),(19,1),(353,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_162917 : (162917 : ℕ).Prime := by
  apply prime_from_certificate 162917 2 [(2,2),(13,2),(241,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_174763 : (174763 : ℕ).Prime := by
  apply prime_from_certificate 174763 17 [(2,1),(3,2),(7,1),(19,1),(73,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_185243 : (185243 : ℕ).Prime := by
  apply prime_from_certificate 185243 2 [(2,1),(23,1),(4027,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_215687 : (215687 : ℕ).Prime := by
  apply prime_from_certificate 215687 5 [(2,1),(107843,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_107843, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_281651 : (281651 : ℕ).Prime := by
  apply prime_from_certificate 281651 6 [(2,1),(5,2),(43,1),(131,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_384773 : (384773 : ℕ).Prime := by
  apply prime_from_certificate 384773 3 [(2,2),(29,1),(31,1),(107,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_500177 : (500177 : ℕ).Prime := by
  apply prime_from_certificate 500177 3 [(2,4),(43,1),(727,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_525313 : (525313 : ℕ).Prime := by
  apply prime_from_certificate 525313 5 [(2,10),(3,3),(19,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_593627 : (593627 : ℕ).Prime := by
  apply prime_from_certificate 593627 2 [(2,1),(11,3),(223,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_631529 : (631529 : ℕ).Prime := by
  apply prime_from_certificate 631529 3 [(2,3),(78941,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_78941, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_658303 : (658303 : ℕ).Prime := by
  apply prime_from_certificate 658303 6 [(2,1),(3,1),(109717,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime_109717, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_855739 : (855739 : ℕ).Prime := by
  apply prime_from_certificate 855739 2 [(2,1),(3,3),(13,1),(23,1),(53,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_1725497 : (1725497 : ℕ).Prime := by
  apply prime_from_certificate 1725497 3 [(2,3),(215687,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_215687, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_2852249 : (2852249 : ℕ).Prime := by
  apply prime_from_certificate 2852249 3 [(2,3),(7,1),(31,2),(53,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_3456749 : (3456749 : ℕ).Prime := by
  apply prime_from_certificate 3456749 3 [(2,2),(31,1),(61,1),(457,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_5704499 : (5704499 : ℕ).Prime := by
  apply prime_from_certificate 5704499 2 [(2,1),(2852249,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_2852249, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_15152453 : (15152453 : ℕ).Prime := by
  apply prime_from_certificate 15152453 11 [(2,2),(7,1),(41,1),(67,1),(197,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_17325013 : (17325013 : ℕ).Prime := by
  apply prime_from_certificate 17325013 7 [(2,2),(3,1),(103,1),(107,1),(131,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_25173179 : (25173179 : ℕ).Prime := by
  apply prime_from_certificate 25173179 2 [(2,1),(23,1),(31,1),(127,1),(139,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_36558773 : (36558773 : ℕ).Prime := by
  apply prime_from_certificate 36558773 2 [(2,2),(17,1),(43,1),(12503,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_12503, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_42875177 : (42875177 : ℕ).Prime := by
  apply prime_from_certificate 42875177 3 [(2,3),(41,1),(67,1),(1951,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_184481113 : (184481113 : ℕ).Prime := by
  apply prime_from_certificate 184481113 15 [(2,3),(3,1),(37,1),(83,1),(2503,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_231769777 : (231769777 : ℕ).Prime := by
  apply prime_from_certificate 231769777 5 [(2,4),(3,1),(7,1),(37,1),(103,1),(181,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_311570027 : (311570027 : ℕ).Prime := by
  apply prime_from_certificate 311570027 2 [(2,1),(29,1),(31,1),(149,1),(1163,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_520379897 : (520379897 : ℕ).Prime := by
  apply prime_from_certificate 520379897 3 [(2,3),(103,1),(631529,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime_631529, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_568210697 : (568210697 : ℕ).Prime := by
  apply prime_from_certificate 568210697 3 [(2,3),(83,1),(855739,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime_855739, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_715827883 : (715827883 : ℕ).Prime := by
  apply prime_from_certificate 715827883 5 [(2,1),(3,1),(7,1),(11,1),(31,1),(151,1),(331,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_916978591 : (916978591 : ℕ).Prime := by
  apply prime_from_certificate 916978591 11 [(2,1),(3,3),(5,1),(11,1),(59,1),(5233,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_2559066073 : (2559066073 : ℕ).Prime := by
  apply prime_from_certificate 2559066073 15 [(2,3),(3,1),(19,1),(67,1),(83761,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_83761, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_3555339061 : (3555339061 : ℕ).Prime := by
  apply prime_from_certificate 3555339061 6 [(2,2),(3,1),(5,1),(7,3),(13,1),(97,1),(137,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_4959325597 : (4959325597 : ℕ).Prime := by
  apply prime_from_certificate 4959325597 6 [(2,2),(3,1),(23,1),(97,1),(185243,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_185243, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_19707683773 : (19707683773 : ℕ).Prime := by
  apply prime_from_certificate 19707683773 5 [(2,2),(3,1),(7,3),(17,1),(281651,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_281651, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_275415303169 : (275415303169 : ℕ).Prime := by
  apply prime_from_certificate 275415303169 7 [(2,10),(3,4),(19,1),(174763,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_174763, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_368140581013 : (368140581013 : ℕ).Prime := by
  apply prime_from_certificate 368140581013 6 [(2,2),(3,1),(61,1),(12973,1),(38767,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_12973, prime_38767, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_394563864677 : (394563864677 : ℕ).Prime := by
  apply prime_from_certificate 394563864677 3 [(2,2),(97,1),(14831,1),(68567,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime_14831, prime_68567, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_667055378149 : (667055378149 : ℕ).Prime := by
  apply prime_from_certificate 667055378149 6 [(2,2),(3,1),(61,1),(251,1),(1049,1),(3461,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_1759217765581 : (1759217765581 : ℕ).Prime := by
  apply prime_from_certificate 1759217765581 6 [(2,2),(3,3),(5,1),(11,1),(31,1),(41,1),(43,1),(5419,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_4981857697937 : (4981857697937 : ℕ).Prime := by
  apply prime_from_certificate 4981857697937 5 [(2,4),(7,2),(127,1),(337,1),(148471,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_148471, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_5364759977671 : (5364759977671 : ℕ).Prime := by
  apply prime_from_certificate 5364759977671 6 [(2,1),(3,1),(5,1),(37,1),(2801,1),(1725497,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1725497, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_7390441040441 : (7390441040441 : ℕ).Prime := by
  apply prime_from_certificate 7390441040441 3 [(2,3),(5,1),(593,1),(311570027,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_311570027, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_9739278030221 : (9739278030221 : ℕ).Prime := by
  apply prime_from_certificate 9739278030221 3 [(2,2),(5,1),(17,2),(67,1),(2371,1),(10607,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_10607, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_14780882080883 : (14780882080883 : ℕ).Prime := by
  apply prime_from_certificate 14780882080883 2 [(2,1),(7390441040441,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_7390441040441, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_17637260034881 : (17637260034881 : ℕ).Prime := by
  apply prime_from_certificate 17637260034881 3 [(2,6),(5,1),(97,1),(568210697,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_568210697, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_649301712182209 : (649301712182209 : ℕ).Prime := by
  apply prime_from_certificate 649301712182209 13 [(2,6),(3,4),(73,1),(15727,1),(109097,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_15727, prime_109097, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_951088215727633 : (951088215727633 : ℕ).Prime := by
  apply prime_from_certificate 951088215727633 5 [(2,4),(3,1),(31,1),(25391,1),(25173179,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_25391, prime_25173179, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_8861085190774909 : (8861085190774909 : ℕ).Prime := by
  apply prime_from_certificate 8861085190774909 6 [(2,2),(3,2),(7,1),(13,1),(1543,1),(2953,1),(593627,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_593627, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_473000157711296729 : (473000157711296729 : ℕ).Prime := by
  apply prime_from_certificate 473000157711296729 3 [(2,3),(103,1),(107,1),(5364759977671,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_5364759977671, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_556338525912325157 : (556338525912325157 : ℕ).Prime := by
  apply prime_from_certificate 556338525912325157 3 [(2,2),(7,1),(11,1),(13,1),(37,1),(658303,1),(5704499,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_658303, prime_5704499, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_4611545283086450689 : (4611545283086450689 : ℕ).Prime := by
  apply prime_from_certificate 4611545283086450689 11 [(2,16),(3,1),(7,1),(31,1),(151,1),(715827883,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_715827883, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_381364611866507317969 : (381364611866507317969 : ℕ).Prime := by
  apply prime_from_certificate 381364611866507317969 11 [(2,4),(3,2),(79,1),(36558773,1),(916978591,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_36558773, prime_916978591, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_9444732965601851473921 : (9444732965601851473921 : ℕ).Prime := by
  apply prime_from_certificate 9444732965601851473921 23 [(2,37),(3,3),(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(109,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_117070097457656623005977 : (117070097457656623005977 : ℕ).Prime := by
  apply prime_from_certificate 117070097457656623005977 3 [(2,3),(59,1),(103,1),(162917,1),(14780882080883,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_162917, prime_14780882080883, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_604462909806215075725313 : (604462909806215075725313 : ℕ).Prime := by
  apply prime_from_certificate 604462909806215075725313 3 [(2,40),(7,1),(79,1),(8191,1),(121369,1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_121369, by simp⟩
  · norm_num
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · simp only [List.forall_mem_cons]
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide



set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma prime_mod_four_of_dvd_square_add_four {p n : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hpn : p ∣ n ^ 2 + 4) : p % 4 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro hz
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp2) ((ZMod.natCast_eq_zero_iff ..).mp hz)
  have hz : ((n : ZMod p) ^ 2 + 4) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (n ^ 2 + 4) p).mpr hpn
    simpa using h
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' htwo
    (show (n : ZMod p) ^ 2 = -(2 : ZMod p) ^ 2 by linear_combination hz)
  have hodd := hp.eq_two_or_odd
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma even_half_gcd_of_product_square_add_four {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq2 : 2 < q)
    (he : p * q = n ^ 2 + 4) : 2 ∣ Nat.gcd ((p-1)/2) ((q-1)/2) := by
  have hp4 : p % 4 = 1 := prime_mod_four_of_dvd_square_add_four hp hp2
    (he ▸ Nat.dvd_mul_right p q)
  have hq4 : q % 4 = 1 := prime_mod_four_of_dvd_square_add_four hq hq2
    (he ▸ Nat.dvd_mul_left q p)
  apply Nat.dvd_gcd
  · apply Nat.dvd_of_mod_eq_zero
    omega
  · apply Nat.dvd_of_mod_eq_zero
    omega




set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma half_gcd_mod_four_of_product_square_add_four {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq2 : 2 < q)
    (hn : n % 2 = 1) (he : p * q = n ^ 2 + 4) :
    (Nat.gcd ((p-1)/2) ((q-1)/2)) % 4 = 2 := by
  let k := Nat.gcd ((p-1)/2) ((q-1)/2)
  change k % 4 = 2
  have hk2 : k % 2 = 0 := Nat.mod_eq_zero_of_dvd
    (even_half_gcd_of_product_square_add_four hp hq hp2 hq2 he)
  by_contra h
  have hk4 : 4 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
  have hp4 : 4 ∣ (p-1)/2 := hk4.trans (Nat.gcd_dvd_left _ _)
  have hq4 : 4 ∣ (q-1)/2 := hk4.trans (Nat.gcd_dvd_right _ _)
  have hpodd := hp.eq_two_or_odd
  have hqodd := hq.eq_two_or_odd
  have hp8 : p % 8 = 1 := by
    have := Nat.mod_eq_zero_of_dvd hp4
    omega
  have hq8 : q % 8 = 1 := by
    have := Nat.mod_eq_zero_of_dvd hq4
    omega
  have hn8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  have hs : (n ^ 2 + 4) % 8 = 5 := by
    rcases hn8 with h | h | h | h <;> simp [Nat.add_mod, Nat.pow_mod, h]
  have hm := congrArg (fun x : ℕ => x % 8) he
  rw [Nat.mul_mod, hp8, hq8, hs] at hm
  norm_num at hm




set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma twice_half_gcd_dvd_square_add_three {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq2 : 2 < q)
    (he : p * q = n ^ 2 + 4) :
    2 * Nat.gcd ((p-1)/2) ((q-1)/2) ∣ n ^ 2 + 3 := by
  let a := (p-1)/2
  let b := (q-1)/2
  let k := Nat.gcd a b
  have hpodd := hp.eq_two_or_odd
  have hqodd := hq.eq_two_or_odd
  have ep : p = 2*a+1 := by dsimp [a]; omega
  have eq : q = 2*b+1 := by dsimp [b]; omega
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left a b
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right a b
  change a = k*u at hu
  change b = k*v at hv
  have he1 : p*q = 2*k*(2*k*u*v+u+v)+1 := by
    rw [ep, eq, hu, hv]
    ring
  have h : n^2+3 = 2*k*(2*k*u*v+u+v) := by omega
  change 2*k ∣ n^2+3
  rw [h]
  exact Nat.dvd_mul_right _ _




private def candidates : List ℕ :=
  [14,26,38,42,62,74,78,86,98,114,122,134,146,158,182,186,194,206]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem candidate_check : ∀ k : Fin 215, 6 < k.val → k.val % 4 = 2 →
    (∃ n : Fin (2*k.val), (n.val^2+3) % (2*k.val) = 0) → k.val ∈ candidates := by
  decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem candidate_of_square {k n : ℕ} (hk : 6 < k) (hk' : k ≤ 214)
    (hk4 : k % 4 = 2) (hn : (n^2+3) % (2*k) = 0) : k ∈ candidates := by
  apply candidate_check ⟨k, by omega⟩ hk hk4
  refine ⟨⟨n % (2*k), Nat.mod_lt _ (by omega)⟩, ?_⟩
  simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using hn



private def factorTable : List (ℕ × List (ℕ × ℕ)) :=
[  (14, [(5,1), (29,1), (113,1)]),
  (26, [(5,1), (53,1), (157,1), (1613,1)]),
  (38, [(5,1), (229,1), (457,1), (525313,1)]),
  (42, [(5,1), (13,1), (29,1), (113,1), (1429,1), (14449,1)]),
  (62, [(5,1), (5581,1), (8681,1), (49477,1), (384773,1)]),
  (74, [(5,1), (149,1), (593,1), (184481113,1), (231769777,1)]),
  (78, [(5,1), (13,2), (53,1), (157,1), (313,1), (1249,1), (1613,1), (3121,1), (21841,1)]),
  (86, [(5,1), (173,1), (101653,1), (500177,1), (1759217765581,1)]),
  (98, [(5,1), (29,1), (113,1), (197,1), (19707683773,1), (4981857697937,1)]),
  (114, [(5,1), (13,1), (229,1), (457,1), (131101,1), (160969,1), (525313,1), (275415303169,1)]),
  (122, [(5,1), (733,1), (1709,1), (3456749,1), (368140581013,1), (667055378149,1)]),
  (134, [(5,1), (269,1), (15152453,1), (42875177,1), (2559066073,1), (9739278030221,1)]),
  (146, [(5,1), (293,1), (9929,1), (649301712182209,1), (9444732965601851473921,1)]),
  (158, [(5,1), (317,1), (381364611866507317969,1), (604462909806215075725313,1)]),
  (182, [(5,1), (29,1), (53,1), (113,1), (157,1), (1093,2), (1613,1), (4733,1), (8861085190774909,1), (556338525912325157,1)]),
  (186, [(5,1), (13,1), (373,1), (5581,1), (8681,1), (49477,1), (384773,1), (951088215727633,1), (4611545283086450689,1)]),
  (194, [(5,1), (389,1), (3881,1), (4657,1), (5821,1), (3555339061,1), (4959325597,1), (394563864677,1), (17637260034881,1)]),
  (206, [(5,1), (41201,1), (17325013,1), (520379897,1), (473000157711296729,1), (117070097457656623005977,1)])]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem factor_table_correct : ∀ r ∈ factorTable,
    (r.2.map (fun f => f.1 ^ f.2)).prod = 2^r.1 + 1 := by
  decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem pairs_not_squares : ∀ r ∈ factorTable,
    ∀ p ∈ r.2.map Prod.fst, ∀ q ∈ r.2.map Prod.fst,
    73 < p → p ≤ q → Nat.gcd ((p-1)/2) ((q-1)/2) = r.1 →
    (Nat.sqrt (p*q-4))^2 ≠ p*q-4 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem square_test {p q n : ℕ} (h : (Nat.sqrt (p*q-4))^2 ≠ p*q-4)
    (he : p*q = 4+n^2) : False := by
  have hs : p*q-4 = n^2 := by omega
  rw [hs, Nat.sqrt_eq'] at h
  exact h rfl


private def usedPrimes : List ℕ := [5,13,29,53,113,149,157,173,197,229,269,293,313,317,373,389,457,593,733,1093,1249,1429,1613,1709,3121,3881,4657,4733,5581,5821,8681,9929,14449,21841,41201,49477,101653,131101,160969,384773,500177,525313,3456749,15152453,17325013,42875177,184481113,231769777,520379897,2559066073,3555339061,4959325597,19707683773,275415303169,368140581013,394563864677,667055378149,1759217765581,4981857697937,9739278030221,17637260034881,649301712182209,951088215727633,8861085190774909,473000157711296729,556338525912325157,4611545283086450689,381364611866507317969,9444732965601851473921,117070097457656623005977,604462909806215075725313]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem used_primes_prime : ∀ p ∈ usedPrimes, p.Prime := by
  unfold usedPrimes
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_14449, prime_21841, prime_41201, prime_49477, prime_101653, prime_131101, prime_160969, prime_384773, prime_500177, prime_525313, prime_3456749, prime_15152453, prime_17325013, prime_42875177, prime_184481113, prime_231769777, prime_520379897, prime_2559066073, prime_3555339061, prime_4959325597, prime_19707683773, prime_275415303169, prime_368140581013, prime_394563864677, prime_667055378149, prime_1759217765581, prime_4981857697937, prime_9739278030221, prime_17637260034881, prime_649301712182209, prime_951088215727633, prime_8861085190774909, prime_473000157711296729, prime_556338525912325157, prime_4611545283086450689, prime_381364611866507317969, prime_9444732965601851473921, prime_117070097457656623005977, prime_604462909806215075725313, by simp⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem factors_all_prime : ∀ r ∈ factorTable, ∀ f ∈ r.2, f.1.Prime := by
  have hs : ∀ r ∈ factorTable, ∀ f ∈ r.2, f.1 ∈ usedPrimes := by decide
  intro r hr f hf
  exact used_primes_prime f.1 (hs r hr f hf)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem factor_table_keys : factorTable.map Prod.fst = candidates := by rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private theorem prime_mem_of_dvd_factorization {k p : ℕ} {fs : List (ℕ × ℕ)}
    (hr : (k, fs) ∈ factorTable) (hp : p.Prime) (hd : p ∣ 2^k+1) :
    p ∈ fs.map Prod.fst := by
  have hc := factor_table_correct (k, fs) hr
  change (fs.map (fun f => f.1 ^ f.2)).prod = 2^k+1 at hc
  rw [← hc] at hd
  obtain ⟨f, hf, he⟩ := prime_dvd_prod_powers hp fs (factors_all_prime (k, fs) hr) hd
  exact List.mem_map.mpr ⟨f, hf, he.symm⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem finite_exclusion : ∀ k : ℕ, 6 < k → k ≤ 214 →
    ∀ p ∈ (2^k+1 : ℕ).primeFactors, ∀ q ∈ (2^k+1 : ℕ).primeFactors,
    73 < p → p ≤ q → Nat.gcd ((p-1)/2) ((q-1)/2) = k →
    ∀ n : ℕ, n % 2 = 1 → p*q ≠ 4+n^2 := by
  intro k hk hk' p hp q hq hb hle hg n hn he
  obtain ⟨hp', hpd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq', hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hp2 : 2 < p := by omega
  have hq2 : 2 < q := by omega
  have he' : p*q = n^2+4 := by omega
  have hk4 := half_gcd_mod_four_of_product_square_add_four hp' hq' hp2 hq2 hn he'
  rw [hg] at hk4
  have hdiv := twice_half_gcd_dvd_square_add_three hp' hq' hp2 hq2 he'
  rw [hg] at hdiv
  have hkc := candidate_of_square hk hk' hk4 (Nat.mod_eq_zero_of_dvd hdiv)
  rw [← factor_table_keys] at hkc
  obtain ⟨⟨k', fs⟩, hr, heq⟩ := List.mem_map.mp hkc
  change k' = k at heq
  subst k'
  have hpm := prime_mem_of_dvd_factorization hr hp' hpd
  have hqm := prime_mem_of_dvd_factorization hr hq' hqd
  exact square_test (pairs_not_squares (k, fs) hr p hpm q hqm hb hle hg) he

end MO239499Finite


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1.H1 := by
  exact MO239499Finite.finite_exclusion
