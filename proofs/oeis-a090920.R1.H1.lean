import OMAReductions.R_oeis_a090920_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
Finite verification by bounded search and Lucas primality certificates.
The Lucas criterion is supplied by Mathlib under Apache-2.0.

All numerical functions used by the certificate checker are
computable without invoking the well-founded natural square root.
The trial division bound is verified explicitly.
-/

namespace A090920Certificate

open OMA.S_oeis_a090920

private def digitLength : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, k =>
    if k = 0 then 0 else 1 + digitLength f (k / 10)

private theorem digitLength_correct
    (f k : ℕ) (hk : k < 10 ^ f) :
    digitLength f k = (Nat.digits 10 k).length := by
  induction f generalizing k with
  | zero =>
    have h0 : k = 0 := by
      simp only [pow_zero] at hk
      omega
    subst k
    simp [digitLength]
  | succ f ih =>
    by_cases h0 : k = 0
    · subst k
      simp [digitLength]
    · have hdiv : k / 10 < 10 ^ f := by
        rw [pow_succ] at hk
        omega
      have hpos : 0 < k := by omega
      rw [digitLength, if_neg h0,
        Nat.digits_def' (by decide : 1 < 10) hpos,
        List.length_cons, ih _ hdiv, Nat.add_comm]

private def fastConcat (n k : ℕ) : ℕ :=
  n * 10 ^ digitLength 7 k + k

private theorem fastConcat_correct
    (n k : ℕ) (hk : k < 10 ^ 7) :
    fastConcat n k = concat n k := by
  unfold fastConcat concat
  rw [digitLength_correct 7 k hk]

private def modPower (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | f + 1, e =>
    if e = 0 then 1 % p
    else
      let r := modPower a p f (e / 16)
      (r ^ 16 * a ^ (e % 16)) % p

private theorem modPower_cast
    (a p f e : ℕ) (he : e < 16 ^ f) :
    (modPower a p f e : ZMod p) =
      (a : ZMod p) ^ e := by
  induction f generalizing e with
  | zero =>
    have h0 : e = 0 := by
      simp only [pow_zero] at he
      omega
    subst e
    simp [modPower, ZMod.natCast_mod]
  | succ f ih =>
    by_cases h0 : e = 0
    · subst e
      simp [modPower, ZMod.natCast_mod]
    · have hdiv : e / 16 < 16 ^ f := by
        rw [pow_succ] at he
        omega
      have hsplit :
          e / 16 * 16 + e % 16 = e := by omega
      simp only [modPower, if_neg h0,
        ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
        ih _ hdiv]
      rw [← pow_mul, ← pow_add, hsplit]

private theorem modPower_lt
    (a p f e : ℕ) (hp : 0 < p) :
    modPower a p f e < p := by
  cases f with
  | zero =>
    exact Nat.mod_lt _ hp
  | succ f =>
    by_cases h0 : e = 0
    · simp only [modPower, if_pos h0]
      exact Nat.mod_lt _ hp
    · simp only [modPower, if_neg h0]
      exact Nat.mod_lt _ hp

private def trialBound (p : ℕ) : ℕ :=
  if p < 4 then 2
  else if p < 16 then 4
  else if p < 64 then 8
  else if p < 256 then 16
  else if p < 1024 then 32
  else if p < 4096 then 64
  else if p < 16384 then 128
  else if p < 65536 then 256
  else if p < 262144 then 512
  else 1024

private def smallPrime (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < trialBound p * trialBound p) &&
    (List.range (trialBound p)).all
      (fun d => decide (d < 2 ∨ p % d ≠ 0))

private theorem smallPrime_sound
    {p : ℕ} (h : smallPrime p = true) :
    Nat.Prime p := by
  simp only [smallPrime, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h
  have hs : p.sqrt < trialBound p :=
    Nat.sqrt_lt.mpr h.1.2
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro d hd hds hdd
  have hlt : d < trialBound p :=
    lt_of_le_of_lt hds hs
  have hh := h.2 d (List.mem_range.mpr hlt)
  rcases hh with hh | hh
  · omega
  · exact hh (Nat.dvd_iff_mod_eq_zero.mp hdd)

private def trialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
   31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
   233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
   467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
   547, 557, 563, 569, 571, 577, 587, 593, 599, 601,
   607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733,
   739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
   811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
   877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
   947, 953, 967, 971, 977, 983, 991, 997]

private def factorAux :
    ℕ → List ℕ → ℕ → List ℕ
  | 0, _, m =>
    if m ≤ 1 then [] else [m]
  | _ + 1, [], m =>
    if m ≤ 1 then [] else [m]
  | f + 1, d :: ds, m =>
    if m ≤ 1 then []
    else if m < d * d then [m]
    else if m % d = 0 then
      d :: factorAux f (d :: ds) (m / d)
    else factorAux f ds m

private def factors (n p : ℕ) : List ℕ :=
  factorAux 256 trialPrimes n ++
    factorAux 256 trialPrimes ((p - 1) / n)

private theorem prime_dvd_list_prod
    {q : ℕ} (hq : Nat.Prime q)
    (xs : List ℕ) (hd : q ∣ xs.prod) :
    ∃ r ∈ xs, q ∣ r := by
  induction xs with
  | nil =>
    exact False.elim
      (hq.not_dvd_one (by
        simpa only [List.prod_nil] using hd))
  | cons r rs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hr | hr
    · exact ⟨r, by simp, hr⟩
    · obtain ⟨s, hs, hqs⟩ := ih hr
      exact ⟨s, by simp [hs], hqs⟩

private def screen (p : ℕ) : Bool :=
  decide (p % 2 ≠ 0) &&
  (decide (p % 3 ≠ 0) &&
  (decide (p % 5 ≠ 0) &&
  (decide (p % 7 ≠ 0) &&
  (decide (p % 11 ≠ 0) &&
   decide (modPower 2 p 8 (p - 1) = 1)))))

private def lucasTest
    (p a : ℕ) (fs : List ℕ) : Bool :=
  decide (modPower a p 8 (p - 1) = 1) &&
    fs.all
      (fun q =>
        decide
          (modPower a p 8 ((p - 1) / q) ≠ 1))

private theorem lucasTest_sound
    {p a : ℕ} {fs : List ℕ}
    (hp : 2 ≤ p)
    (hb : p < 16 ^ 8)
    (hprod : fs.prod = p - 1)
    (hprime : ∀ q ∈ fs, Nat.Prime q)
    (h : lucasTest p a fs = true) :
    Nat.Prime p := by
  simp only [lucasTest, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h
  apply lucas_primality p (a : ZMod p)
  · have hc := modPower_cast a p 8 (p - 1) (by omega)
    rw [h.1] at hc
    simpa only [Nat.cast_one] using hc.symm
  · intro q hq hqd he
    have hqd' : q ∣ fs.prod := by
      rwa [hprod]
    obtain ⟨r, hr, hqr⟩ :=
      prime_dvd_list_prod hq fs hqd'
    have hrp : Nat.Prime r := hprime r hr
    have hqr' : q = r :=
      (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
    have hqmem : q ∈ fs := by
      rw [hqr']
      exact hr
    have hne := h.2 q hqmem
    have hexp : (p - 1) / q < 16 ^ 8 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hc :=
      modPower_cast a p 8 ((p - 1) / q) hexp
    have hc' :
        (modPower a p 8 ((p - 1) / q) : ZMod p) =
          ((1 : ℕ) : ZMod p) := by
      simpa only [he, Nat.cast_one] using hc
    have hm :=
      (ZMod.natCast_eq_natCast_iff'
        (modPower a p 8 ((p - 1) / q)) 1 p).mp hc'
    rw [Nat.mod_eq_of_lt
          (modPower_lt a p 8 ((p - 1) / q) (by omega)),
        Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
    exact hne hm

private def checkPrime (n p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 16 ^ 8) &&
    (screen p &&
      (let fs := factors n p
       decide (fs.prod = p - 1) &&
         (fs.all smallPrime &&
           (List.range 66).any
             (fun a => lucasTest p a fs))))

private theorem checkPrime_sound
    {n p : ℕ} (h : checkPrime n p = true) :
    Nat.Prime p := by
  unfold checkPrime at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true] at h
  rcases h with
    ⟨⟨hp, hb⟩, _, hprod, hsmall, a, _, ha⟩
  exact lucasTest_sound hp hb hprod
    (fun q hq => smallPrime_sound (hsmall q hq)) ha

private def candidateOK (n j : ℕ) : Bool :=
  let k := n * j + 1
  decide
    (1 ≤ k ∧ k % n = 1 ∧
      k < n ^ 2 ∧ k < 10 ^ 7) &&
      checkPrime n (fastConcat n k)

private def checkN (n : ℕ) : Bool :=
  (List.range (min n 128)).any
    (fun j => candidateOK n j)

private theorem checkN_sound
    {n : ℕ} (h : checkN n = true) :
    ∃ k : ℕ,
      1 ≤ k ∧ k % n = 1 ∧
      k < n ^ 2 ∧ (concat n k).Prime := by
  unfold checkN at h
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
  unfold candidateOK at hj
  dsimp only at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  rcases hj with ⟨⟨hk, hm, hb, hlen⟩, hp⟩
  refine ⟨n * j + 1, hk, hm, hb, ?_⟩
  rw [← fastConcat_correct n (n * j + 1) hlen]
  exact checkPrime_sound hp

private def checkBlock (b : ℕ) : Bool :=
  (List.range 10).all
    (fun i =>
      let n := 10 * b + i
      if 2 ≤ n ∧ n ≤ 3000 then checkN n else true)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blocks0
    (b : ℕ) (hb : b < 25) :
    checkBlock b = true := by
  interval_cases b
  all_goals
    first
    | decide +kernel
    | cbv

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blocks1
    (b : ℕ) (hl : 25 ≤ b) (hb : b < 50) :
    checkBlock b = true := by
  interval_cases b
  all_goals
    first
    | decide +kernel
    | cbv

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blocks2
    (b : ℕ) (hl : 50 ≤ b) (hb : b < 75) :
    checkBlock b = true := by
  interval_cases b
  all_goals
    first
    | decide +kernel
    | cbv

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blocks3
    (b : ℕ) (hl : 75 ≤ b) (hb : b < 100) :
    checkBlock b = true := by
  interval_cases b
  all_goals
    first
    | decide +kernel
    | cbv

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blocks4
    (b : ℕ) (hl : 100 ≤ b) (hb : b < 125) :
    checkBlock b = true := by
  interval_cases b
  all_goals
    first
    | decide +kernel
    | cbv

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blocks5
    (b : ℕ) (hl : 125 ≤ b) (hb : b < 150) :
    checkBlock b = true := by
  interval_cases b
  all_goals
    first
    | decide +kernel
    | cbv

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blocks6
    (b : ℕ) (hl : 150 ≤ b) (hb : b < 175) :
    checkBlock b = true := by
  interval_cases b
  all_goals
    first
    | decide +kernel
    | cbv

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blocks7
    (b : ℕ) (hl : 175 ≤ b) (hb : b < 200) :
    checkBlock b = true := by
  interval_cases b
  all_goals
    first
    | decide +kernel
    | cbv

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blocks8
    (b : ℕ) (hl : 200 ≤ b) (hb : b < 225) :
    checkBlock b = true := by
  interval_cases b
  all_goals
    first
    | decide +kernel
    | cbv

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blocks9
    (b : ℕ) (hl : 225 ≤ b) (hb : b < 250) :
    checkBlock b = true := by
  interval_cases b
  all_goals
    first
    | decide +kernel
    | cbv

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blocks10
    (b : ℕ) (hl : 250 ≤ b) (hb : b < 275) :
    checkBlock b = true := by
  interval_cases b
  all_goals
    first
    | decide +kernel
    | cbv

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blocks11
    (b : ℕ) (hl : 275 ≤ b) (hb : b < 300) :
    checkBlock b = true := by
  interval_cases b
  all_goals
    first
    | decide +kernel
    | cbv

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 30000 in
private theorem blockLast :
    checkBlock 300 = true := by
  first
  | decide +kernel
  | cbv

private theorem blocks
    (b : ℕ) (hb : b ≤ 300) :
    checkBlock b = true := by
  by_cases h0 : b < 25
  · exact blocks0 b h0
  by_cases h1 : b < 50
  · exact blocks1 b (by omega) h1
  by_cases h2 : b < 75
  · exact blocks2 b (by omega) h2
  by_cases h3 : b < 100
  · exact blocks3 b (by omega) h3
  by_cases h4 : b < 125
  · exact blocks4 b (by omega) h4
  by_cases h5 : b < 150
  · exact blocks5 b (by omega) h5
  by_cases h6 : b < 175
  · exact blocks6 b (by omega) h6
  by_cases h7 : b < 200
  · exact blocks7 b (by omega) h7
  by_cases h8 : b < 225
  · exact blocks8 b (by omega) h8
  by_cases h9 : b < 250
  · exact blocks9 b (by omega) h9
  by_cases h10 : b < 275
  · exact blocks10 b (by omega) h10
  by_cases h11 : b < 300
  · exact blocks11 b (by omega) h11
  have he : b = 300 := by omega
  rw [he]
  exact blockLast

theorem verifiedRange
    (n : ℕ) (hn : 1 < n) (hb : n ≤ 3000) :
    ∃ k : ℕ,
      1 ≤ k ∧ k % n = 1 ∧
      k < n ^ 2 ∧ (concat n k).Prime := by
  have hblock := blocks (n / 10) (by omega)
  unfold checkBlock at hblock
  have hi : n % 10 ∈ List.range 10 :=
    List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hh := List.all_eq_true.mp hblock (n % 10) hi
  dsimp only at hh
  have heq : 10 * (n / 10) + n % 10 = n := by
    omega
  rw [heq, if_pos ⟨by omega, hb⟩] at hh
  exact checkN_sound hh

end A090920Certificate

theorem OMA.solution : OMA.R_oeis_a090920_R1.H1 := by
  intro n hn hb
  exact A090920Certificate.verifiedRange n hn hb
