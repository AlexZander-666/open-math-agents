import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1

/-!
Factorization identities adapted from the merged reduction at main commit
6ca9cc378a4738392d94fd80020c0c2f87e321ca. Released under Apache-2.0.
All finite certificate data and the certificate algorithms below were generated
for this proof. Every numerical certificate is checked by the Lean kernel.
-/



open scoped BigOperators

namespace OddCertificate

theorem pseudoperfect_of_list {n : ℕ} (ds : List ℕ)
    (hp : 0 < n) (hn : ds.Nodup)
    (hd : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hs : ds.sum = n) : n.Pseudoperfect := by
  refine ⟨hp, ds.toFinset, ?_, ?_⟩
  · intro d h
    exact Nat.mem_properDivisors.mpr (hd d (by simpa using h))
  · simpa only [List.sum_toFinset _ hn, List.map_id'] using hs

theorem pseudoperfect_mul {n k : ℕ} (hn : n.Pseudoperfect) (hk : 0 < k) :
    (k * n).Pseudoperfect := by
  obtain ⟨hpos, s, hsub, hsum⟩ := hn
  refine ⟨Nat.mul_pos hk hpos, s.image (fun d => k * d), ?_, ?_⟩
  · intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hed, helt⟩ := Nat.mem_properDivisors.mp (hsub he)
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_left k hed, Nat.mul_lt_mul_of_pos_left helt hk⟩
  · rw [Finset.sum_image]
    · rw [← Finset.mul_sum, hsum]
    · intro x hx y hy heq
      exact Nat.eq_of_mul_eq_mul_left hk heq

theorem pseudoperfect_of_dvd {m n : ℕ} (hm : m.Pseudoperfect)
    (hd : m ∣ n) (hn : 0 < n) : n.Pseudoperfect := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  simpa only [Nat.mul_comm] using pseudoperfect_mul hm hk

def valid (n : ℕ) (ds : List ℕ) : Bool :=
  decide (0 < n) && decide ds.Nodup &&
    ds.all (fun d => decide (d ∣ n ∧ d < n)) && decide (ds.sum = n)

theorem valid_sound {n : ℕ} {ds : List ℕ} (h : valid n ds = true) :
    n.Pseudoperfect := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact pseudoperfect_of_list ds h.1.1.1 h.1.1.2 h.1.2 h.2

def validDescending (n : ℕ) (ds : List ℕ) : Bool :=
  decide (0 < n) && decide (ds.IsChain (· > ·)) &&
    ds.all (fun d => decide (d ∣ n ∧ d < n)) && decide (ds.sum = n)

theorem validDescending_sound {n : ℕ} {ds : List ℕ}
    (h : validDescending n ds = true) : n.Pseudoperfect := by
  simp only [validDescending, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hpair : ds.Pairwise (· > ·) := List.isChain_iff_pairwise.mp h.1.1.2
  have hnodup : ds.Nodup := hpair.imp (fun hlt => ne_of_gt hlt)
  exact pseudoperfect_of_list ds h.1.1.1 hnodup h.1.2 h.2

end OddCertificate


open scoped BigOperators

private theorem sorted_factor_product {n : ℕ} (hn : n ≠ 0) :
    n = (n.primeFactors.sort.map fun p => p ^ n.factorization p).prod := by
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  exact Nat.prod_primeFactors_pow_factorization hn

private theorem sorted_sigma_product {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, d) =
      (n.primeFactors.sort.map fun p =>
        (p ^ (n.factorization p + 1) - 1) / (p - 1)).prod := by
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  apply Finset.prod_congr rfl
  intro p hp
  simp only [mul_one]
  exact Nat.geomSum_eq (Nat.prime_of_mem_primeFactors hp).two_le _

private theorem factorization_lt_seventy {n p : ℕ}
    (hn : n ≠ 0) (hsize : n < 10 ^ 21) (hp : p.Prime) :
    n.factorization p < 70 := by
  have hp70 : 10 ^ 21 ≤ p ^ 70 :=
    (by norm_num : 10 ^ 21 ≤ (2 : ℕ) ^ 70).trans
      (Nat.pow_le_pow_left hp.two_le 70)
  have hpow : p ^ n.factorization p < p ^ 70 :=
    (Nat.ordProj_le p hn).trans_lt (hsize.trans_le hp70)
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow

private theorem setup_three_one {n : ℕ} {ps : List ℕ}
    (hn : n ≠ 0) (hsize : n < 10 ^ 21)
    (hs : n.primeFactors.sort = 3 :: ps) (he3 : n.factorization 3 = 1) :
    n = 3 * (ps.map fun p => p ^ n.factorization p).prod ∧
    (∑ d ∈ n.divisors, d) =
      4 * (ps.map fun p => (p ^ (n.factorization p + 1) - 1) / (p - 1)).prod ∧
    ∀ p ∈ ps, 1 ≤ p ∧ 0 < n.factorization p ∧ n.factorization p < 70 := by
  constructor
  · simpa [hs, he3] using sorted_factor_product hn
  constructor
  · simpa [hs, he3] using sorted_sigma_product hn
  intro p hp
  have hsort : p ∈ n.primeFactors.sort := by
    rw [hs]
    exact List.mem_cons_of_mem 3 hp
  have hmem : p ∈ n.primeFactors := by simpa using hsort
  have hprime := Nat.prime_of_mem_primeFactors hmem
  exact ⟨hprime.one_lt.le,
    hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem),
    factorization_lt_seventy hn hsize hprime⟩


namespace H2Work

def sigmaPow (p e : Nat) : Nat := (p ^ (e + 1) - 1) / (p - 1)

def cover (certs : List Nat) : List Nat → Nat → Nat → Bool
  | [], n, s => decide (s ≤ 2 * n) || certs.any (fun m => decide (m ∣ n))
  | p :: ps, n, s =>
      if certs.any (fun m => decide (m ∣ n * (p :: ps).prod)) then true else
      if s * (p :: ps).prod ≤ 2 * n * ((p :: ps).map fun q => q - 1).prod then true else
      (List.range (Nat.log p ((10 ^ 21 - 1) / (n * ps.prod)) + 1)).all fun e =>
        if e = 0 then true else cover certs ps (n * p ^ e) (s * sigmaPow p e)

lemma prod_dvd_prod_powers (ps : List Nat) (f : Nat → Nat)
    (hf : ∀ p ∈ ps, 0 < f p) :
    ps.prod ∣ (ps.map fun p => p ^ f p).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      have hp : p ∣ p ^ f p := by
        simpa using Nat.pow_dvd_pow p (Nat.succ_le_of_lt (hf p (by simp)))
      simpa using Nat.mul_dvd_mul hp (ih (fun q hq => hf q (by simp [hq])))

lemma prod_le_prod_powers (ps : List Nat) (f : Nat → Nat)
    (hf : ∀ p ∈ ps, 1 ≤ p ∧ 0 < f p) :
    ps.prod ≤ (ps.map fun p => p ^ f p).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      have hp := hf p (by simp)
      have ht : ∀ q ∈ ps, 1 ≤ q ∧ 0 < f q := by
        intro q hq
        exact hf q (by simp [hq])
      simpa using Nat.mul_le_mul (Nat.le_pow hp.2) (ih ht)

lemma prod_pos (ps : List Nat) (hf : ∀ p ∈ ps, 0 < p) : 0 < ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simpa using Nat.mul_pos (hf p (by simp)) (ih (fun q hq => hf q (by simp [hq])))

theorem sigmaPow_mul_sub_le (p e : ℕ) :
    sigmaPow p e * (p - 1) ≤ p * p ^ e := by
  calc
    sigmaPow p e * (p - 1) ≤ p ^ (e + 1) - 1 := Nat.div_mul_le_self _ _
    _ ≤ p ^ (e + 1) := Nat.sub_le _ _
    _ = p * p ^ e := by simp [pow_succ, Nat.mul_comm]

theorem sigmaPow_product_mul_den_le (ps : List ℕ) (f : ℕ → ℕ) :
    (ps.map fun p => sigmaPow p (f p)).prod * (ps.map fun p => p - 1).prod ≤
      ps.prod * (ps.map fun p => p ^ f p).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      (sigmaPow p (f p) * (ps.map fun p => sigmaPow p (f p)).prod) *
          ((p - 1) * (ps.map fun p => p - 1).prod)
          = (sigmaPow p (f p) * (p - 1)) *
            ((ps.map fun p => sigmaPow p (f p)).prod *
              (ps.map fun p => p - 1).prod) := by ring
      _ ≤ (p * p ^ f p) * (ps.prod * (ps.map fun p => p ^ f p).prod) :=
        Nat.mul_le_mul (sigmaPow_mul_sub_le p (f p)) ih
      _ = (p * ps.prod) * (p ^ f p * (ps.map fun p => p ^ f p).prod) := by ring

theorem prime_sub_product_pos (ps : List ℕ) (hp : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map fun p => p - 1).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (Nat.sub_pos_of_lt (hp p (by simp)))
      (ih fun q hq => hp q (by simp [hq]))

theorem ceiling_prune (ps : List ℕ) (f : ℕ → ℕ) (n s : ℕ)
    (hp : ∀ p ∈ ps, 1 < p)
    (hceil : s * ps.prod ≤ 2 * n * (ps.map fun p => p - 1).prod) :
    s * (ps.map fun p => sigmaPow p (f p)).prod ≤
      2 * (n * (ps.map fun p => p ^ f p).prod) := by
  apply Nat.le_of_mul_le_mul_right _ (prime_sub_product_pos ps hp)
  calc
    (s * (ps.map fun p => sigmaPow p (f p)).prod) *
        (ps.map fun p => p - 1).prod
        = s * ((ps.map fun p => sigmaPow p (f p)).prod *
          (ps.map fun p => p - 1).prod) := by ring
    _ ≤ s * (ps.prod * (ps.map fun p => p ^ f p).prod) :=
      Nat.mul_le_mul_left s (sigmaPow_product_mul_den_le ps f)
    _ = (s * ps.prod) * (ps.map fun p => p ^ f p).prod := by ring
    _ ≤ (2 * n * (ps.map fun p => p - 1).prod) *
        (ps.map fun p => p ^ f p).prod :=
      Nat.mul_le_mul_right _ hceil
    _ = (2 * (n * (ps.map fun p => p ^ f p).prod)) *
        (ps.map fun p => p - 1).prod := by ring


lemma cover_sound (certs ps : List Nat) (n s : Nat) (f : Nat → Nat)
    (hn : 0 < n) (hc : cover certs ps n s = true)
    (hf : ∀ p ∈ ps, 1 < p ∧ 0 < f p)
    (hb : n * (ps.map fun p => p ^ f p).prod < 10 ^ 21) :
    s * (ps.map fun p => sigmaPow p (f p)).prod ≤
      2 * (n * (ps.map fun p => p ^ f p).prod) ∨
    ∃ m ∈ certs, m ∣ n * (ps.map fun p => p ^ f p).prod := by
  induction ps generalizing n s with
  | nil =>
      simpa [cover, List.any_eq_true] using hc
  | cons p ps ih =>
      by_cases hdiv : certs.any (fun m => decide (m ∣ n * (p :: ps).prod)) = true
      · simp only [List.any_eq_true, decide_eq_true_eq] at hdiv
        obtain ⟨m, hm, hd⟩ := hdiv
        exact Or.inr ⟨m, hm, hd.trans (Nat.mul_dvd_mul_left n
          (prod_dvd_prod_powers (p :: ps) f (fun q hq => (hf q hq).2)))⟩
      by_cases hceil : s * (p :: ps).prod ≤
          2 * n * ((p :: ps).map fun q => q - 1).prod
      · exact Or.inl (ceiling_prune (p :: ps) f n s (fun q hq => (hf q hq).1) hceil)
      have hc' : (List.range (Nat.log p ((10 ^ 21 - 1) / (n * ps.prod)) + 1)).all
          (fun e => if e = 0 then true else
            cover certs ps (n * p ^ e) (s * sigmaPow p e)) = true := by
        simpa only [cover, hdiv, hceil, Bool.false_eq_true, if_false] using hc
      have hp := hf p (by simp)
      have ht : ∀ q ∈ ps, 1 < q ∧ 0 < f q := by
        intro q hq
        exact hf q (by simp [hq])
      have hprod := prod_le_prod_powers ps f (fun q hq => ⟨(ht q hq).1.le, (ht q hq).2⟩)
      have hb' : (n * p ^ f p) * (ps.map fun p => p ^ f p).prod < 10 ^ 21 := by
        simpa [mul_assoc] using hb
      have hcut : n * p ^ f p * ps.prod < 10 ^ 21 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hprod) hb'
      have hden : 0 < n * ps.prod :=
        Nat.mul_pos hn (prod_pos ps (fun q hq => lt_trans (by decide) (ht q hq).1))
      have hpow : p ^ f p ≤ (10 ^ 21 - 1) / (n * ps.prod) := by
        apply (Nat.le_div_iff_mul_le hden).mpr
        have heq : p ^ f p * (n * ps.prod) = n * p ^ f p * ps.prod := by
          ac_rfl
        rw [heq]
        omega
      have hem := Nat.le_log_of_pow_le hp.1 hpow
      have hrec : cover certs ps (n * p ^ f p) (s * sigmaPow p (f p)) = true := by
        have he := List.all_eq_true.mp hc' (f p) (by
          simpa only [List.mem_range] using Nat.lt_succ_of_le hem)
        simpa [hp.2.ne'] using he
      have hnp : 0 < n * p ^ f p := Nat.mul_pos hn (Nat.pow_pos (by omega : 0 < p))
      simpa [mul_assoc] using ih (n * p ^ f p) (s * sigmaPow p (f p)) hnp hrec ht hb'

end H2Work


open scoped BigOperators

namespace H2Work



def factorValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ e * factorValue fs

def factorSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => sigmaPow p e * factorSigma fs

def factorValid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: fs =>
      decide p.Prime && decide (Nat.Coprime (p ^ e) (factorValue fs)) && factorValid fs

theorem factorSigma_sound (fs : List (ℕ × ℕ)) (hv : factorValid fs = true) :
    (∑ d ∈ (factorValue fs).divisors, d) = factorSigma fs := by
  induction fs with
  | nil => simp [factorValue, factorSigma]
  | cons pe fs ih =>
      obtain ⟨p, e⟩ := pe
      simp only [factorValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      change (∑ d ∈ (p ^ e * factorValue fs).divisors, d) =
        sigmaPow p e * factorSigma fs
      rw [hv.1.2.sum_divisors_mul, Nat.sum_divisors_prime_pow hv.1.1, ih hv.2,
        Nat.geomSum_eq hv.1.1.two_le]
      rfl

end H2Work


open Finset

theorem H2Work.pseudoperfect_of_excess_witness {n : ℕ} (hn : n.Abundant)
    {s : Finset ℕ} (hs : s ⊆ n.properDivisors)
    (he : ∑ i ∈ s, i = (∑ i ∈ n.divisors, i) - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hn.pos, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hx := Finset.sum_sdiff hs (f := fun x : ℕ => x)
  have hy := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have hz : n < ∑ i ∈ n.properDivisors, i := hn
  omega

namespace H2Work

def validDelta (n : Nat) (fs : List (Nat × Nat)) (ds : List Nat) : Bool :=
  decide (factorValue fs = n) && factorValid fs &&
    decide (2 * n < factorSigma fs) && decide ds.Nodup &&
    ds.all (fun d => decide (d ∣ n ∧ d < n)) &&
    decide (ds.sum = factorSigma fs - 2 * n)

theorem validDelta_sound {n : Nat} {fs : List (Nat × Nat)} {ds : List Nat}
    (h : validDelta n fs ds = true) : n.Pseudoperfect := by
  simp only [validDelta, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hvalue, hfactor⟩, hab⟩, hnodup⟩, hdiv⟩, hsum⟩
  have hsig := factorSigma_sound fs hfactor
  rw [hvalue] at hsig
  have hab' : n.Abundant := Nat.abundant_iff_sum_divisors.mpr
    (by simpa only [hsig] using hab)
  apply pseudoperfect_of_excess_witness hab' (s := ds.toFinset)
  · intro d hd
    exact Nat.mem_properDivisors.mpr (hdiv d (by simpa using hd))
  · simpa only [List.sum_toFinset _ hnodup, List.map_id', hsig] using hsum

end H2Work


namespace H2Work

def candidates (r s t : Nat) : List (Nat × List Nat × List Nat) :=
  match r, s, t with

  | 19, 23, 29 => [

      (5680214209761, [1, 2, 2, 2, 2, 1], [2838687761, 193250577, 5307783, 29393, 551, 29, 23, 1, 3, 7, 13, 17]),
      (93106119873039, [1, 3, 2, 2, 1, 2], [4842467357, 69587443, 1465399, 8381, 169, 1, 13, 39]),
      (411707751, [2, 1, 1, 1, 1, 1], [3459729, 458983, 29393, 2737, 19, 7, 13, 17])]

  | 19, 23, 31 => [

      (440101389, [2, 1, 1, 1, 1, 1], [2028117, 289731, 3381, 93, 23, 7, 13, 17])]

  | 19, 23, 37 => [

      (447015239853, [2, 1, 1, 1, 2, 2], [65902291, 564213, 1173, 69, 23, 1, 3, 7, 13, 21]),
      (9980363757, [2, 1, 1, 2, 1, 1], [3573349, 48507, 1813, 1, 3, 7, 17, 21]),
      (8929799151, [2, 1, 2, 1, 1, 1], [14196819, 378879, 4403, 119, 1, 7, 13, 17]),
      (6828669939, [2, 2, 1, 1, 1, 1], [40406331, 1006733, 67431, 3211, 57, 1, 17, 21]),
      (3676976121, [3, 1, 1, 1, 1, 1], [402339, 13377, 1, 7, 13, 21])]

  | 19, 23, 41 => [

      (10428940646943, [2, 1, 1, 2, 2, 2], [27717599, 172159, 1083, 19, 1, 7, 13, 17]),
      (227589205389, [2, 1, 2, 1, 2, 1], [25117449, 57477, 1127, 1, 3, 7, 17, 21]),
      (188008474017, [2, 1, 2, 2, 1, 1], [295146741, 33094257, 340423, 3757, 57, 1, 3, 39]),
      (7566904527, [2, 2, 1, 1, 1, 1], [6714201, 278369, 3381, 69, 1, 7, 17, 21]),
      (77415254007, [3, 1, 1, 2, 1, 1], [17361573, 278369, 5453, 147, 3, 7, 13, 21]),
      (69266279901, [3, 1, 2, 1, 1, 1], [99377733, 4320771, 29393, 247, 3, 13, 17, 21]),
      (26895689036853, [4, 1, 1, 1, 2, 2], [11895483873, 658933509, 3212391, 38663, 861, 7, 13, 17])]

  | 19, 23, 43 => [

      (8478723620913, [2, 1, 2, 2, 1, 2], [4903830897, 79431191, 312987, 5719, 161, 23, 3, 7, 13, 21]),
      (4535131239093, [2, 1, 2, 2, 2, 1], [14040653991, 256381437, 3497767, 989, 23, 1, 3, 13, 17, 21]),
      (63689016966393, [2, 1, 3, 3, 1, 1], [11598801123, 504295701, 18773083, 378879, 3913, 69, 1, 7, 17, 21]),
      (182528501883, [2, 2, 1, 1, 2, 1], [417685359, 7347281, 170867, 5117, 49, 1, 3, 7, 13, 17]),
      (150784414599, [2, 2, 1, 2, 1, 1], [552323863, 44597579, 1412593, 47481, 1, 7, 13, 17]),
      (134912370957, [2, 2, 2, 1, 1, 1], [610463217, 87209031, 9208407, 115311, 2193, 49, 1, 7, 13, 17]),
      (4436236197939, [2, 3, 1, 1, 1, 2], [2645340607, 41559973, 74347, 1911, 43, 1, 3, 7, 13, 17]),
      (1867406980803, [3, 1, 1, 2, 2, 1], [2931565119, 111069231, 5766859, 11109, 437, 1, 17, 21]),
      (3123740281389, [3, 1, 2, 1, 1, 2], [1052827867, 2083823, 75803, 1677, 1, 13, 17, 21]),
      (1670837824929, [3, 1, 2, 1, 2, 1], [4680217997, 166235979, 3791697, 56373, 57, 1, 17, 21]),
      (1380257333637, [3, 1, 2, 2, 1, 1], [6245508297, 24014081, 14749, 361, 1, 7, 13, 17]),
      (55552152747, [3, 2, 1, 1, 1, 1], [203487739, 2956317, 97223, 1183, 3, 7, 13, 21]),
      (464334805357059, [4, 1, 1, 3, 1, 2], [27244898513, 185793153, 1721419, 6137, 57, 1, 3, 39]),
      (8644769615937, [4, 1, 3, 1, 1, 1], [3158483601, 109570321, 2028117, 4199, 247, 1, 3, 7, 13, 17]),
      (3559611018327, [5, 1, 2, 1, 1, 1], [335148387, 10081799, 269997, 7429, 3, 13, 17, 21])]

  | 19, 23, 47 => [

      (232979183887359, [2, 1, 2, 2, 2, 2], [38388397411, 32423937, 472397, 1833, 3, 7, 17, 21]),
      (36825582065940213, [2, 1, 3, 3, 3, 1], [3400644756297, 105468168351, 1850318743, 26247949, 474513, 9177, 483, 23, 1, 7, 13, 17]),
      (164810871771, [2, 2, 1, 2, 1, 1], [14196819, 1006411, 9633, 741, 1, 7, 13, 17]),
      (147462358953, [2, 2, 2, 1, 1, 1], [199004533, 1806539, 5681, 23, 1, 7, 13, 17]),
      (121899325315677, [2, 3, 1, 1, 2, 2], [21794980389, 489423831, 1550913, 11661, 169, 23, 19, 1, 3, 7, 13, 17]),
      (1974192031887621, [3, 1, 2, 1, 3, 2], [140481892257, 1961616111, 18138099, 17493, 741, 19, 1, 7, 13, 17]),
      (1508653364673, [3, 1, 2, 2, 1, 1], [975212259, 27364883, 730303, 4693, 69, 1, 7, 39]),
      (1459185414873459, [3, 1, 3, 1, 2, 2], [431583973639, 3383077061, 47513193, 1440257, 8211, 663, 19, 1, 17, 21]),
      (2853830358561, [3, 2, 1, 1, 1, 2], [1844751363, 226548413, 8173347, 349163, 4459, 69, 23, 1, 3, 7, 13, 17]),
      (1396555281849, [3, 2, 1, 1, 2, 1], [4670753451, 162032171, 6402487, 198237, 1911, 1, 3, 7, 13, 21]),
      (789357333219, [3, 3, 1, 1, 1, 1], [510250377, 26855283, 1961921, 24843, 1081, 19, 1, 7, 13, 17]),
      (600841053183189, [4, 1, 2, 1, 2, 2], [347507838741, 30130938929, 393506701, 4234139, 31213, 483, 19, 7, 13, 17]),
      (217325487321579, [4, 1, 3, 1, 2, 1], [26467602889, 891449111, 9388743, 230911, 6647, 69, 23, 1, 3, 7, 17, 21]),
      (425038564041, [4, 2, 1, 1, 1, 1], [231881377, 4539119, 136857, 1547, 19, 1, 17, 21]),
      (2058200203457307, [5, 1, 2, 1, 3, 1], [4043909289, 56467047, 149891, 2303, 19, 7, 13, 17])]

  | 19, 23, 53 => [

      (99003149547370887, [2, 2, 1, 3, 3, 2], [12057380288317, 6983091479, 202135661, 106743, 741, 23, 19, 1, 3, 39]),
      (3824608841781, [2, 2, 2, 1, 2, 1], [983948763, 5118581, 462553, 6783, 23, 1, 3, 13, 17, 21]),
      (3159459477993, [2, 2, 2, 2, 1, 1], [4959904989, 983948763, 45470971, 835107, 69, 23, 19, 1, 3, 7, 13, 17]),
      (2945173785162063, [2, 3, 1, 2, 2, 2], [1541168909033, 16435763591, 207453077, 3111459, 2261, 69, 23, 1, 3, 7, 13, 17]),
      (1055817017322249, [2, 3, 1, 3, 2, 1], [109604174953, 2763130461, 17378179, 89401, 69, 1, 17, 21]),
      (16615225693650129, [2, 4, 1, 2, 3, 1], [826176007839, 38179859263, 600356281, 2056223, 5681, 323, 1, 13, 17, 21]),
      (2073820594285713, [3, 1, 2, 2, 2, 2], [493884399687, 47182685921, 182717129, 2551367, 5491, 133, 1, 7, 17, 21]),
      (393282467795579271, [3, 1, 2, 3, 4, 1], [1003299755339, 28268950101, 57099731, 440657, 3381, 161, 49, 1, 17, 21]),
      (324885516874608963, [3, 1, 2, 4, 3, 1], [3296556338971, 57499429117, 703438463, 10962467, 36501, 483, 23, 1, 3, 7, 17, 21]),
      (15299317969164411, [3, 1, 3, 2, 3, 1], [1522168736361, 48881640353, 277211571, 1885793, 36501, 529, 23, 1, 7, 39]),
      (12638567018005383, [3, 1, 3, 3, 2, 1], [2723242193063, 77954733129, 1262693887, 1008273, 833, 1, 3, 7, 17, 21]),
      (1300953902703, [3, 2, 1, 2, 1, 1], [481300001, 7644441, 278369, 2093, 53, 7, 13, 17]),
      (1164011386629, [3, 2, 2, 1, 1, 1], [1827333417, 87015877, 1288651, 20723, 23, 13, 17, 21]),
      (1085064026112339, [3, 3, 1, 1, 2, 2], [296708784827, 5768640787, 146076427, 4559451, 33761, 23, 1, 7, 17, 21]),
      (273900833207547, [4, 1, 2, 2, 2, 1], [74897684771, 824091541, 1675401, 39273, 69, 23, 1, 13, 17, 21]),
      (584265244829721, [4, 2, 1, 1, 2, 2], [86136701287, 2977011219, 7253421, 96577, 3211, 69, 3, 13, 17, 21]),
      (143310343071441, [4, 3, 1, 1, 2, 1], [40380485509, 1755673283, 49755923, 903279, 5187, 299, 1, 7, 13, 17])]

  | 19, 23, 59 => [

      (80894085125217, [2, 2, 2, 2, 2, 1], [126992284341, 13329063293, 886287129, 8235633, 42483, 69, 19, 1, 17, 21]),
      (871338327956799339, [2, 3, 3, 3, 1, 2], [162290617984131, 3146909489997, 4718985141, 69797, 177, 23, 19, 7, 13, 17]),
      (10135040551497508101, [2, 4, 4, 2, 1, 2], [7707647881297, 176906150057, 1064334453, 10493301, 66079, 23, 19, 1, 3, 7, 13, 17]),
      (33309329169207, [3, 2, 1, 2, 2, 1], [7470134373, 53963819, 789243, 5831, 273, 1, 7, 39]),
      (29803083993501, [3, 2, 2, 1, 2, 1], [40220086361, 4333733313, 16752463, 767, 57, 7, 13, 17]),
      (24619938951153, [3, 2, 2, 2, 1, 1], [76222721211, 904845417, 24484369, 190463, 177, 19, 1, 7, 13, 17]),
      (410467509552404577, [4, 3, 2, 1, 1, 3], [1708935503093, 2160158091, 2142231, 11271, 119, 1, 3, 7, 13, 17]),
      (118270299362557251, [4, 3, 3, 1, 1, 2], [43211654863923, 1448911504313, 22733092291, 365113063, 5698043, 5681, 147, 7, 13, 17]),
      (90441993630190839, [4, 4, 2, 1, 1, 2], [5306694456973, 49840432369, 941607373, 5098249, 39767, 177, 3, 13, 17, 21]),
      (48699535031641221, [5, 3, 2, 1, 1, 2], [4663366372847, 40787460987, 206368253, 472017, 4641, 357, 19, 7, 13, 17]),
      (3101087340913153683, [5, 4, 4, 1, 1, 1], [6386922811059, 6550213033, 11143041, 14739, 323, 1, 17, 21]),
      (116199566833039935063, [7, 5, 3, 1, 1, 1], [132556661148821, 971090022721, 4306750539, 18941489, 66079, 177, 3, 7, 17, 21])]

  | 19, 23, 61 => [

      (83636257502343, [2, 2, 2, 2, 2, 1], [54063514869, 448213857, 5504889, 128877, 1587, 69, 3, 13, 17, 21]),
      (918026000804688321, [3, 2, 1, 3, 3, 2], [84774771521349, 2396815825859, 472773119, 3447493, 15249, 247, 1, 7, 13, 21]),
      (30813358027179, [3, 2, 2, 1, 2, 1], [12330275321, 49920143, 259233, 2873, 23, 1, 3, 7, 17, 21]),
      (25454513152887, [3, 2, 2, 2, 1, 1], [50206140341, 1689421461, 9143351, 134113, 3549, 169, 1, 7, 13, 21]),
      (27309697964441529, [3, 3, 1, 2, 2, 2], [13048111784253, 654234194103, 7883290779, 14463527, 119301, 931, 3, 7, 17, 21]),
      (10297099232494347, [3, 3, 1, 2, 3, 1], [1305247716123, 37857121653, 229756683, 1371097, 5681, 23, 1, 7, 17, 21]),
      (8506299365973591, [3, 3, 1, 3, 2, 1], [2025791704209, 95397393273, 1060068919, 6916399, 128877, 1083, 19, 1, 17, 21]),
      (5820099566192457, [3, 4, 1, 2, 2, 1], [218332879401, 1981999383, 5551819, 156009, 1183, 49, 1, 7, 13, 21]),
      (14705221980853131, [4, 2, 1, 2, 2, 2], [5372751911163, 149211307427, 1974440741, 22205281, 4209, 23, 1, 7, 13, 17]),
      (5544591894420033, [4, 2, 1, 2, 3, 1], [22261447299, 458516569, 6898073, 13481, 299, 1, 13, 39]),
      (4580315043216549, [4, 2, 1, 3, 2, 1], [557826701159, 6062041713, 66615843, 512601, 183, 1, 3, 39]),
      (3133899766411323, [4, 3, 1, 2, 2, 1], [2025791704209, 126148201361, 2574453089, 13141947, 58121, 343, 3, 7, 13, 21])]

  | 19, 23, 67 => [

      (643039422436047, [3, 2, 2, 2, 2, 1], [1644602103417, 126507854109, 9327116929, 160770989, 2783937, 8619, 247, 19, 3, 7, 13, 17]),
      (605044180040804049, [3, 2, 3, 3, 1, 2], [144092445830151, 4463919994989, 42618292171, 785763069, 25601303, 29393, 741, 23, 19, 1, 3, 39]),
      (24351623345295519, [3, 3, 2, 2, 1, 2], [9744547156981, 633546409587, 12784353281, 58732401, 402339, 2261, 69, 1, 3, 39]),
      (6905684232247983, [3, 3, 2, 3, 1, 1], [1808244103757, 14630159999, 259018851, 300713, 663, 13, 17, 21]),
      (6178770102537669, [3, 3, 3, 2, 1, 1], [2257497297237, 33758790247, 660666461, 23854519, 229957, 6137, 67, 7, 13, 17]),
      (4724941843117041, [3, 4, 2, 2, 1, 1], [246617351799, 808269709, 948787, 1911, 69, 1, 3, 39]),
      (13112412570543741, [4, 2, 2, 2, 1, 2], [3878264587561, 59612442981, 126188671, 2847929, 1407, 119, 1, 7, 13, 21]),
      (3718445355825837, [4, 2, 2, 3, 1, 1], [500531074953, 11187769411, 77664457, 1185163, 22477, 147, 1, 7, 13, 17]),
      (3327030055212591, [4, 2, 3, 2, 1, 1], [792338665209, 21325885399, 7422863, 8911, 69, 1, 7, 39]),
      (2544199453986099, [4, 3, 2, 2, 1, 1], [1651005486039, 132793958661, 2228077579, 17028921, 110789, 637, 19, 7, 13, 17]),
      (80682054800510432451, [4, 3, 3, 1, 3, 2], [3620139758626573, 2495249228953, 13090143157, 12653151, 3211, 1, 13, 39]),
      (417441935706988759203, [5, 3, 4, 1, 2, 2], [4998047625231843, 94723310623123, 165756230731, 2006955587, 5789537, 5831, 69, 23, 1, 3, 7, 39]),
      (319220303775932580567, [5, 4, 3, 1, 2, 2], [16661637025728513, 661458023866367, 11717197861187, 7421920779, 37443471, 126293, 969, 49, 1, 7, 13, 17]),
      (171887855879348312613, [6, 3, 3, 1, 2, 2], [722876975559011, 4886363438463, 2066864709, 6944483, 103649, 399, 23, 7, 13, 17])]

  | 19, 23, 71 => [

      (681429835715811, [3, 2, 2, 2, 2, 1], [738277178457, 17728486503, 206271429, 112677, 867, 1, 3, 7, 13, 21]),
      (61829476888905787971, [4, 3, 3, 3, 1, 2], [5709620176277199, 153675077208289, 405610344321, 1499097621, 7730093, 38437, 57, 1, 3, 7, 13, 17])]

  | 19, 23, 73 => [

      (700625042355693, [3, 2, 2, 2, 2, 1], [243865312341, 149404619, 2989441, 48841, 529, 1, 3, 39])]

  | 19, 23, 79 => [

      (251514399100637728419, [3, 3, 3, 3, 2, 2], [27407039239472347, 486515489458089, 117876188157, 90559833, 64239, 437, 23, 7, 13, 17]),
      (951934244697350389839, [3, 4, 3, 3, 3, 1], [15121828798547289, 434492826811771, 6158423917191, 23338894397, 277784777, 1255501, 9177, 169, 1, 3, 7, 39]),
      (5450776451097412071, [4, 3, 2, 2, 2, 2], [898134198566059, 4557242476059, 88968567363, 201303613, 391989, 2527, 119, 1, 3, 7, 17, 21]),
      (1586934916142284527, [4, 3, 2, 2, 3, 1], [10172072868503, 24886466969, 45711419, 366639, 1343, 23, 1, 3, 7, 39]),
      (1310946235074061131, [4, 3, 2, 3, 2, 1], [159657317631721, 4709382995499, 95170742303, 17332133, 39767, 273, 1, 7, 13, 21]),
      (1172951894539949433, [4, 3, 3, 2, 2, 1], [263052678748587, 9472811146071, 43428069321, 80448641, 23667, 741, 69, 7, 13, 17]),
      (948015811994711437887, [5, 2, 3, 3, 2, 2], [81634014638311499, 408267279686721, 7454934215547, 24127412673, 83732259, 516971, 6877, 23, 19, 7, 13, 17]),
      (6278742494302082259, [5, 4, 2, 2, 2, 1], [97740352345181, 1627275303381, 16957492279, 37289343, 6137, 79, 1, 7, 13, 21])]

  | 19, 29, 31 => [

      (5556318305811, [2, 1, 2, 2, 1, 2], [9433477599, 281375313, 3055143, 79781, 969, 93, 3, 7, 13, 17]),
      (5197846157049, [2, 1, 2, 2, 2, 1], [10543298493, 16607227, 458983, 4123, 31, 1, 13, 39]),
      (3405485413239, [2, 1, 2, 3, 1, 1], [31832619, 116603, 1767, 93, 3, 7, 13, 17]),
      (3047013264477, [2, 1, 3, 2, 1, 1], [340106403, 14228473, 38437, 93, 3, 7, 13, 17]),
      (223628910141, [2, 2, 1, 1, 1, 2], [197726711, 9257313, 60333, 899, 19, 1, 3, 39]),
      (209201238519, [2, 2, 1, 1, 2, 1], [251141943, 1607151, 51243, 663, 1, 7, 13, 21]),
      (137062880409, [2, 2, 1, 2, 1, 1], [554910447, 16551489, 240149, 1209, 169, 1, 17, 21]),
      (122635208787, [2, 2, 2, 1, 1, 1], [604114329, 60620469, 2783937, 8959, 289, 1, 3, 39]),
      (2287895772981, [3, 1, 1, 2, 1, 2], [513096159, 11324703, 1131, 1, 3, 7, 13, 21]),
      (2140289594079, [3, 1, 1, 2, 2, 1], [946611939, 140043813, 8420933, 77469, 49, 1, 17, 21]),
      (2047064638983, [3, 1, 2, 1, 1, 2], [2762570363, 304305729, 1232007, 53599, 289, 1, 7, 39]),
      (1914995952597, [3, 1, 2, 1, 2, 1], [3251266473, 158224899, 1901501, 88179, 5491, 221, 1, 7, 13, 21]),
      (1254652520667, [3, 1, 2, 2, 1, 1], [5781808851, 165499607, 5966779, 51243, 147, 1, 17, 21]),
      (50496850677, [3, 2, 1, 1, 1, 1], [184970149, 12247599, 748867, 11687, 273, 31, 3, 7, 13, 17]),
      (462240402351, [4, 1, 2, 1, 1, 1], [89115173, 2081667, 4641, 147, 31, 1, 17, 21])]

  | 19, 29, 37 => [

      (2781050057331, [2, 2, 2, 2, 1, 1], [1473794413, 3497767, 55419, 777, 37, 1, 3, 7, 13, 21]),
      (34709407539214317, [2, 3, 3, 1, 2, 2], [7478863938637, 90836404113, 662312469, 12063727, 4263, 119, 1, 7, 13, 17]),
      (28480089750852971049, [2, 4, 2, 1, 3, 3], [485453317041147, 3040856766259, 22136602683, 103005669, 658489, 15379, 221, 1, 3, 13, 17, 21]),
      (42370115579337, [3, 2, 1, 2, 1, 2], [16954828163, 1419862457, 19274151, 373737, 6517, 259, 1, 7, 13, 21]),
      (33209009508129, [3, 2, 1, 2, 2, 1], [42740037977, 758698899, 7612787, 28101, 1131, 1, 7, 39]),
      (1024597389543, [3, 2, 2, 1, 1, 1], [272716899, 15194753, 188993, 221, 3, 7, 17, 21]),
      (282849149948547, [3, 3, 1, 3, 1, 1], [35726809391, 730210299, 1440257, 41847, 1073, 1, 17, 21]),
      (152303388433833, [4, 2, 1, 3, 1, 1], [380118921, 6434337, 92463, 169, 3, 7, 13, 21]),
      (104207581559991, [4, 3, 1, 2, 1, 1], [57477982107, 1589281239, 4829097, 9633, 273, 29, 3, 7, 13, 17])]

  | 19, 29, 41 => [

      (26246279200559717481, [2, 3, 2, 3, 3, 2], [1161802452328791, 2059555664621, 32485343163, 15069223, 251617, 3567, 19, 7, 13, 17]),
      (705029361973655859231, [2, 3, 2, 4, 2, 3], [5629920880735739, 21962292469221, 155311348101, 690334589, 1607151, 1189, 221, 1, 7, 39]),
      (809776309273167327, [2, 3, 3, 2, 2, 2], [57516606951713, 849999117513, 5311349797, 72717313, 1281189, 6137, 41, 1, 3, 39]),
      (11765573434733666457, [2, 4, 2, 3, 2, 2], [344496045288369, 6188462740187, 10968766367, 30535869, 89167, 203, 3, 7, 13, 21]),
      (21571928823081, [3, 2, 2, 2, 1, 1], [8536576503, 7129941, 22591, 741, 19, 1, 3, 39]),
      (122845322459396901, [4, 3, 2, 1, 2, 2], [18638343568411, 163017582231, 4276946037, 15666469, 63713, 1681, 19, 7, 13, 17])]

  | 19, 29, 43 => [

      (656102322984927, [3, 2, 2, 2, 2, 1], [311391705261, 1919061921, 3791697, 53067, 559, 1, 3, 7, 13, 17]),
      (12646937880985317, [3, 3, 2, 2, 1, 2], [977125695819, 93335151, 427721, 10621, 3, 13, 17, 21]),
      (129387902936234397, [4, 2, 2, 3, 1, 2], [29017246677783, 369881572333, 8236829783, 52976301, 541671, 3549, 147, 1, 17, 21]),
      (115768123679788671, [4, 2, 3, 2, 1, 2], [36053604384861, 2616406167193, 10316560891, 72284849, 173901, 507, 19, 7, 13, 17]),
      (39117272980722027, [4, 3, 2, 3, 1, 1], [420078318933, 5670753699, 40965197, 69629, 399, 49, 3, 7, 13, 17]),
      (34999665298540761, [4, 3, 3, 2, 1, 1], [4060757083019, 61730091059, 635304943, 2456909, 29841, 663, 3, 7, 13, 21]),
      (47669227397560041, [5, 2, 2, 2, 1, 2], [2479285764683, 42765212217, 398208251, 2104991, 11739, 57, 19, 1, 3, 7, 13, 17])]

  | 19, 29, 47 => [

]

  | 19, 31, 37 => [

      (2008404633356459247, [2, 2, 2, 3, 3, 2], [7516793855123, 29570943493, 122351637, 919191, 169, 1, 13, 39]),
      (57967536107062491, [2, 2, 3, 2, 2, 2], [2578971219783, 69815422803, 583698791, 849927, 20553, 777, 19, 1, 3, 7, 13, 21]),
      (44328115846577199, [2, 3, 2, 2, 2, 2], [21912069128313, 387622450761, 1830511839, 14902251, 116467, 777, 37, 7, 13, 17]),
      (20809926291063, [3, 2, 2, 2, 1, 1], [24981904311, 652369237, 5208749, 56203, 931, 1, 3, 39]),
      (16331411101370547, [3, 3, 2, 1, 2, 2], [3976481884921, 156465611211, 38432121, 447811, 2793, 1, 3, 7, 17, 21]),
      (8793836746891833, [4, 2, 2, 1, 2, 2], [1095259278477, 18867290897, 80394377, 617253, 5491, 273, 1, 7, 17, 21]),
      (89821800386296751409, [4, 3, 1, 3, 2, 3], [1151074550335073, 2690955857863, 21262514091, 14187243, 114359, 507, 1, 7, 17, 21]),
      (75256103026356737667, [4, 3, 1, 3, 3, 2], [2914305194065629, 50620685753001, 8327301437, 12435367, 12369, 19, 3, 7, 13, 21]),
      (27680859037844624703, [4, 3, 4, 1, 3, 1], [433400539194987, 7292148995963, 221283283767, 199464447, 876603, 3549, 37, 1, 3, 7, 13, 17]),
      (31559010946536696441, [4, 4, 1, 3, 2, 2], [1222127984608167, 10691094894753, 135067282441, 983840767, 280497, 931, 1, 7, 13, 21]),
      (21167715734822360067, [4, 4, 3, 1, 3, 1], [1210067783388919, 18328915043907, 4687286149, 45629241, 77469, 1209, 133, 1, 17, 21]),
      (11608102177160649069, [4, 4, 4, 1, 2, 1], [177550928848111, 3513221581051, 8386829997, 37736517, 60333, 2109, 19, 1, 3, 7, 13, 21]),
      (16993313586596682699, [5, 3, 1, 3, 2, 2], [1286495085668611, 12296948929923, 22295510727, 107802903, 1408701, 4693, 169, 37, 1, 7, 13, 17]),
      (367677444525450423, [5, 3, 3, 1, 2, 1], [10691094894753, 494119050789, 615250077, 1430247, 9139, 111, 1, 7, 13, 17])]

  | 19, 31, 41 => [

      (381014564767475457, [3, 3, 2, 2, 2, 2], [39553053541729, 1227483512619, 4780116159, 13333593, 48841, 93, 1, 13, 17, 21]),
      (8411629237558881243, [4, 2, 2, 2, 2, 3], [73554588948477, 2105440680889, 26038876591, 186236309, 3107923, 931, 1, 7, 13, 21]),
      (6360012350349398013, [4, 2, 2, 2, 3, 2], [282956459952369, 7337677110933, 84482670909, 558708927, 809627, 3757, 19, 1, 3, 7, 13, 17]),
      (3898072085698018137, [4, 2, 2, 3, 2, 2], [945445570142619, 55614445302507, 604268038563, 4969568877, 22486737, 67431, 1581, 13, 17, 21]),
      (3487748708256121491, [4, 2, 3, 2, 2, 2], [1248746404674587, 20258881082349, 178973092949, 1179461309, 9493939, 9061, 147, 7, 13, 17]),
      (38315196354543934371, [4, 3, 2, 3, 3, 1], [50844839244801, 49394533643, 304204953, 3337243, 70889, 403, 57, 31, 1, 7, 13, 17]),
      (1105871541642184863, [4, 3, 3, 2, 2, 1], [45793678481187, 2039288603261, 23797366411, 50820497, 154037, 3211, 31, 1, 17, 21]),
      (16067662987389391833, [4, 4, 2, 3, 2, 1], [15954434366689, 90822207021, 525836571, 530621, 507, 1, 3, 7, 13, 21]),
      (1436131821046638261, [5, 2, 2, 2, 2, 2], [118659160625187, 94421808663, 326279681, 1101957, 9633, 41, 3, 7, 13, 21]),
      (8651818531671210987, [5, 3, 2, 3, 2, 1], [331271529336111, 617221374861, 150573913, 462111, 3757, 31, 1, 7, 13, 21])]

  | 23, 29, 31 => [

      (21486960112962981, [3, 2, 2, 2, 2, 2], [19065625654803, 387718293599, 45352859097, 20892963, 338923, 961, 49, 1, 3, 39]),
      (153181231773058671, [3, 3, 3, 2, 2, 1], [17665924550001, 78494861991, 508701557, 1916291, 12121, 651, 1, 7, 17, 21]),
      (116750509168272958797, [3, 3, 3, 3, 1, 3], [6320062207993989, 170390691627429, 4602047571849, 9774410763, 76277453, 199433, 1421, 31, 1, 7, 13, 17]),
      (64024472769698074179, [3, 3, 4, 3, 1, 2], [844616608441593, 439484411723, 4628650299, 48560291, 184093, 3549, 49, 1, 3, 7, 13, 21]),
      (78131438864952455073, [3, 4, 2, 3, 3, 1], [2618258063233553, 15934456984173, 272360523539, 1637544363, 476749, 6877, 529, 31, 3, 7, 13, 17]),
      (48959890941533821431, [3, 4, 3, 3, 1, 2], [2650348667868447, 56994589159053, 246831959153, 5524666953, 297381, 6069, 31, 13, 17, 21]),
      (2391983849994685401, [4, 2, 3, 2, 3, 1], [163264203808251, 977993705143, 1293831903, 22938797, 62951, 507, 1, 7, 17, 21]),
      (1897090639650957387, [4, 2, 3, 3, 2, 1], [276907114238937, 1440493191319, 10682732697, 105101191, 2771431, 42891, 299, 23, 1, 7, 13, 17]),
      (1402197429307229373, [4, 2, 4, 2, 2, 1], [16829667766569, 28144321933, 92752527, 250563, 217, 7, 13, 17]),
      (67424598975159699, [4, 3, 2, 2, 1, 2], [10738111000981, 346390677451, 705111771, 1337973, 8993, 169, 23, 1, 3, 7, 13, 17]),
      (63074624847730041, [4, 3, 2, 2, 2, 1], [26270147791641, 1854208920473, 61496561581, 241114497, 426387, 7203, 299, 31, 1, 7, 17, 21]),
      (577375412067682683, [5, 2, 3, 2, 2, 1], [52810336784751, 12737586277, 250097421, 5975653, 50421, 1183, 3, 7, 17, 21]),
      (440059611480413460081, [5, 2, 3, 3, 1, 3], [13545714023468263, 218785680965397, 5360160741, 33049751, 42483, 1131, 31, 1, 3, 7, 13, 17])]

  | _, _, _ => []

def numericalCertificate (r s t : Nat) : Bool :=
  let cs := candidates r s t
  let ps := [7, 13, 17, r, s, t]
  cover (cs.map Prod.fst) ps 3 4 &&
    cs.all (fun c => validDelta c.1 ((3, 1) :: ps.zip c.2.1) c.2.2)


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_29 : numericalCertificate 19 23 29 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_31 : numericalCertificate 19 23 31 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_37 : numericalCertificate 19 23 37 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_41 : numericalCertificate 19 23 41 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_43 : numericalCertificate 19 23 43 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_47 : numericalCertificate 19 23 47 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_53 : numericalCertificate 19 23 53 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_59 : numericalCertificate 19 23 59 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_61 : numericalCertificate 19 23 61 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_67 : numericalCertificate 19 23 67 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_71 : numericalCertificate 19 23 71 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_73 : numericalCertificate 19 23 73 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_23_79 : numericalCertificate 19 23 79 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_29_31 : numericalCertificate 19 29 31 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_29_37 : numericalCertificate 19 29 37 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_29_41 : numericalCertificate 19 29 41 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_29_43 : numericalCertificate 19 29 43 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_29_47 : numericalCertificate 19 29 47 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_31_37 : numericalCertificate 19 31 37 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_19_31_41 : numericalCertificate 19 31 41 = true := by
  decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem checked_23_29_31 : numericalCertificate 23 29 31 = true := by
  decide


private theorem finish {n r s t : Nat}
    (hsize : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hs : n.primeFactors.sort = [3, 7, 13, 17, r, s, t])
    (he3 : n.factorization 3 = 1)
    (hc : numericalCertificate r s t = true) : n.Pseudoperfect := by
  have hn : n ≠ 0 := ho.pos.ne'
  obtain ⟨hp, hsig, hf⟩ := setup_three_one hn hsize hs he3
  have hf' : ∀ p ∈ [7, 13, 17, r, s, t], 1 < p ∧ 0 < n.factorization p := by
    intro p hmem
    have hsorted : p ∈ n.primeFactors.sort := by simp [hs, hmem]
    have hprime := Nat.prime_of_mem_primeFactors (by simpa using hsorted)
    exact ⟨hprime.one_lt, (hf p hmem).2.1⟩
  have hbounded : 3 * ([7, 13, 17, r, s, t].map fun p =>
      p ^ n.factorization p).prod < 10 ^ 21 := by
    simpa only [← hp] using hsize
  simp only [numericalCertificate, Bool.and_eq_true] at hc
  have hr := cover_sound ((candidates r s t).map Prod.fst)
    [7, 13, 17, r, s, t] 3 4 n.factorization (by decide) hc.1 hf' hbounded
  rcases hr with hr | ⟨m, hm, hd⟩
  · have hr' : (∑ d ∈ n.divisors, d) ≤ 2 * n := by
      simpa only [← hp, sigmaPow, ← hsig] using hr
    exact (not_lt_of_ge hr' (Nat.abundant_iff_sum_divisors.mp ha)).elim
  · obtain ⟨c, hcm, hce⟩ := List.mem_map.mp hm
    have hv := List.all_eq_true.mp hc.2 c hcm
    have hcp := validDelta_sound hv
    apply OddCertificate.pseudoperfect_of_dvd hcp
    · simpa only [← hp, hce] using hd
    · exact ho.pos

end H2Work

set_option maxHeartbeats 10000000 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro n r s t hsize ho ha hprimitive hs he3 hcases hseven
  have ht : t.Prime := Nat.prime_of_mem_primeFactors (by
    have hm : t ∈ n.primeFactors.sort := by simp [hs]
    simpa using hm)
  have hst : s < t := by
    have hh := n.primeFactors.sortedLT_sort.pairwise.drop (i := 5)
    simpa [hs] using hh
  rcases hcases with ⟨rfl, rfl, hbound⟩ | ⟨rfl, rfl, hbound⟩ |
    ⟨rfl, rfl, hbound⟩ | ⟨rfl, rfl, rfl⟩
  · have hts : t = 29 ∨ t = 31 ∨ t = 37 ∨ t = 41 ∨ t = 43 ∨ t = 47 ∨ t = 53 ∨ t = 59 ∨ t = 61 ∨ t = 67 ∨ t = 71 ∨ t = 73 ∨ t = 79 := by
      interval_cases t <;> norm_num at ht <;> norm_num
    rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_29
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_31
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_37
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_41
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_43
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_47
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_53
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_59
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_61
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_67
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_71
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_73
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_23_79
  · have hts : t = 31 ∨ t = 37 ∨ t = 41 ∨ t = 43 ∨ t = 47 := by
      interval_cases t <;> norm_num at ht <;> norm_num
    rcases hts with rfl | rfl | rfl | rfl | rfl
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_29_31
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_29_37
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_29_41
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_29_43
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_29_47
  · have hts : t = 37 ∨ t = 41 := by
      interval_cases t <;> norm_num at ht <;> norm_num
    rcases hts with rfl | rfl
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_31_37
    · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_19_31_41
  · exact H2Work.finish hsize ho ha hs he3 H2Work.checked_23_29_31
