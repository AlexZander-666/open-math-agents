import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R2
import Mathlib

/-!
An elementary bound for the contribution of proper prime powers
in intervals of length twice the natural square root.
-/

open Filter
open scoped BigOperators

private theorem oma_pow_interval_exclusion
    {p a b e : ℕ}
    (ha : 1 ≤ a)
    (hab : a < b)
    (he : 2 ≤ e)
    (hlo : p < a ^ e)
    (hhi : b ^ e ≤ p + 2 * p.sqrt) : False := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, e = d + 2 :=
    ⟨e - 2, by omega⟩
  rw [hd] at hlo hhi
  have hpow : 1 ≤ a ^ d := by
    simpa using Nat.pow_le_pow_left ha d
  have hpowsq : a ^ d ≤ (a ^ d) ^ 2 := by
    simpa only [pow_two, mul_one] using
      Nat.mul_le_mul_left (a ^ d) hpow
  have hsq : a ^ (d + 2) ≤ (a * a ^ d) ^ 2 := by
    rw [pow_add, mul_pow, mul_comm (a ^ d) (a ^ 2)]
    exact Nat.mul_le_mul_left _ hpowsq
  have hroot : p.sqrt < a * a ^ d :=
    Nat.sqrt_lt'.2 (lt_of_lt_of_le hlo hsq)
  have hbase : a + 1 ≤ b := by omega
  have hupper :
      a ^ d * (a + 1) ^ 2 ≤ b ^ d * b ^ 2 :=
    Nat.mul_le_mul
      (Nat.pow_le_pow_left hab.le d)
      (Nat.pow_le_pow_left hbase 2)
  have hgap :
      a ^ (d + 2) + 2 * (a * a ^ d) ≤ b ^ (d + 2) := by
    calc
      a ^ (d + 2) + 2 * (a * a ^ d) =
          a ^ d * a ^ 2 + 2 * (a * a ^ d) := by
            rw [pow_add]
      _ ≤ a ^ d * a ^ 2 + 2 * (a * a ^ d) + a ^ d := by
            omega
      _ = a ^ d * (a + 1) ^ 2 := by ring
      _ ≤ b ^ d * b ^ 2 := hupper
      _ = b ^ (d + 2) := (pow_add b d 2).symm
  omega

private theorem oma_pow_interval_unique
    {p a b e : ℕ}
    (ha : 1 ≤ a)
    (hb : 1 ≤ b)
    (he : 2 ≤ e)
    (hal : p < a ^ e)
    (hau : a ^ e ≤ p + 2 * p.sqrt)
    (hbl : p < b ^ e)
    (hbu : b ^ e ≤ p + 2 * p.sqrt) :
    a ^ e = b ^ e := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact False.elim
      (oma_pow_interval_exclusion ha hab he hal hbu)
  · rw [hab]
  · exact False.elim
      (oma_pow_interval_exclusion hb hab he hbl hau)

set_option maxHeartbeats 2000000 in
private theorem oma_proper_prime_power_mass (p : ℕ)
    (hp : 0 < p) :
    (∑ k ∈ Finset.Ioc p (p + 2 * p.sqrt)
        with ¬ k.Prime, ArithmeticFunction.vonMangoldt k)
      ≤ ((Nat.log 2 (p + 2 * p.sqrt) : ℝ) + 1) *
          Real.log ((p + 2 * p.sqrt : ℕ) : ℝ) := by
  classical
  let M : ℕ := p + 2 * p.sqrt
  let S : Finset ℕ :=
    (Finset.Ioc p M).filter (fun k => ¬ k.Prime)
  let T : Finset ℕ := S.filter IsPrimePow
  have hmemS : ∀ k ∈ S, p < k ∧ k ≤ M := by
    intro k hk
    exact Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
  have hmemT : ∀ k ∈ T, p < k ∧ k ≤ M := by
    intro k hk
    exact hmemS k (Finset.mem_filter.mp hk).1
  have hrepr :
      ∀ k ∈ T, ∃ e : ℕ,
        e ≤ Nat.log 2 M ∧ 2 ≤ e ∧
          ∃ a : ℕ, 1 ≤ a ∧ a ^ e = k := by
    intro k hk
    have hkS : k ∈ S := (Finset.mem_filter.mp hk).1
    have hkp : IsPrimePow k := (Finset.mem_filter.mp hk).2
    have hknp : ¬ k.Prime := (Finset.mem_filter.mp hkS).2
    obtain ⟨e, helog, hepos, a, _, hka, hap⟩ :=
      (isPrimePow_nat_iff_bounded_log k).mp hkp
    have he2 : 2 ≤ e := by
      by_contra! h
      have he1 : e = 1 := by omega
      rw [hka, he1, pow_one] at hknp
      exact hknp hap
    have hlog : Nat.log 2 k ≤ Nat.log 2 M :=
      Nat.log_mono Nat.one_lt_two (le_refl 2) (hmemT k hk).2
    exact ⟨e, helog.trans hlog, he2, a, hap.one_lt.le, hka.symm⟩
  let f : ℕ → ℕ := fun k =>
    if hk : k ∈ T then Classical.choose (hrepr k hk) else 0
  have hf :
      ∀ k ∈ T,
        f k ≤ Nat.log 2 M ∧ 2 ≤ f k ∧
          ∃ a : ℕ, 1 ≤ a ∧ a ^ f k = k := by
    intro k hk
    simpa only [f, dif_pos hk] using
      Classical.choose_spec (hrepr k hk)
  have hcard : T.card ≤ Nat.log 2 M + 1 := by
    calc
      T.card ≤ (Finset.range (Nat.log 2 M + 1)).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro k hk
          have hkT : k ∈ T := hk
          exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le (hf k hkT).1)
        · intro k hk l hl hkl
          have hkT : k ∈ T := hk
          have hlT : l ∈ T := hl
          obtain ⟨_, he, a, ha, hka⟩ := hf k hkT
          obtain ⟨_, _, b, hb, hlb⟩ := hf l hlT
          rw [← hkl] at hlb
          have hki := hmemT k hkT
          have hli := hmemT l hlT
          have heq : a ^ f k = b ^ f k :=
            oma_pow_interval_unique ha hb he
              (by simpa only [hka] using hki.1)
              (by simpa only [hka] using hki.2)
              (by simpa only [hlb] using hli.1)
              (by simpa only [hlb] using hli.2)
          exact hka.symm.trans (heq.trans hlb)
      _ = Nat.log 2 M + 1 := Finset.card_range _
  have hsum :
      (∑ k ∈ T, ArithmeticFunction.vonMangoldt k) =
        ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
    apply Finset.sum_subset
    · exact Finset.filter_subset _ _
    · intro k hkS hkT
      apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      intro hkP
      apply hkT
      exact Finset.mem_filter.mpr ⟨hkS, hkP⟩
  have hcardR :
      (T.card : ℝ) ≤ (Nat.log 2 M : ℝ) + 1 := by
    exact_mod_cast hcard
  change (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) ≤
    ((Nat.log 2 M : ℝ) + 1) * Real.log (M : ℝ)
  rw [← hsum]
  calc
    (∑ k ∈ T, ArithmeticFunction.vonMangoldt k) ≤
        ∑ k ∈ T, Real.log (M : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hi := hmemT k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by
        exact_mod_cast (show 0 < k by omega)
      have hkle : (k : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hi.2
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log hkpos hkle)
    _ = (T.card : ℝ) * Real.log (M : ℝ) := by
      simp [nsmul_eq_mul]
    _ ≤ ((Nat.log 2 M : ℝ) + 1) * Real.log (M : ℝ) :=
      mul_le_mul_of_nonneg_right hcardR
        (Real.log_natCast_nonneg M)

private theorem oma_nat_log_two_le (M : ℕ)
    (hM : 0 < M) :
    (Nat.log 2 M : ℝ) ≤ 2 * Real.log (M : ℝ) := by
  have hpowN : 2 ^ Nat.log 2 M ≤ M :=
    Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 M ≤ (M : ℝ) := by
    exact_mod_cast hpowN
  have hlog := Real.log_le_log
    (show 0 < (2 : ℝ) ^ Nat.log 2 M by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos
      (x := (2 : ℝ)) (by norm_num)
    norm_num at h
    linarith only [h]
  have hmul := mul_le_mul_of_nonneg_left hlog2
    (show 0 ≤ (Nat.log 2 M : ℝ) by positivity)
  linarith only [hlog, hmul]

set_option maxHeartbeats 2000000 in
private theorem oma_explicit_log_bound (p : ℕ)
    (hp : 10000000000000000 ≤ p) :
    ((Nat.log 2 (p + 2 * p.sqrt) : ℝ) + 1) *
        Real.log ((p + 2 * p.sqrt : ℕ) : ℝ)
      ≤ Real.sqrt (p : ℝ) / 2 := by
  let M : ℕ := p + 2 * p.sqrt
  let x : ℝ := Real.sqrt (p : ℝ)
  let y : ℝ := Real.sqrt x
  let z : ℝ := Real.sqrt y
  have hpR : (10000000000000000 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hppos : (0 : ℝ) < (p : ℝ) := by
    linarith only [hpR]
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hxlarge : (100000000 : ℝ) ≤ x := by
    apply Real.le_sqrt_of_sq_le
    norm_num <;> assumption
  have hylarge : (10000 : ℝ) ≤ y := by
    apply Real.le_sqrt_of_sq_le
    norm_num <;> assumption
  have hzlarge : (100 : ℝ) ≤ z := by
    apply Real.le_sqrt_of_sq_le
    norm_num <;> assumption
  have hysq : y ^ 2 = x := Real.sq_sqrt hx0
  have hzsq : z ^ 2 = y := Real.sq_sqrt hy0
  have hxz : x = z ^ 4 := by
    calc
      x = y ^ 2 := hysq.symm
      _ = (z ^ 2) ^ 2 := by rw [hzsq]
      _ = z ^ 4 := by ring
  have hlx : Real.log x = Real.log (p : ℝ) / 2 :=
    Real.log_sqrt hp0
  have hly : Real.log y = Real.log x / 2 :=
    Real.log_sqrt hx0
  have hlz : Real.log z = Real.log y / 2 :=
    Real.log_sqrt hy0
  have hlogp : Real.log (p : ℝ) ≤ 8 * z := by
    linarith only [hlx, hly, hlz, Real.log_le_self hz0]
  have hsqrt := Nat.sqrt_le_self p
  have hMle : M ≤ 4 * p := by
    dsimp [M]
    omega
  have hMpos : 0 < M := by
    dsimp [M]
    omega
  have hMposR : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hMpos
  have hMleR : (M : ℝ) ≤ 4 * (p : ℝ) := by
    exact_mod_cast hMle
  have hlogM : Real.log (M : ℝ) ≤ 12 * z := by
    have h := Real.log_le_log hMposR hMleR
    rw [Real.log_mul
      (show (4 : ℝ) ≠ 0 by norm_num) hppos.ne'] at h
    have hc : Real.log 4 ≤ (4 : ℝ) :=
      Real.log_le_self (by norm_num)
    linarith only [h, hc, hlogp, hzlarge]
  have hlogN := oma_nat_log_two_le M hMpos
  have hfactor : (Nat.log 2 M : ℝ) + 1 ≤ 25 * z := by
    linarith only [hlogN, hlogM, hzlarge]
  have hzsqbig : (600 : ℝ) ≤ z ^ 2 := by
    nlinarith only [hzlarge, sq_nonneg (z - 100)]
  have hquartic : (25 * z) * (12 * z) ≤ x / 2 := by
    have h := mul_nonneg
      (sub_nonneg.mpr hzsqbig) (sq_nonneg z)
    rw [hxz]
    nlinarith only [h]
  change ((Nat.log 2 M : ℝ) + 1) * Real.log (M : ℝ) ≤ x / 2
  calc
    ((Nat.log 2 M : ℝ) + 1) * Real.log (M : ℝ)
        ≤ (25 * z) * (12 * z) :=
      mul_le_mul hfactor hlogM
        (Real.log_natCast_nonneg M) (by positivity)
    _ ≤ x / 2 := hquartic

set_option maxHeartbeats 1000000 in
theorem OMA.solution :
    OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2.H2 := by
  unfold OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2.H2
  filter_upwards [eventually_ge_atTop (10000000000000000 : ℕ)]
    with n hn
  have hinf : (Set.ofPred Nat.Prime).Infinite := by
    first
    | exact Nat.infinite_setOfPred_prime
    | exact Nat.infinite_setOf_prime
  have hnth : n ≤ n.nth Nat.Prime :=
    Nat.le_nth (fun hf => (hinf hf).elim)
  let p := n.nth Nat.Prime
  have hp : 10000000000000000 ≤ p := hn.trans hnth
  have hp0 : 0 < p := by omega
  change
    (∑ k ∈ Finset.Ioc p (p + 2 * p.sqrt)
      with ¬ k.Prime, ArithmeticFunction.vonMangoldt k)
      ≤ Real.sqrt (p : ℝ) / 2
  exact (oma_proper_prime_power_mass p hp0).trans
    (oma_explicit_log_bound p hp)
