import OMAReductions.R_oeis_a176187_R2
import Mathlib

/-!
Weighted multiplicative orders at odd moduli.

The weight is the least common multiple with four.
The proof uses Euler's theorem, coprime factorization,
and the supplementary quadratic reciprocity law for two.
-/

open OMA.S_oeis_a176187

private def orbitWeight (n : ℕ) : ℕ :=
  if n % 4 = 0 then n
  else if n % 2 = 0 then 2 * n
  else 4 * n

private theorem orbitWeight_eq_lcm (n : ℕ) :
    orbitWeight n = Nat.lcm n 4 := by
  have hg := Nat.gcd_mul_lcm n 4
  rw [Nat.gcd_comm n 4, Nat.gcd_rec 4 n] at hg
  have hc :
      n % 4 = 0 ∨ n % 4 = 1 ∨
      n % 4 = 2 ∨ n % 4 = 3 := by
    omega
  rcases hc with h | h | h | h
  · have h0 : Nat.gcd 0 4 = 4 := by decide
    rw [h, h0] at hg
    simp [orbitWeight, h] <;> omega
  · have h1 : Nat.gcd 1 4 = 1 := by decide
    rw [h, h1] at hg
    have hodd : n % 2 = 1 := by omega
    simp [orbitWeight, h, hodd] <;> omega
  · have h2 : Nat.gcd 2 4 = 2 := by decide
    rw [h, h2] at hg
    have heven : n % 2 = 0 := by omega
    simp [orbitWeight, h, heven] <;> omega
  · have h3 : Nat.gcd 3 4 = 1 := by decide
    rw [h, h3] at hg
    have hodd : n % 2 = 1 := by omega
    simp [orbitWeight, h, hodd] <;> omega

private theorem le_orbitWeight (n : ℕ) :
    n ≤ orbitWeight n := by
  unfold orbitWeight
  split_ifs <;> omega

private theorem orbitWeight_le_of_dvd
    {d B : ℕ} (hd : d ∣ B)
    (h4 : 4 ∣ B) (hB : 0 < B) :
    orbitWeight d ≤ B := by
  rw [orbitWeight_eq_lcm]
  exact Nat.le_of_dvd hB (Nat.lcm_dvd hd h4)

private theorem odd_coprime_two
    {m : ℕ} (hm : m % 2 = 1) :
    Nat.Coprime 2 m := by
  change Nat.gcd 2 m = 1
  rw [Nat.gcd_rec 2 m, hm]
  decide

private theorem euler_modEq
    {m : ℕ} (hm : m % 2 = 1) :
    Nat.ModEq m (2 ^ m.totient) 1 := by
  exact Nat.ModEq.pow_totient
    (odd_coprime_two hm)

private theorem order_dvd_of_modEq
    {m d : ℕ}
    (h : Nat.ModEq m (2 ^ d) 1) :
    orderOf (2 : ZMod m) ∣ d := by
  apply orderOf_dvd_of_pow_eq_one
  have h' :=
    (ZMod.natCast_eq_natCast_iff
      (2 ^ d) 1 m).2 h
  simpa using h'

private theorem odd_mul_factors
    {a b : ℕ}
    (h : (a * b) % 2 = 1) :
    a % 2 = 1 ∧ b % 2 = 1 := by
  have hh := Nat.mul_mod a b 2
  rw [h] at hh
  constructor
  · by_contra h'
    have hz : a % 2 = 0 := by omega
    simp [hz] at hh
  · by_contra h'
    have hz : b % 2 = 0 := by omega
    simp [hz] at hh

private theorem odd_pow_base
    {p e : ℕ} (he : 0 < e)
    (h : p ^ e % 2 = 1) :
    p % 2 = 1 := by
  have hh := Nat.pow_mod p e 2
  rw [h] at hh
  by_contra hp
  have hz : p % 2 = 0 := by omega
  simp [hz, he.ne'] at hh

private theorem odd_pow_mod_eight
    (p e : ℕ) (hp : p % 2 = 1) :
    p ^ e % 8 =
      if e % 2 = 0 then 1 else p % 8 := by
  have hs :
      (p % 8 * (p % 8)) % 8 = 1 := by
    have hc :
        p % 8 = 1 ∨ p % 8 = 3 ∨
        p % 8 = 5 ∨ p % 8 = 7 := by
      omega
    rcases hc with h | h | h | h <;>
      norm_num [h]
  induction e with
  | zero =>
      simp
  | succ e ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases he : e % 2 = 0
      · have hn : (e + 1) % 2 ≠ 0 := by
          omega
        simp [he, hn]
      · have hn : (e + 1) % 2 = 0 := by
          omega
        simp [he, hn, hs]

private theorem prime_or_coprime_product
    (m : ℕ) :
    1 < m →
      (∃ p e : ℕ,
        p.Prime ∧ 0 < e ∧ m = p ^ e) ∨
      (∃ a b : ℕ,
        1 < a ∧ 1 < b ∧
        a.Coprime b ∧ m = a * b) := by
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun k =>
      1 < k →
        (∃ p e : ℕ,
          p.Prime ∧ 0 < e ∧ k = p ^ e) ∨
        (∃ a b : ℕ,
          1 < a ∧ 1 < b ∧
          a.Coprime b ∧ k = a * b))
    ?_ ?_ ?_ ?_ m
  · intro p e hp he _
    exact Or.inl ⟨p, e, hp, he, rfl⟩
  · omega
  · omega
  · intro a b ha hb hab _ _ _
    exact Or.inr ⟨a, b, ha, hb, hab, rfl⟩

private theorem prime_pow_totient_four
    {p e : ℕ} (hp : p.Prime)
    (he : 0 < e) (hp4 : p % 4 = 1) :
    4 ∣ (p ^ e).totient := by
  rw [Nat.totient_prime_pow hp he]
  have h : p - 1 = 4 * (p / 4) := by
    omega
  rw [h]
  exact ⟨p ^ (e - 1) * (p / 4), by ring⟩

private theorem odd_composite_totient_four
    {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hab : a.Coprime b)
    (hodd : (a * b) % 2 = 1) :
    4 ∣ (a * b).totient := by
  obtain ⟨hao, hbo⟩ := odd_mul_factors hodd
  obtain ⟨x, hx⟩ :=
    Nat.totient_even (show 2 < a by omega)
  obtain ⟨y, hy⟩ :=
    Nat.totient_even (show 2 < b by omega)
  rw [Nat.totient_mul hab, hx, hy]
  exact ⟨x * y, by ring⟩

private theorem small_totient_shape
    (m : ℕ) (hm : 1 < m)
    (hodd : m % 2 = 1)
    (h4 : ¬ 4 ∣ m.totient) :
    ∃ p e : ℕ,
      p.Prime ∧ p % 4 = 3 ∧
      0 < e ∧ m = p ^ e := by
  rcases prime_or_coprime_product m hm with
    ⟨p, e, hp, he, hme⟩ |
    ⟨a, b, ha, hb, hab, hme⟩
  · have hpo : p % 2 = 1 := by
      apply odd_pow_base he
      simpa only [hme] using hodd
    refine ⟨p, e, hp, ?_, he, hme⟩
    by_contra hp3
    have hp1 : p % 4 = 1 := by omega
    apply h4
    rw [hme]
    exact prime_pow_totient_four hp he hp1
  · exfalso
    apply h4
    rw [hme]
    apply odd_composite_totient_four ha hb hab
    simpa only [hme] using hodd

private theorem prime_half_order
    {p e : ℕ} (hp : p.Prime)
    (he : 0 < e) (hp8 : p % 8 = 1) :
    orderOf (2 : ZMod (p ^ e)) ∣
      (p / 2) * p ^ (e - 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 p).1
        (by simpa using hz)
    have hle :=
      Nat.le_of_dvd (by decide : 0 < 2) hd
    have hge := hp.two_le
    omega
  have hsq : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff hp2).2
      (Or.inl hp8)
  have hz :
      (2 : ZMod p) ^ (p / 2) = 1 :=
    (ZMod.euler_criterion p htwo).1 hsq
  have hbase :
      Nat.ModEq p (2 ^ (p / 2)) 1 := by
    apply (ZMod.natCast_eq_natCast_iff
      (2 ^ (p / 2)) 1 p).1
    simpa using hz
  have hpositive : 0 < (2 : ℕ) ^ (p / 2) := by
    positivity
  have hle : 1 ≤ (2 : ℕ) ^ (p / 2) := by
    omega
  obtain ⟨x, hx⟩ :=
    (Nat.modEq_iff_exists_eq_add hle).1
      hbase.symm
  have hdiv : p * p * (1 : ℕ) ∣ p ^ p := by
    simpa only [mul_one, pow_two] using
      (pow_dvd_pow p hp.two_le :
        p ^ 2 ∣ p ^ p)
  obtain ⟨y, hy⟩ :=
    ZMod.exists_one_add_mul_pow_prime_pow_eq
      (R := ℕ) (u := p) (v := 1)
      hp (one_dvd p) hdiv x (e - 1)
  have heq : e - 1 + 1 = e := by omega
  have hy' :
      (1 + p * x) ^ (p ^ (e - 1)) =
        1 + p ^ (e - 1) * p * (x + y) := by
    simpa only [Nat.cast_id, one_mul] using hy
  have hpPow : p ^ (e - 1) * p = p ^ e := by
    calc
      p ^ (e - 1) * p =
          p ^ (e - 1 + 1) :=
        (Nat.pow_succ p (e - 1)).symm
      _ = p ^ e :=
        congrArg (fun k : ℕ => p ^ k) heq
  have hpow :
      2 ^ ((p / 2) * p ^ (e - 1)) =
        1 + p ^ e * (x + y) := by
    rw [pow_mul, hx, hy', hpPow]
  apply order_dvd_of_modEq
  rw [hpow]
  exact
    ((Nat.modEq_iff_exists_eq_add
      (show 1 ≤ 1 + p ^ e * (x + y) by omega)).2
        ⟨x + y, rfl⟩).symm

private theorem distinct_prime_bases
    {p q a b : ℕ}
    (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b)
    (h : Nat.Coprime (p ^ a) (q ^ b)) :
    p ≠ q := by
  intro heq
  subst q
  have hpa : p ∣ p ^ a :=
    dvd_pow_self p ha.ne'
  have hpb : p ∣ p ^ b :=
    dvd_pow_self p hb.ne'
  have hd :
      p ∣ Nat.gcd (p ^ a) (p ^ b) :=
    Nat.dvd_gcd hpa hpb
  change Nat.gcd (p ^ a) (p ^ b) = 1 at h
  rw [h] at hd
  have hl :=
    Nat.le_of_dvd (by decide : 0 < 1) hd
  have hp2 := hp.two_le
  omega

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a176187_R2.H1 := by
  classical
  unfold OMA.R_oeis_a176187_R2.H1
  dsimp only
  intro n hn hg
  change orbitWeight n < orbitWeight (f n) at hg
  let m := 2 * n + 1
  have hm : m = 2 * n + 1 := rfl
  have hmo : m % 2 = 1 := by omega
  have hmgt : 2 < m := by omega
  have hpos : 0 < m.totient :=
    Nat.totient_pos.mpr (by omega)
  have htot : m.totient ≤ 2 * n := by
    have ht := Nat.totient_lt m
      (show 1 < m by omega)
    omega
  have hd : f n ∣ m.totient := by
    change orderOf (2 : ZMod m) ∣ m.totient
    exact order_dvd_of_modEq (euler_modEq hmo)
  have hnEven : n % 2 = 0 := by
    by_contra hne
    have hn4 : n % 4 ≠ 0 := by omega
    have hw : orbitWeight n = 4 * n := by
      simp [orbitWeight, hn4, hne]
    have h4 : 4 ∣ 2 * m.totient := by
      obtain ⟨z, hz⟩ := Nat.totient_even hmgt
      exact ⟨z, by omega⟩
    have hd2 : f n ∣ 2 * m.totient :=
      dvd_trans hd ⟨2, by ring⟩
    have hbound :=
      orbitWeight_le_of_dvd hd2 h4
        (show 0 < 2 * m.totient by omega)
    rw [hw] at hg
    omega
  rcases prime_or_coprime_product m
      (show 1 < m by omega) with
    ⟨p, e, hp, he, hmp⟩ |
    ⟨a, b, ha, hb, hab, hmab⟩
  · have hpo : p % 2 = 1 := by
      apply odd_pow_base he
      simpa only [hmp] using hmo
    by_cases hp8 : p % 8 = 1
    · exfalso
      let B := (p / 2) * p ^ (e - 1)
      have hB2 : 2 * B = m.totient := by
        calc
          2 * B =
              p ^ (e - 1) * (2 * (p / 2)) := by
                dsimp only [B]
                ring
          _ = m.totient := by
            rw [hmp, Nat.totient_prime_pow hp he,
              show 2 * (p / 2) = p - 1 by omega]
      have hB4 : 4 ∣ B := by
        refine ⟨(p / 8) * p ^ (e - 1), ?_⟩
        dsimp only [B]
        rw [show p / 2 = 4 * (p / 8) by omega]
        ring
      have hBpos : 0 < B := by omega
      have hBd : f n ∣ B := by
        change orderOf (2 : ZMod m) ∣ B
        rw [hmp]
        exact prime_half_order hp he hp8
      have hbound :=
        orbitWeight_le_of_dvd hBd hB4 hBpos
      have hwn := le_orbitWeight n
      omega
    · by_cases heven : Even e
      · exact Or.inl ⟨p, e, hp, hp8, he,
          heven, hm.symm.trans hmp⟩
      · exfalso
        have heo : e % 2 ≠ 0 := by
          intro hz
          apply heven
          exact ⟨e / 2, by omega⟩
        have hmod : m % 8 = p % 8 := by
          rw [hmp, odd_pow_mod_eight p e hpo]
          simp [heo]
        have hn4 : n % 4 ≠ 0 := by
          intro hz
          apply hp8
          omega
        have hp4 : p % 4 = 1 := by
          omega
        have h4 : 4 ∣ m.totient := by
          rw [hmp]
          exact prime_pow_totient_four hp he hp4
        have hw : orbitWeight n = 2 * n := by
          simp [orbitWeight, hn4, hnEven]
        have hbound :=
          orbitWeight_le_of_dvd hd h4 hpos
        rw [hw] at hg
        omega
  · have habo : (a * b) % 2 = 1 := by
      simpa only [hmab] using hmo
    obtain ⟨hao, hbo⟩ := odd_mul_factors habo
    by_cases hn4 : n % 4 = 0
    · obtain ⟨x, hx⟩ :=
        Nat.totient_even (show 2 < a by omega)
      obtain ⟨y, hy⟩ :=
        Nat.totient_even (show 2 < b by omega)
      let L := a.totient * y
      have hLalt : L = b.totient * x := by
        dsimp only [L]
        rw [hx, hy]
        ring
      have hL2 : 2 * L = m.totient := by
        rw [hmab, Nat.totient_mul hab, hy]
        dsimp only [L]
        ring
      have hLp : 0 < L := by omega
      have hLa :
          Nat.ModEq a (2 ^ L) 1 := by
        dsimp only [L]
        rw [pow_mul]
        simpa only [one_pow] using
          (euler_modEq hao).pow y
      have hLb :
          Nat.ModEq b (2 ^ L) 1 := by
        rw [hLalt, pow_mul]
        simpa only [one_pow] using
          (euler_modEq hbo).pow x
      have hLd : f n ∣ L := by
        change orderOf (2 : ZMod m) ∣ L
        apply order_dvd_of_modEq
        rw [hmab]
        exact
          (Nat.modEq_and_modEq_iff_modEq_mul
            hab).1 ⟨hLa, hLb⟩
      have hLnot4 : ¬ 4 ∣ L := by
        intro h4
        have hbound :=
          orbitWeight_le_of_dvd hLd h4 hLp
        have hw : orbitWeight n = n := by
          simp [orbitWeight, hn4]
        rw [hw] at hg
        omega
      have ha4 : ¬ 4 ∣ a.totient := by
        intro h4
        apply hLnot4
        exact dvd_trans h4 ⟨y, rfl⟩
      have hb4 : ¬ 4 ∣ b.totient := by
        intro h4
        apply hLnot4
        exact dvd_trans h4 ⟨x, hLalt⟩
      obtain ⟨p, u, hp, hp4, hu, hap⟩ :=
        small_totient_shape a ha hao ha4
      obtain ⟨q, v, hq, hq4, hv, hbq⟩ :=
        small_totient_shape b hb hbo hb4
      have hc :
          Nat.Coprime (p ^ u) (q ^ v) := by
        simpa only [hap, hbq] using hab
      have hpq : p ≠ q :=
        distinct_prime_bases hp hu hv hc
      refine Or.inr ⟨p, q, u, v, hp, hq,
        hpq, hp4, hq4, hu, hv, hn4, ?_⟩
      calc
        2 * n + 1 = m := hm.symm
        _ = a * b := hmab
        _ = p ^ u * q ^ v := by rw [hap, hbq]
    · exfalso
      have h4 : 4 ∣ m.totient := by
        rw [hmab]
        exact odd_composite_totient_four
          ha hb hab habo
      have hbound :=
        orbitWeight_le_of_dvd hd h4 hpos
      have hw : orbitWeight n = 2 * n := by
        simp [orbitWeight, hn4, hnEven]
      rw [hw] at hg
      omega
