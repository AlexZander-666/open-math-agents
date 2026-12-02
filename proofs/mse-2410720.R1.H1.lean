import OMAReductions.R_mse_2410720_R1

private def cover : ℕ → ℕ → ℕ
  | 0, a => a + 1
  | k + 1, a =>
    Nat.lcm (cover k a) (cover k (a + 2 ^ k))

private theorem cover_dvd (k a d : ℕ)
    (h₁ : a < d) (h₂ : d ≤ a + 2 ^ k) :
    d ∣ cover k a := by
  induction k generalizing a with
  | zero =>
    have hh : d ≤ a + 1 := by simpa using h₂
    have he : d = a + 1 := by omega
    subst d
    exact Nat.dvd_refl _
  | succ k ih =>
    change d ∣ Nat.lcm (cover k a) (cover k (a + 2 ^ k))
    by_cases h : d ≤ a + 2 ^ k
    · exact Nat.dvd_trans (ih a h₁ h)
        (Nat.dvd_lcm_left _ _)
    · have hh : d ≤ a + 2 ^ k + 2 ^ k := by
        rw [pow_succ] at h₂
        omega
      exact Nat.dvd_trans
        (ih (a + 2 ^ k) (by omega) hh)
        (Nat.dvd_lcm_right _ _)

private theorem prime_from_cover (b p : ℕ)
    (hp : 2 ≤ p)
    (hb : p < (2 ^ b + 1) ^ 2)
    (hg : Nat.gcd p (cover b 0) = 1) :
    p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro d hd hds hdp
  have hs : Nat.sqrt p < 2 ^ b + 1 :=
    Nat.sqrt_lt'.2 hb
  have hdc : d ∣ cover b 0 :=
    cover_dvd b 0 d (by omega) (by omega)
  have hdg : d ∣ Nat.gcd p (cover b 0) :=
    Nat.dvd_gcd hdp hdc
  rw [hg] at hdg
  have he : d = 1 := Nat.eq_one_of_dvd_one hdg
  omega

private def allCheck (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | k + 1, a =>
    allCheck f k a &&
      allCheck f k (a + 2 ^ k)

private theorem all_sound (f : ℕ → Bool) (k a n : ℕ)
    (h : allCheck f k a = true)
    (ha : a ≤ n) (hn : n < a + 2 ^ k) :
    f n = true := by
  induction k generalizing a with
  | zero =>
    have hh : n < a + 1 := by simpa using hn
    have he : n = a := by omega
    subst n
    exact h
  | succ k ih =>
    have hh :
        allCheck f k a = true ∧
        allCheck f k (a + 2 ^ k) = true :=
      Bool.and_eq_true_iff.mp h
    have hn' : n < a + 2 ^ k + 2 ^ k := by
      rw [pow_succ] at hn
      omega
    by_cases hl : n < a + 2 ^ k
    · exact ih a hh.1 ha hl
    · exact ih (a + 2 ^ k) hh.2 (by omega) hn'

private def anyCheck (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | k + 1, a =>
    anyCheck f k a ||
      anyCheck f k (a + 2 ^ k)

private theorem any_sound (f : ℕ → Bool) (k a : ℕ)
    (h : anyCheck f k a = true) :
    ∃ i : ℕ, f i = true := by
  induction k generalizing a with
  | zero =>
    exact ⟨a, h⟩
  | succ k ih =>
    have hh :
        anyCheck f k a = true ∨
        anyCheck f k (a + 2 ^ k) = true :=
      Bool.or_eq_true_iff.mp h
    rcases hh with hl | hr
    · exact ih a hl
    · exact ih (a + 2 ^ k) hr

private def good (M B m i : ℕ) : Bool :=
  let e := i + 1
  let p := m ^ 2 + e ^ 2
  decide
    (0 < e ∧ e < m ∧
      2 ≤ p ∧ p < (B + 1) ^ 2 ∧
      Nat.gcd p M = 1)

private def row (M B m : ℕ) : Bool :=
  anyCheck (good M B m) 7 0

private def block (b k a : ℕ) : Bool :=
  allCheck (row (cover b 0) (2 ^ b)) k a

private theorem block_sound (b k a m : ℕ)
    (h : block b k a = true)
    (ha : a ≤ m) (hm : m < a + 2 ^ k) :
    ∃ e : ℕ, 0 < e ∧ e < m ∧
      (m ^ 2 + e ^ 2).Prime := by
  have hr : row (cover b 0) (2 ^ b) m = true :=
    all_sound (row (cover b 0) (2 ^ b)) k a m h ha hm
  obtain ⟨i, hi⟩ :=
    any_sound (good (cover b 0) (2 ^ b) m) 7 0 hr
  let e : ℕ := i + 1
  let p : ℕ := m ^ 2 + e ^ 2
  change decide
    (0 < e ∧ e < m ∧
      2 ≤ p ∧ p < (2 ^ b + 1) ^ 2 ∧
      Nat.gcd p (cover b 0) = 1) = true at hi
  have hv :
      0 < e ∧ e < m ∧
      2 ≤ p ∧ p < (2 ^ b + 1) ^ 2 ∧
      Nat.gcd p (cover b 0) = 1 :=
    of_decide_eq_true hi
  rcases hv with ⟨he0, hem, hp, hb, hg⟩
  refine ⟨e, he0, hem, ?_⟩
  exact prime_from_cover b p hp hb hg

set_option maxHeartbeats 2000000 in
private theorem c4 : block 4 2 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem c8 : block 5 3 8 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem c16 : block 6 4 16 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem c32 : block 7 5 32 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem c64 : block 8 6 64 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem c128 : block 9 7 128 = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem c256 : block 10 8 256 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
private theorem c512 : block 11 9 512 = true := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private theorem c1024 : block 12 10 1024 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_2410720_R1.H1 := by
  intro m hm hM
  by_cases h4 : m < 4
  · by_cases h2 : m = 2
    · subst m
      exact ⟨1, by decide, by decide, by decide⟩
    · have h3 : m = 3 := by omega
      subst m
      exact ⟨2, by decide, by decide, by decide⟩
  by_cases h8 : m < 8
  · exact block_sound 4 2 4 m c4
      (by omega) (by change m < 8; omega)
  by_cases h16 : m < 16
  · exact block_sound 5 3 8 m c8
      (by omega) (by change m < 16; omega)
  by_cases h32 : m < 32
  · exact block_sound 6 4 16 m c16
      (by omega) (by change m < 32; omega)
  by_cases h64 : m < 64
  · exact block_sound 7 5 32 m c32
      (by omega) (by change m < 64; omega)
  by_cases h128 : m < 128
  · exact block_sound 8 6 64 m c64
      (by omega) (by change m < 128; omega)
  by_cases h256 : m < 256
  · exact block_sound 9 7 128 m c128
      (by omega) (by change m < 256; omega)
  by_cases h512 : m < 512
  · exact block_sound 10 8 256 m c256
      (by omega) (by change m < 512; omega)
  by_cases h1024 : m < 1024
  · exact block_sound 11 9 512 m c512
      (by omega) (by change m < 1024; omega)
  · exact block_sound 12 10 1024 m c1024
      (by omega) (by change m < 2048; omega)
