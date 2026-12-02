import OMAReductions.R_oeis_a237127_R1

-- Proof for the finite range in reductions/oeis-a237127.R1.lean (Apache-2.0).
open OMA.S_oeis_a237127

-- Bounded unfolding makes trial division reducible in the kernel.
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => Nat.minFacAux n k
  | fuel + 1, k =>
    if n < k * k then n else if k ∣ n then k else trial n fuel (k + 2)

private theorem trial_eq (n fuel k : ℕ) : trial n fuel k = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ f ih => rw [trial, Nat.minFacAux, ih]

private def factor (n : ℕ) : ℕ := if 2 ∣ n then 2 else trial n 32 3

private theorem factor_eq (n : ℕ) : factor n = n.minFac := by
  simp only [factor, Nat.minFac_eq n, trial_eq]

private def phi : ℕ → ℕ → ℕ
  | 0, n => n.totient
  | fuel + 1, n =>
    if n ≤ 1 then n else
    let p := factor n
    let m := n / p
    (if p ∣ m then p else p - 1) * phi fuel m

private theorem phi_eq (fuel n : ℕ) : phi fuel n = n.totient := by
  induction fuel generalizing n with
  | zero => rfl
  | succ f ih =>
    rw [phi]
    split
    · interval_cases n <;> rfl
    · rename_i hn
      let p := factor n
      let m := n / p
      have hp : p.Prime := by
        simpa only [p, factor_eq] using Nat.minFac_prime (n := n) (by omega)
      have he : p * m = n := Nat.mul_div_cancel' (by simpa only [p, factor_eq] using Nat.minFac_dvd n)
      change (if p ∣ m then p else p - 1) * phi f m = n.totient
      rw [ih]
      calc
        _ = (p * m).totient := by
          split
          · exact (Nat.totient_mul_of_prime_of_dvd hp ‹p ∣ m›).symm
          · exact (Nat.totient_mul_of_prime_of_not_dvd hp ‹¬ p ∣ m›).symm
        _ = _ := congrArg Nat.totient he

private def isPrime (x : ℕ) : Bool := decide (2 ≤ x) && (factor x == x)

private theorem isPrime_spec (x : ℕ) : isPrime x = true ↔ x.Prime := by
  simp [isPrime, factor_eq, Nat.prime_def_minFac]

private def good (n : ℕ) : Bool :=
  let t := phi 12 n
  isPrime (t - 1) && isPrime (t + 1)

private theorem good_spec (n : ℕ) :
    good n = true ↔ (n.totient - 1).Prime ∧ (n.totient + 1).Prime := by
  simp [good, isPrime_spec, phi_eq]

private def witness (n k : ℕ) : Bool :=
  let m := n - k
  decide (0 < k ∧ k < m) && good k && good m

private theorem positive {n k : ℕ} (h : witness n k = true) : 0 < a n := by
  simp only [witness, Bool.and_eq_true, decide_eq_true_eq, good_spec] at h
  rcases h with ⟨⟨⟨hk, hkm⟩, h₁, h₂⟩, h₃, h₄⟩
  have hf : Set.Finite {t : ℕ × ℕ | P n t.1 t.2} := by
    apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
    rintro ⟨x, y⟩ ⟨_, _, hxy, _⟩
    change x ≤ n ∧ y ≤ n
    omega
  exact (Set.ncard_pos hf).2 ⟨(k, n - k), hk, hkm, by omega, h₁, h₂, h₃, h₄⟩

-- Each entry gives the smaller summand for the next integer in the interval.
private def checkRun : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: ks => witness n k && checkRun (n + 1) ks

private def Covered (start len : ℕ) : Prop :=
  ∀ n, start ≤ n → n < start + len → 0 < a n

private theorem run_sound (ks : List ℕ) (s : ℕ) (h : checkRun s ks = true) :
    Covered s ks.length := by
  induction ks generalizing s with
  | nil =>
    intro n hlo hhi
    simp only [List.length_nil, Nat.add_zero] at hhi
    omega
  | cons k ks ih =>
    obtain ⟨hk, hrest⟩ := Bool.and_eq_true_iff.mp h
    intro n hn hlt
    simp only [List.length_cons] at hlt
    rcases eq_or_lt_of_le hn with rfl | hgt
    · exact positive hk
    · exact ih (s + 1) hrest n (by omega) (by omega)

private theorem append_cover {s a b : ℕ} (h : Covered s a) (g : Covered (s + a) b) :
    Covered s (a + b) := by
  intro n hlo hhi
  by_cases hb : n < s + a
  · exact h n hlo hb
  · exact g n (by omega) (by omega)

private theorem cover12 : Covered 12 48 :=
  run_sound
    [5, 5, 5, 5, 7, 5, 5, 5, 7, 7, 8, 5, 5, 7, 5, 8,
     7, 8, 9, 5, 5, 5, 7, 7, 5, 9, 7, 8, 9, 5, 14, 5,
     8, 7, 8, 5, 5, 7, 7, 8, 9, 10, 5, 12, 7, 8, 9, 5] 12 (by decide)

private theorem cover60 : Covered 60 48 :=
  run_sound
    [18, 7, 8, 9, 10, 27, 5, 5, 7, 7, 8, 9, 10, 12, 12, 13,
     14, 28, 5, 18, 7, 8, 5, 10, 7, 8, 9, 10, 26, 12, 13, 5,
     19, 7, 8, 9, 5, 36, 5, 8, 5, 8, 7, 5, 5, 7, 7, 8] 60 (by decide)

private theorem cover108 : Covered 108 48 :=
  run_sound
    [5, 10, 7, 8, 9, 10, 5, 12, 5, 8, 7, 8, 9, 10, 5, 12,
     7, 8, 9, 5, 19, 5, 8, 7, 8, 9, 10, 13, 12, 13, 5, 28,
     5, 8, 7, 8, 5, 10, 7, 8, 9, 10, 26, 5, 13, 5, 8, 7] 108 (by decide)

private theorem cover156 : Covered 156 48 :=
  run_sound
    [5, 5, 7, 5, 8, 7, 8, 9, 10, 13, 12, 13, 14, 18, 18, 19,
     18, 19, 26, 21, 5, 26, 7, 8, 9, 10, 28, 12, 13, 14, 5, 5,
     7, 7, 8, 5, 10, 7, 5, 5, 7, 7, 5, 9, 7, 8, 9, 5] 156 (by decide)

private theorem cover204 : Covered 204 48 :=
  run_sound
    [5, 7, 7, 8, 9, 10, 12, 5, 13, 7, 5, 9, 7, 8, 9, 10,
     14, 5, 5, 5, 7, 7, 5, 5, 7, 7, 8, 9, 10, 5, 5, 7,
     7, 8, 9, 5, 12, 7, 8, 9, 10, 27, 5, 13, 7, 8, 9, 10] 204 (by decide)

private theorem cover252 : Covered 252 48 :=
  run_sound
    [18, 12, 13, 14, 27, 5, 36, 7, 8, 9, 10, 42, 12, 13, 14, 26,
     27, 28, 18, 5, 31, 7, 8, 5, 5, 7, 7, 8, 9, 10, 12, 5,
     5, 7, 7, 8, 5, 10, 7, 8, 5, 10, 7, 8, 5, 10, 7, 8] 252 (by decide)

private theorem cover300 : Covered 300 48 :=
  run_sound
    [9, 10, 5, 12, 7, 8, 9, 5, 21, 7, 5, 9, 7, 8, 9, 10,
     14, 12, 5, 14, 7, 8, 9, 10, 19, 12, 13, 14, 26, 5, 5, 7,
     7, 8, 9, 10, 12, 12, 13, 14, 27, 28, 18, 18, 19, 21, 21, 5] 300 (by decide)

private theorem cover348 : Covered 348 48 :=
  run_sound
    [43, 7, 8, 9, 10, 28, 5, 13, 7, 8, 9, 10, 18, 12, 5, 14,
     7, 8, 9, 5, 19, 7, 8, 9, 10, 31, 5, 13, 5, 8, 7, 8,
     9, 10, 13, 5, 13, 7, 8, 9, 10, 18, 5, 5, 7, 5, 8, 7] 348 (by decide)

private theorem cover396 : Covered 396 48 :=
  run_sound
    [8, 9, 10, 13, 5, 13, 7, 5, 9, 7, 8, 9, 10, 14, 12, 13,
     14, 18, 19, 27, 18, 19, 5, 21, 7, 5, 9, 5, 8, 7, 5, 9,
     7, 8, 9, 10, 14, 12, 5, 14, 7, 8, 5, 5, 7, 7, 8, 9] 396 (by decide)

private theorem cover444 : Covered 444 48 :=
  run_sound
    [10, 12, 12, 5, 14, 7, 8, 9, 10, 5, 12, 7, 8, 9, 10, 26,
     12, 13, 14, 5, 31, 7, 8, 9, 5, 21, 5, 8, 7, 8, 9, 10,
     5, 12, 5, 8, 7, 5, 5, 7, 7, 8, 5, 5, 7, 7, 8, 9] 444 (by decide)

private theorem cover492 : Covered 492 48 :=
  run_sound
    [10, 5, 12, 7, 8, 9, 10, 18, 5, 5, 5, 7, 7, 8, 9, 10,
     12, 12, 13, 14, 5, 18, 7, 8, 5, 10, 7, 8, 9, 10, 26, 12,
     13, 5, 19, 7, 5, 9, 5, 8, 7, 8, 9, 10, 5, 12, 7, 8] 492 (by decide)

private theorem cover540 : Covered 540 48 :=
  run_sound
    [9, 10, 19, 12, 5, 14, 7, 5, 9, 7, 5, 9, 7, 8, 9, 10,
     14, 12, 13, 14, 18, 19, 31, 5, 19, 5, 8, 7, 8, 9, 10, 5,
     12, 7, 8, 9, 5, 5, 7, 5, 8, 5, 8, 7, 8, 9, 10, 5] 540 (by decide)

private theorem cover588 : Covered 588 48 :=
  run_sound
    [12, 7, 8, 9, 10, 19, 12, 13, 14, 21, 26, 5, 18, 7, 8, 9,
     10, 31, 5, 13, 7, 8, 9, 10, 18, 12, 13, 5, 42, 5, 8, 7,
     8, 5, 10, 7, 5, 5, 7, 7, 8, 5, 10, 5, 8, 5, 8, 7] 588 (by decide)

private theorem cover636 : Covered 636 48 :=
  run_sound
    [8, 5, 5, 7, 7, 8, 9, 10, 5, 12, 7, 8, 5, 10, 7, 8,
     9, 10, 21, 5, 13, 7, 8, 9, 10, 18, 5, 13, 7, 8, 5, 10,
     7, 8, 5, 10, 7, 8, 9, 10, 5, 5, 7, 7, 8, 5, 10, 7] 636 (by decide)

private theorem cover684 : Covered 684 48 :=
  run_sound
    [8, 9, 10, 26, 12, 13, 14, 19, 21, 21, 18, 19, 31, 21, 26, 27,
     28, 36, 26, 5, 28, 5, 8, 7, 8, 9, 10, 13, 5, 13, 7, 8,
     9, 10, 5, 5, 7, 7, 8, 9, 10, 5, 12, 7, 8, 9, 10, 18] 684 (by decide)

private theorem cover732 : Covered 732 48 :=
  run_sound
    [12, 13, 14, 21, 36, 5, 18, 7, 8, 9, 5, 5, 7, 7, 5, 5,
     7, 5, 8, 7, 8, 9, 10, 13, 12, 13, 14, 18, 5, 19, 7, 8,
     9, 10, 28, 12, 13, 14, 26, 27, 28, 18, 19, 5, 21, 7, 8, 9] 732 (by decide)

private theorem cover780 : Covered 780 48 :=
  run_sound
    [5, 26, 5, 8, 7, 5, 9, 7, 8, 9, 10, 14, 12, 13, 14, 5,
     19, 5, 8, 7, 8, 9, 10, 13, 12, 13, 14, 27, 18, 19, 18, 19,
     42, 21, 73, 38, 5, 27, 7, 8, 9, 10, 42, 12, 5, 14, 7, 8] 780 (by decide)

private theorem cover828 : Covered 828 48 :=
  run_sound
    [5, 10, 7, 5, 9, 7, 5, 9, 7, 8, 9, 10, 14, 12, 13, 14,
     18, 5, 27, 5, 8, 5, 8, 7, 5, 9, 7, 8, 9, 10, 14, 12,
     5, 14, 7, 5, 5, 7, 7, 8, 9, 10, 12, 5, 13, 7, 8, 9] 828 (by decide)

private theorem cover876 : Covered 876 48 :=
  run_sound
    [10, 5, 12, 7, 5, 9, 7, 8, 9, 10, 14, 12, 5, 14, 7, 8,
     9, 10, 19, 12, 13, 14, 5, 27, 7, 8, 9, 10, 21, 5, 13, 7,
     8, 9, 10, 18, 12, 13, 5, 43, 7, 8, 9, 10, 27, 12, 13, 14] 876 (by decide)

private theorem cover924 : Covered 924 48 :=
  run_sound
    [31, 42, 26, 18, 19, 5, 21, 5, 8, 7, 8, 5, 10, 7, 8, 9,
     10, 86, 12, 13, 14, 19, 91, 5, 18, 7, 5, 5, 7, 5, 8, 7,
     8, 9, 10, 5, 12, 7, 8, 9, 10, 19, 12, 5, 14, 7, 8, 9] 924 (by decide)

private theorem cover972 : Covered 972 48 :=
  run_sound
    [10, 19, 12, 13, 14, 31, 5, 31, 7, 8, 9, 10, 36, 12, 13, 14,
     26, 27, 28, 18, 19, 5, 21, 5, 8, 7, 5, 5, 7, 7, 8, 9,
     10, 12, 12, 13, 14, 19, 62, 18, 18, 19, 21, 21, 26, 27, 28, 5] 972 (by decide)

private theorem cover1020 : Covered 1020 48 :=
  run_sound
    [26, 7, 8, 9, 10, 31, 5, 5, 5, 7, 7, 8, 9, 10, 12, 12,
     13, 14, 5, 18, 7, 5, 9, 7, 8, 9, 10, 14, 12, 13, 14, 5,
     19, 7, 8, 5, 5, 7, 7, 8, 9, 10, 12, 12, 13, 14, 43, 5] 1020 (by decide)

private theorem cover1068 : Covered 1068 48 :=
  run_sound
    [5, 5, 7, 7, 8, 9, 10, 12, 12, 13, 14, 28, 18, 18, 18, 5,
     21, 7, 8, 9, 10, 26, 12, 13, 14, 31, 5, 5, 7, 7, 5, 9,
     7, 8, 9, 10, 14, 12, 13, 14, 18, 19, 21, 18, 19, 49, 21, 26] 1068 (by decide)

private theorem cover1116 : Covered 1116 48 :=
  run_sound
    [26, 27, 28, 26, 27, 28, 86, 61, 31, 36, 36, 38, 38, 36, 5, 38,
     7, 8, 9, 10, 43, 12, 5, 14, 7, 8, 9, 10, 19, 12, 13, 5,
     86, 7, 8, 9, 10, 28, 12, 13, 14, 93, 5, 26, 7, 8, 9, 10] 1116 (by decide)

private theorem cover1164 : Covered 1164 48 :=
  run_sound
    [31, 12, 13, 14, 26, 27, 28, 18, 19, 31, 21, 42, 43, 99, 36, 26,
     27, 28, 49, 93, 31, 43, 61, 54, 95, 36, 139, 38, 99, 103, 61, 42,
     43, 133, 73, 109, 111, 111, 49, 61, 62, 154, 73, 5, 146, 7, 8, 9] 1164 (by decide)

private theorem cover1212 : Covered 1212 48 :=
  run_sound
    [10, 5, 12, 7, 5, 9, 7, 8, 9, 10, 14, 12, 13, 14, 18, 19,
     26, 18, 19, 98, 21, 31, 26, 27, 5, 26, 7, 8, 9, 10, 31, 5,
     13, 7, 5, 9, 7, 8, 9, 10, 14, 12, 13, 14, 5, 19, 7, 8] 1212 (by decide)

private theorem cover1260 : Covered 1260 48 :=
  run_sound
    [9, 10, 21, 12, 13, 14, 5, 26, 7, 8, 9, 5, 21, 7, 5, 9,
     7, 8, 9, 10, 14, 12, 13, 5, 5, 7, 7, 8, 9, 10, 12, 5,
     13, 7, 8, 9, 5, 18, 7, 8, 9, 5, 36, 7, 8, 9, 10, 21] 1260 (by decide)

private theorem cover1308 : Covered 1308 48 :=
  run_sound
    [5, 13, 7, 8, 9, 5, 18, 7, 8, 9, 10, 5, 12, 7, 8, 9,
     10, 117, 5, 5, 7, 5, 8, 7, 8, 9, 10, 5, 12, 5, 8, 7,
     8, 9, 10, 13, 12, 13, 14, 5, 18, 7, 8, 9, 10, 21, 12, 13] 1308 (by decide)

private theorem cover1356 : Covered 1356 48 :=
  run_sound
    [5, 27, 7, 8, 9, 10, 38, 12, 13, 14, 36, 43, 26, 5, 19, 7,
     8, 5, 10, 7, 8, 9, 10, 28, 12, 13, 14, 19, 42, 21, 18, 19,
     109, 21, 26, 27, 28, 42, 26, 27, 28, 73, 77, 31, 36, 77, 38, 61] 1356 (by decide)

private theorem cover1404 : Covered 1404 48 :=
  run_sound
    [36, 54, 38, 43, 5, 5, 7, 7, 8, 9, 10, 12, 12, 13, 14, 5,
     98, 7, 8, 9, 10, 21, 12, 13, 14, 26, 26, 5, 18, 7, 5, 9,
     7, 8, 9, 10, 14, 12, 13, 14, 18, 19, 42, 18, 19, 98, 21, 109] 1404 (by decide)

private theorem cover1452 : Covered 1452 48 :=
  run_sound
    [26, 27, 28, 26, 27, 28, 5, 91, 7, 8, 9, 10, 38, 12, 13, 14,
     42, 43, 146, 18, 19, 109, 21, 49, 62, 73, 49, 5, 27, 7, 8, 9,
     10, 117, 12, 5, 5, 7, 7, 8, 9, 10, 5, 12, 7, 8, 9, 10] 1452 (by decide)

private theorem cover1500 : Covered 1500 48 :=
  run_sound
    [18, 12, 13, 14, 21, 31, 77, 18, 19, 26, 21, 28, 38, 31, 31, 5,
     27, 5, 8, 7, 8, 9, 10, 13, 12, 13, 14, 38, 18, 19, 18, 19,
     43, 21, 283, 61, 26, 27, 26, 27, 28, 31, 139, 31, 61, 62, 5, 73] 1500 (by decide)

private theorem cover1548 : Covered 1548 48 :=
  run_sound
    [7, 8, 9, 10, 5, 12, 7, 5, 9, 7, 8, 5, 10, 7, 5, 9,
     7, 8, 9, 10, 14, 12, 13, 14, 18, 19, 27, 18, 19, 27, 5, 38,
     7, 8, 9, 10, 27, 12, 13, 14, 31, 42, 36, 18, 19, 36, 21, 38] 1548 (by decide)

private theorem cover1596 : Covered 1596 48 :=
  run_sound
    [42, 43, 86, 26, 27, 5, 61, 7, 8, 9, 10, 95, 12, 13, 14, 38,
     62, 103, 5, 19, 7, 8, 9, 10, 5, 12, 7, 8, 9, 5, 5, 5,
     7, 7, 8, 9, 10, 12, 12, 13, 14, 28, 18, 18, 18, 19, 21, 5] 1596 (by decide)

private theorem cover1644 : Covered 1644 48 :=
  run_sound
    [103, 7, 5, 9, 7, 8, 9, 5, 14, 7, 8, 9, 10, 19, 12, 13,
     5, 111, 7, 5, 9, 7, 8, 9, 10, 14, 12, 13, 14, 18, 5, 54,
     7, 8, 5, 10, 5, 8, 7, 8, 9, 10, 13, 12, 13, 14, 21, 18] 1644 (by decide)

private theorem cover1692 : Covered 1692 48 :=
  run_sound
    [19, 18, 19, 26, 21, 28, 43, 5, 27, 7, 8, 9, 5, 36, 7, 8,
     9, 10, 95, 12, 13, 14, 73, 5, 43, 7, 8, 9, 10, 27, 12, 5,
     14, 7, 8, 9, 5, 19, 7, 8, 9, 10, 61, 12, 5, 14, 7, 8] 1692 (by decide)

private theorem cover1740 : Covered 1740 48 :=
  run_sound
    [9, 10, 5, 12, 7, 8, 9, 10, 38, 12, 13, 14, 21, 43, 31, 5,
     19, 7, 8, 9, 10, 38, 12, 13, 14, 28, 43, 36, 18, 19, 95, 5,
     49, 7, 8, 9, 5, 27, 7, 8, 9, 10, 109, 12, 13, 14, 36, 21] 1740 (by decide)

private theorem cover1788 : Covered 1788 48 :=
  run_sound
    [38, 18, 19, 5, 21, 7, 5, 9, 7, 8, 5, 10, 7, 8, 9, 10,
     18, 12, 13, 14, 19, 38, 21, 18, 19, 27, 21, 26, 27, 5, 95, 7,
     8, 9, 10, 5, 12, 7, 8, 9, 10, 36, 12, 13, 14, 21, 103, 42] 1788 (by decide)

private theorem cover1836 : Covered 1836 48 :=
  run_sound
    [18, 19, 26, 21, 28, 91, 49, 31, 26, 27, 28, 54, 36, 31, 38, 62,
     86, 103, 36, 43, 38, 86, 135, 73, 42, 43, 73, 77, 93, 99, 54, 49,
     193, 98, 5, 148, 7, 8, 9, 10, 139, 12, 5, 14, 7, 8, 9, 10] 1836 (by decide)

private theorem cover1884 : Covered 1884 48 :=
  run_sound
    [5, 12, 7, 8, 5, 10, 7, 8, 5, 10, 7, 5, 9, 7, 8, 9,
     10, 14, 5, 13, 7, 8, 9, 10, 18, 12, 13, 14, 146, 26, 27, 18,
     19, 27, 21, 36, 154, 31, 43, 26, 27, 28, 36, 54, 31, 42, 43, 181] 1884 (by decide)

private theorem cover1932 : Covered 1932 48 :=
  run_sound
    [42, 36, 61, 38, 49, 54, 5, 42, 7, 8, 9, 10, 54, 12, 13, 14,
     61, 62, 77, 5, 19, 7, 8, 9, 5, 139, 7, 8, 9, 10, 252, 12,
     13, 14, 5, 21, 7, 8, 9, 10, 21, 12, 13, 14, 43, 26, 27, 18] 1932 (by decide)

private theorem cover1980 : Covered 1980 48 :=
  run_sound
    [19, 91, 21, 86, 38, 95, 99, 26, 5, 28, 7, 5, 9, 7, 5, 9,
     7, 8, 9, 10, 14, 12, 13, 14, 5, 19, 7, 8, 9, 10, 21, 12,
     13, 14, 28, 26, 27, 18, 19, 36, 21, 38, 36, 62, 38, 26, 5, 28] 1980 (by decide)

private theorem cover2028 : Covered 2028 48 :=
  run_sound
    [7, 8, 9, 10, 43, 12, 5, 14, 7, 8, 9, 10, 19, 12, 5, 14,
     7, 8, 5, 5, 7, 7, 8, 5, 10, 7, 8, 9, 10, 28, 12, 13,
     14, 19, 21, 21, 18, 19, 77, 21, 26, 27, 28, 5, 26, 7, 8, 9] 2028 (by decide)

private theorem cover2076 : Covered 2076 48 :=
  run_sound
    [10, 31, 12, 13, 14, 95, 36, 42, 18, 19, 49, 21, 5, 43, 7, 8,
     9, 10, 5, 12, 7, 8, 9, 10, 54, 12, 13, 14, 21, 122, 77, 5,
     19, 7, 8, 9, 10, 124, 12, 13, 14, 28, 5, 36, 7, 8, 9, 10] 2076 (by decide)

private theorem cover2124 : Covered 2124 48 :=
  run_sound
    [95, 12, 13, 14, 26, 27, 28, 5, 19, 7, 8, 9, 5, 54, 7, 8,
     9, 10, 181, 12, 5, 14, 7, 8, 5, 10, 7, 8, 9, 10, 28, 12,
     5, 14, 7, 8, 9, 10, 19, 12, 13, 14, 27, 28, 42, 18, 19, 28] 2124 (by decide)

private theorem cover2172 : Covered 2172 48 :=
  run_sound
    [21, 42, 31, 36, 93, 26, 27, 28, 49, 38, 31, 5, 95, 7, 5, 9,
     5, 8, 7, 5, 9, 5, 8, 7, 5, 9, 7, 8, 9, 10, 5, 12,
     7, 8, 9, 10, 27, 12, 13, 14, 21, 27, 26, 18, 5, 26, 7, 8] 2172 (by decide)

private theorem cover2220 : Covered 2220 48 :=
  run_sound
    [9, 10, 31, 12, 13, 14, 38, 36, 31, 18, 19, 43, 21, 36, 43, 38,
     5, 26, 7, 8, 9, 10, 31, 12, 5, 14, 7, 8, 9, 10, 19, 12,
     13, 14, 43, 5, 73, 7, 8, 9, 10, 73, 12, 13, 14, 26, 27, 28] 2220 (by decide)

private theorem cover2268 : Covered 2268 48 :=
  run_sound
    [18, 19, 31, 5, 61, 7, 5, 9, 7, 8, 9, 10, 14, 12, 5, 14,
     7, 8, 9, 10, 19, 12, 13, 14, 26, 27, 28, 18, 19, 28, 21, 49,
     5, 62, 7, 8, 9, 10, 95, 12, 5, 14, 7, 5, 9, 5, 8, 7] 2268 (by decide)

private theorem cover2316 : Covered 2316 48 :=
  run_sound
    [5, 9, 7, 8, 9, 10, 14, 12, 13, 14, 18, 19, 62, 18, 19, 28,
     21, 27, 26, 27, 28, 26, 27, 28, 109, 5, 31, 7, 8, 9, 5, 36,
     7, 8, 9, 10, 49, 12, 13, 14, 61, 21, 369, 18, 19, 95, 21, 27] 2316 (by decide)

private theorem cover2364 : Covered 2364 48 :=
  run_sound
    [28, 54, 135, 26, 27, 28, 62, 190, 31, 5, 38, 7, 8, 9, 10, 38,
     12, 13, 14, 42, 43, 49, 18, 19, 5, 21, 7, 8, 9, 10, 26, 12,
     13, 14, 62, 31, 189, 18, 19, 62, 21, 99, 38, 99, 139, 26, 27, 28] 2364 (by decide)

private theorem cover2412 : Covered 2412 48 :=
  run_sound
    [109, 77, 31, 109, 139, 49, 5, 36, 7, 8, 9, 10, 193, 12, 5, 5,
     7, 7, 8, 9, 10, 12, 12, 13, 14, 5, 5, 7, 7, 8, 9, 10,
     5, 12, 7, 8, 5, 10, 7, 8, 9, 10, 5, 12, 7, 8, 9, 10] 2412 (by decide)

private theorem cover2460 : Covered 2460 48 :=
  run_sound
    [21, 12, 13, 14, 21, 26, 27, 5, 19, 7, 8, 9, 10, 234, 12, 13,
     5, 28, 7, 8, 9, 10, 43, 12, 13, 14, 43, 5, 26, 7, 8, 9,
     10, 31, 5, 13, 7, 8, 9, 10, 18, 12, 13, 14, 42, 43, 73, 5] 2460 (by decide)

private theorem cover2508 : Covered 2508 48 :=
  run_sound
    [19, 7, 8, 9, 10, 31, 12, 13, 5, 28, 7, 8, 9, 5, 73, 7,
     8, 9, 10, 5, 12, 7, 8, 9, 10, 31, 12, 13, 14, 21, 27, 28,
     18, 19, 26, 5, 28, 7, 5, 9, 7, 8, 9, 10, 14, 12, 13, 14] 2508 (by decide)

private theorem cover2556 : Covered 2556 48 :=
  run_sound
    [5, 19, 7, 8, 9, 10, 21, 5, 13, 7, 8, 9, 10, 18, 12, 13,
     14, 62, 36, 73, 18, 19, 27, 21, 42, 43, 31, 42, 26, 27, 28, 5,
     77, 5, 8, 7, 8, 9, 10, 13, 12, 13, 5, 61, 7, 8, 9, 10] 2556 (by decide)

private theorem cover2604 : Covered 2604 48 :=
  run_sound
    [93, 12, 13, 14, 26, 27, 26, 5, 19, 7, 8, 9, 10, 95, 12, 13,
     5, 28, 7, 8, 9, 10, 42, 12, 13, 14, 148, 38, 26, 18, 19, 42,
     21, 31, 54, 98, 99, 26, 27, 28, 38, 61, 31, 5, 42, 5, 8, 7] 2604 (by decide)

private theorem cover2652 : Covered 2652 48 :=
  run_sound
    [8, 5, 10, 7, 8, 9, 5, 77, 7, 8, 9, 10, 5, 12, 7, 8,
     9, 10, 26, 12, 13, 14, 21, 27, 28, 18, 5, 26, 7, 8, 9, 10,
     31, 12, 13, 14, 73, 36, 31, 18, 19, 49, 5, 36, 7, 8, 9, 10] 2652 (by decide)

private theorem cover2700 : Covered 2700 48 :=
  run_sound
    [27, 12, 13, 14, 31, 61, 5, 5, 7, 7, 8, 9, 10, 12, 12, 13,
     14, 28, 5, 18, 7, 5, 9, 7, 8, 9, 10, 14, 12, 13, 14, 18,
     19, 31, 18, 19, 5, 21, 7, 8, 9, 10, 5, 12, 7, 8, 9, 10] 2700 (by decide)

private theorem cover2748 : Covered 2748 48 :=
  run_sound
    [95, 12, 13, 14, 21, 109, 38, 18, 19, 26, 21, 28, 154, 117, 31, 26,
     27, 28, 77, 36, 31, 38, 5, 98, 7, 8, 9, 10, 5, 12, 7, 8,
     9, 10, 93, 12, 13, 14, 21, 86, 86, 18, 19, 26, 21, 28, 93, 93] 2748 (by decide)

private theorem cover2796 : Covered 2796 48 :=
  run_sound
    [5, 26, 7, 8, 9, 10, 31, 12, 13, 14, 93, 36, 5, 18, 7, 5,
     9, 7, 8, 9, 5, 14, 5, 8, 7, 8, 5, 10, 7, 8, 9, 10,
     91, 12, 13, 14, 19, 27, 21, 18, 19, 26, 21, 26, 27, 28, 31, 26] 2796 (by decide)

private theorem cover2844 : Covered 2844 48 :=
  run_sound
    [27, 28, 43, 36, 31, 36, 148, 38, 49, 36, 43, 38, 43, 5, 93, 7,
     8, 9, 10, 5, 12, 7, 8, 9, 10, 98, 12, 13, 14, 21, 61, 62,
     18, 19, 26, 21, 28, 222, 91, 31, 26, 27, 28, 122, 36, 31, 38, 154] 2844 (by decide)

private theorem cover2892 : Covered 2892 48 :=
  run_sound
    [86, 122, 36, 43, 38, 86, 95, 86, 42, 43, 91, 86, 91, 99, 5, 49,
     7, 8, 9, 5, 54, 5, 8, 7, 8, 5, 10, 7, 8, 9, 10, 117,
     12, 5, 14, 7, 8, 9, 10, 19, 12, 13, 14, 27, 28, 31, 18, 19] 2892 (by decide)

private theorem cover2940 : Covered 2940 48 :=
  run_sound
    [28, 21, 36, 31, 36, 93, 26, 27, 28, 43, 38, 31, 135, 5, 42, 7,
     5, 9, 7, 8, 9, 10, 14, 12, 13, 5, 18, 7, 8, 9, 10, 5,
     12, 7, 8, 9, 5, 26, 7, 8, 9, 10, 31, 5, 13, 7, 8, 9] 2940 (by decide)

private theorem cover2988 : Covered 2988 13 :=
  run_sound
    [10, 5, 12, 7, 8, 9, 10, 182, 12, 13, 14, 21, 49] 2988 (by decide)

theorem OMA.solution : OMA.R_oeis_a237127_R1.H1 := by
  have allCovered : Covered 12 2989 :=
    (append_cover
      (append_cover
        (append_cover
          (append_cover
            (append_cover
              cover12
              (append_cover
                cover60
                cover108))
            (append_cover
              (append_cover
                cover156
                cover204)
              (append_cover
                cover252
                cover300)))
          (append_cover
            (append_cover
              (append_cover
                cover348
                cover396)
              (append_cover
                cover444
                cover492))
            (append_cover
              (append_cover
                cover540
                cover588)
              (append_cover
                cover636
                cover684))))
        (append_cover
          (append_cover
            (append_cover
              (append_cover
                cover732
                cover780)
              (append_cover
                cover828
                cover876))
            (append_cover
              (append_cover
                cover924
                cover972)
              (append_cover
                cover1020
                cover1068)))
          (append_cover
            (append_cover
              (append_cover
                cover1116
                cover1164)
              (append_cover
                cover1212
                cover1260))
            (append_cover
              (append_cover
                cover1308
                cover1356)
              (append_cover
                cover1404
                cover1452)))))
      (append_cover
        (append_cover
          (append_cover
            (append_cover
              (append_cover
                cover1500
                cover1548)
              (append_cover
                cover1596
                cover1644))
            (append_cover
              (append_cover
                cover1692
                cover1740)
              (append_cover
                cover1788
                cover1836)))
          (append_cover
            (append_cover
              (append_cover
                cover1884
                cover1932)
              (append_cover
                cover1980
                cover2028))
            (append_cover
              (append_cover
                cover2076
                cover2124)
              (append_cover
                cover2172
                cover2220))))
        (append_cover
          (append_cover
            (append_cover
              (append_cover
                cover2268
                cover2316)
              (append_cover
                cover2364
                cover2412))
            (append_cover
              (append_cover
                cover2460
                cover2508)
              (append_cover
                cover2556
                cover2604)))
          (append_cover
            (append_cover
              (append_cover
                cover2652
                cover2700)
              (append_cover
                cover2748
                cover2796))
            (append_cover
              (append_cover
                cover2844
                cover2892)
              (append_cover
                cover2940
                cover2988))))))
  intro n hlo hhi
  exact allCovered n (by omega) (by omega)
