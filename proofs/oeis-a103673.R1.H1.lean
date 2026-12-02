import OMAReductions.R_oeis_a103673_R1

private theorem digits_div_suffix (k x : ℕ) :
    Nat.digits 2 (x / 2 ^ k) <:+ Nat.digits 2 x := by
  induction k generalizing x with
  | zero =>
    simp
  | succ k ih =>
    by_cases hx : x = 0
    · simp [hx]
    have hdiv :
        x / 2 ^ (k + 1) = (x / 2) / 2 ^ k := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [hdiv]
    have hs :
        Nat.digits 2 (x / 2) <:+ Nat.digits 2 x := by
      rw [Nat.digits_of_two_le_of_pos
        (b := 2) (by decide) (Nat.pos_of_ne_zero hx)]
      exact List.suffix_cons _ _
    exact (ih (x / 2)).trans hs

private theorem digits_mod_prefix (p q w : ℕ)
    (hw : (Nat.digits 2 p).length = w)
    (hm : q % 2 ^ w = p) :
    Nat.digits 2 p <+: Nat.digits 2 q := by
  have hle : w ≤ (Nat.digits 2 q).length := by
    by_contra! hlt
    have hq :
        q < (2 : ℕ) ^ (Nat.digits 2 q).length :=
      Nat.lt_base_pow_length_digits
        (b := 2) (m := q) (by decide)
    have hpow :
        (2 : ℕ) ^ (Nat.digits 2 q).length ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hlt)
    have heq : q = p :=
      (Nat.mod_eq_of_lt (lt_of_lt_of_le hq hpow)).symm.trans hm
    exact (Nat.lt_irrefl w) (by
      simpa only [heq, hw] using hlt)
  have ht :
      (Nat.digits 2 q).take w = Nat.digits 2 p := by
    apply Nat.ofDigits_inj_of_len_eq (b := 2) (by decide)
    · rw [List.length_take, min_eq_left hle, hw]
    · intro d hd
      exact Nat.digits_lt_base
        (by decide) (List.mem_of_mem_take hd)
    · intro d hd
      exact Nat.digits_lt_base (by decide) hd
    · calc
        Nat.ofDigits 2 ((Nat.digits 2 q).take w) =
            q % 2 ^ w :=
          (Nat.self_mod_pow_eq_ofDigits_take
            w q (by decide)).symm
        _ = p := hm
        _ = Nat.ofDigits 2 (Nat.digits 2 p) :=
          (Nat.ofDigits_digits 2 p).symm
  simpa only [ht] using
    (List.take_prefix w (Nat.digits 2 q))

private theorem digits_window (p w x k : ℕ)
    (hw : (Nat.digits 2 p).length = w)
    (hm : (x / 2 ^ k) % 2 ^ w = p) :
    Nat.digits 2 p <:+: Nat.digits 2 x := by
  exact
    (digits_mod_prefix p (x / 2 ^ k) w hw hm).isInfix.trans
      (digits_div_suffix k x).isInfix

-- Locate a nonzero bit using a bounded binary search.
-- Its correctness need not be assumed: the resulting window
-- is checked independently by exact arithmetic.
private def highestBit : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x =>
    let k := 2 ^ t
    let y := x >>> k
    if y = 0 then highestBit t x
    else k + highestBit t y

-- The desired binary word is 1111000.
private def chooseShift (f : ℕ) : ℕ :=
  let ones :=
    (f >>> 3) &&& (f >>> 4) &&&
      (f >>> 5) &&& (f >>> 6)
  let zeros :=
    f ||| (f >>> 1) ||| (f >>> 2)
  highestBit 14 (ones ^^^ (ones &&& zeros))

-- Incrementally compute factorials and verify each witness.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t + 1, n, f =>
    (((f >>> chooseShift f) % (2 ^ 7)) == 120) &&
      scan t (n + 1) ((n + 1) * f)

private theorem scan_sound (t : ℕ) :
    ∀ (n f : ℕ),
      f = n.factorial →
      scan t n f = true →
      ∀ m : ℕ, n ≤ m → m < n + t →
        Nat.digits 2 120 <:+: Nat.digits 2 m.factorial := by
  induction t with
  | zero =>
    intro n f hf h m hlo hhi
    omega
  | succ t ih =>
    intro n f hf h m hlo hhi
    have hh :
        ((f >>> chooseShift f) % (2 ^ 7) = 120) ∧
          scan t (n + 1) ((n + 1) * f) = true := by
      simpa only [scan, Bool.and_eq_true_iff, beq_iff_eq]
        using h
    by_cases he : m = n
    · subst m
      apply digits_window 120 7 n.factorial
        (chooseShift n.factorial)
      · decide +kernel
      · simpa only [hf, Nat.shiftRight_eq_div_pow] using hh.1
    · exact ih (n + 1) ((n + 1) * f)
        (by rw [hf, Nat.factorial_succ])
        hh.2 m (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem finite_interval (n : ℕ)
    (hlo : 65 < n) (hhi : n ≤ 1000) :
    Nat.digits 2 120 <:+: Nat.digits 2 n.factorial := by
  by_cases h0 : n < 166
  · exact scan_sound 100 66 (Nat.factorial 66)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h1 : n < 266
  · exact scan_sound 100 166 (Nat.factorial 166)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h2 : n < 366
  · exact scan_sound 100 266 (Nat.factorial 266)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h3 : n < 466
  · exact scan_sound 100 366 (Nat.factorial 366)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h4 : n < 566
  · exact scan_sound 100 466 (Nat.factorial 466)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h5 : n < 666
  · exact scan_sound 100 566 (Nat.factorial 566)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h6 : n < 766
  · exact scan_sound 100 666 (Nat.factorial 666)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h7 : n < 866
  · exact scan_sound 100 766 (Nat.factorial 766)
      rfl (by decide +kernel) n (by omega) (by omega)
  by_cases h8 : n < 966
  · exact scan_sound 100 866 (Nat.factorial 866)
      rfl (by decide +kernel) n (by omega) (by omega)
  exact scan_sound 35 966 (Nat.factorial 966)
    rfl (by decide +kernel) n (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a103673_R1.H1 := by
  intro n hlo hhi
  have h := finite_interval n hlo hhi
  unfold OMA.S_oeis_a103673.a
  exact if_pos h
