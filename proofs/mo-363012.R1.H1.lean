import OMAReductions.R_mo_363012_R1

/-!
A finite wheel-sieve certificate for short intervals of twin primes.
The counting recurrence is adapted from the merged reduction
reductions/mo-363012.R1.lean by @baenregod, Apache-2.0.
-/

open OMA.S_mo_363012

private def twinBool (n : ℕ) : Bool :=
  decide (n.Prime ∧ (n + 2).Prime)

private theorem piStep (n : ℕ) :
    pi2 (n + 1) = pi2 n +
      (if twinBool (n + 1) = true then 1 else 0) := by
  unfold pi2
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : (n + 1).Prime ∧ (n + 1 + 2).Prime
  · simp [twinBool, h, Finset.mem_filter]
  · simp [twinBool, h]

private theorem piMono : Monotone pi2 := by
  apply monotone_nat_of_le_succ
  intro n
  rw [piStep]
  split <;> omega

private def countWindow (f : ℕ → Bool) (n : ℕ) : ℕ :=
  ((List.range n).filter f).length

private theorem countWindow_succ (f : ℕ → Bool) (n : ℕ) :
    countWindow f (n + 1) =
      countWindow f n + (if f n = true then 1 else 0) := by
  unfold countWindow
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f n <;> simp [h]

private theorem countWindow_pi2 (x y : ℕ) :
    pi2 (x + y) =
      pi2 x + countWindow (fun i => twinBool (x + 1 + i)) y := by
  induction y with
  | zero =>
    simp [countWindow]
  | succ y ih =>
    have he : x + (y + 1) = x + y + 1 := by omega
    rw [he, piStep, ih, countWindow_succ]
    have ht : x + y + 1 = x + 1 + y := by omega
    rw [ht]
    omega

private def twinOffsets : List ℕ :=
  [2, 4, 10, 16, 28, 40, 58, 70, 100, 106,
   136, 148, 178, 190, 196, 226, 238, 268,
   280, 310, 346]

private def limits : List ℕ :=
  0 :: twinOffsets

private def prefixLen (l : List ℕ) (y : ℕ) : ℕ :=
  (l.filter (fun i => decide (i < y))).length

private def gapOK : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | i :: xs, t :: ts =>
      decide (t ≤ i) && gapOK xs ts

private theorem gap_sound (l ts : List ℕ)
    (h : gapOK l ts = true) (y : ℕ) :
    prefixLen l y ≤ prefixLen ts y := by
  induction l generalizing ts with
  | nil =>
    simp [prefixLen]
  | cons i l ih =>
    cases ts with
    | nil =>
      simp [gapOK] at h
    | cons t ts =>
      have hp : t ≤ i ∧ gapOK l ts = true := by
        simpa [gapOK] using h
      have htail := ih ts hp.2
      by_cases hi : i < y
      · have ht : t < y := lt_of_le_of_lt hp.1 hi
        simpa [prefixLen, List.filter_cons, hi, ht] using
          Nat.succ_le_succ htail
      · by_cases ht : t < y
        · have hh : prefixLen l y ≤ prefixLen ts y + 1 := by
            omega
          simpa [prefixLen, List.filter_cons, hi, ht] using hh
        · simpa [prefixLen, List.filter_cons, hi, ht] using htail

private theorem length_le_subset {l m : List ℕ}
    (hn : l.Nodup)
    (hs : ∀ i ∈ l, i ∈ m) :
    l.length ≤ m.length := by
  have hf : l.toFinset ⊆ m.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr
      (hs i (List.mem_toFinset.mp hi))
  rw [← List.toFinset_card_of_nodup hn]
  exact le_trans (Finset.card_le_card hf)
    (List.toFinset_card_le m)

set_option maxHeartbeats 1000000 in
private theorem offsets_are_twins :
    twinOffsets.all (fun i => twinBool (1 + i)) = true := by
  decide +kernel

private theorem limits_bound (y : ℕ) :
    prefixLen limits y ≤ pi2 y + 1 := by
  have hn : twinOffsets.Nodup := by decide
  have hs :
      prefixLen twinOffsets y ≤
        countWindow (fun i => twinBool (1 + i)) y := by
    unfold prefixLen countWindow
    apply length_le_subset
    · exact List.Nodup.filter _ hn
    · intro i hi
      have hp := List.mem_filter.mp hi
      have hiy : i < y := by
        simpa using hp.2
      exact List.mem_filter.mpr
        ⟨List.mem_range.mpr hiy,
          (List.all_eq_true.mp offsets_are_twins) i hp.1⟩
  have h0 : pi2 0 = 0 := by decide
  have hpi :
      pi2 y = countWindow (fun i => twinBool (1 + i)) y := by
    simpa [h0] using countWindow_pi2 0 y
  have hhead :
      prefixLen limits y ≤ prefixLen twinOffsets y + 1 := by
    by_cases hy : 0 < y <;>
      simp [limits, prefixLen, hy]
  omega

private theorem finish {a y : ℕ} {l : List ℕ}
    (hy : y ≤ 390)
    (hc : ∀ i < 390, twinBool (a + i) = true → i ∈ l)
    (hg : gapOK l limits = true) :
    countWindow (fun i => twinBool (a + i)) y ≤
      pi2 y + 1 := by
  have hh :
      countWindow (fun i => twinBool (a + i)) y ≤
        prefixLen l y := by
    unfold countWindow prefixLen
    apply length_le_subset
    · exact List.Nodup.filter _ List.nodup_range
    · intro i hi
      have hp := List.mem_filter.mp hi
      have hiy := List.mem_range.mp hp.1
      exact List.mem_filter.mpr
        ⟨hc i (lt_of_lt_of_le hiy hy) hp.2,
          by simpa using hiy⟩
  exact le_trans hh
    (le_trans (gap_sound l limits hg y) (limits_bound y))

private theorem prime_rem {p n : ℕ}
    (hp : 2 ≤ p) (hn : n.Prime) (hne : n ≠ p) :
    n % p ≠ 0 := by
  intro hm
  have he := (Nat.dvd_prime_two_le hn hp).mp
    (Nat.dvd_of_mod_eq_zero hm)
  exact hne he.symm

private def pairMod (p r i : ℕ) : Bool :=
  decide ((r + i) % p ≠ 0 ∧ (r + i + 2) % p ≠ 0)

private theorem pair_sound {a i p m : ℕ}
    (hp : 2 ≤ p) (hpa : p < a) (hd : p ∣ m)
    (ht : twinBool (a + i) = true) :
    pairMod p (a % m) i = true := by
  have hpr : (a + i).Prime ∧ (a + i + 2).Prime := by
    simpa [twinBool] using ht
  have h1 : (a + i) % p ≠ 0 :=
    prime_rem hp hpr.1 (by omega)
  have h2 : (a + i + 2) % p ≠ 0 :=
    prime_rem hp hpr.2 (by omega)
  have hm1 : (a % m + i) % p = (a + i) % p := by
    calc
      _ = ((a % m) % p + i % p) % p :=
        Nat.add_mod _ _ _
      _ = (a % p + i % p) % p := by
        rw [Nat.mod_mod_of_dvd a hd]
      _ = _ := (Nat.add_mod a i p).symm
  have hm2 :
      (a % m + i + 2) % p = (a + i + 2) % p := by
    calc
      _ = ((a % m + i) % p + 2 % p) % p :=
        Nat.add_mod _ _ _
      _ = ((a + i) % p + 2 % p) % p := by
        rw [hm1]
      _ = _ := (Nat.add_mod (a + i) 2 p).symm
  unfold pairMod
  rw [hm1, hm2]
  simp [h1, h2]

private def wheel (r i : ℕ) : Bool :=
  pairMod 2 r i && pairMod 3 r i &&
    pairMod 5 r i && pairMod 7 r i

private theorem wheel_sound {a i : ℕ}
    (ha : 17 < a)
    (ht : twinBool (a + i) = true) :
    wheel (a % 210) i = true := by
  have h2 := pair_sound (p := 2) (m := 210)
    (by decide) (by omega) (by decide) ht
  have h3 := pair_sound (p := 3) (m := 210)
    (by decide) (by omega) (by decide) ht
  have h5 := pair_sound (p := 5) (m := 210)
    (by decide) (by omega) (by decide) ht
  have h7 := pair_sound (p := 7) (m := 210)
    (by decide) (by omega) (by decide) ht
  simp [wheel, h2, h3, h5, h7]

private def wheelOffsets (r : ℕ) : List ℕ :=
  (List.range 390).filter (wheel r)

private def sievePass (p r : ℕ) (l : List ℕ) : List ℕ :=
  l.filter (pairMod p r)

private def sieveCert : List ℕ → List ℕ → Bool
  | [], l => gapOK l limits
  | p :: ps, l =>
    if gapOK l limits = true then true
    else
      (List.range p).all (fun r =>
        if pairMod p r 0 = true then
          sieveCert ps (sievePass p r l)
        else true)

private theorem sieve_sound (a y : ℕ)
    (ha : 17 < a) (hy : y ≤ 390)
    (hfirst : twinBool a = true) (ps : List ℕ) :
    ∀ l : List ℕ,
      (∀ p ∈ ps, 2 ≤ p ∧ p ≤ 17) →
      (∀ i < 390, twinBool (a + i) = true → i ∈ l) →
      sieveCert ps l = true →
      countWindow (fun i => twinBool (a + i)) y ≤
        pi2 y + 1 := by
  induction ps with
  | nil =>
    intro l hp hc hg
    exact finish hy hc (by simpa only [sieveCert] using hg)
  | cons p ps ih =>
    intro l hp hc hg
    by_cases hok : gapOK l limits = true
    · exact finish hy hc hok
    · have hpp : 2 ≤ p ∧ p ≤ 17 := hp p (by simp)
      have htail : ∀ q ∈ ps, 2 ≤ q ∧ q ≤ 17 := by
        intro q hq
        exact hp q (List.mem_cons_of_mem p hq)
      have hm : a % p ∈ List.range p :=
        List.mem_range.mpr (Nat.mod_lt a (by omega))
      have hzero : pairMod p (a % p) 0 = true := by
        exact pair_sound (a := a) (i := 0) (m := p)
          hpp.1 (by omega) dvd_rfl
          (by simpa using hfirst)
      have hall :
          (List.range p).all (fun r =>
            if pairMod p r 0 = true then
              sieveCert ps (sievePass p r l)
            else true) = true := by
        simpa only [sieveCert, if_neg hok] using hg
      have hnext := (List.all_eq_true.mp hall) (a % p) hm
      rw [if_pos hzero] at hnext
      refine ih (sievePass p (a % p) l) htail ?_ hnext
      intro i hi ht
      exact List.mem_filter.mpr
        ⟨hc i hi ht,
          pair_sound (m := p) hpp.1
            (by omega) dvd_rfl ht⟩

private def wheelResidues : List ℕ :=
  [11, 17, 29, 41, 59, 71, 101, 107,
   137, 149, 167, 179, 191, 197, 209]

set_option maxHeartbeats 1000000 in
private theorem wheel_residue_test :
    ∀ r : Fin 210,
      wheel r.val 0 = true → r.val ∈ wheelResidues := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem wheel_cert (r : ℕ)
    (hr : r < 210) (hg : wheel r 0 = true) :
    sieveCert [11, 13, 17] (wheelOffsets r) = true := by
  have hm := wheel_residue_test ⟨r, hr⟩ hg
  change r ∈ wheelResidues at hm
  simp only [wheelResidues, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h <;>
    subst r <;> decide +kernel

private theorem rem_or_eq {p n : ℕ}
    (hp : 2 ≤ p) (hn : n.Prime) :
    n % p ≠ 0 ∨ n = p := by
  by_cases he : n = p
  · exact Or.inr he
  · exact Or.inl (prime_rem hp hn he)

private def allowPair (p n : ℕ) : Bool :=
  decide ((n % p ≠ 0 ∨ n = p) ∧
    ((n + 2) % p ≠ 0 ∨ n + 2 = p))

private def smallOffsets (a : ℕ) : List ℕ :=
  (List.range 390).filter (fun i =>
    ([2, 3, 5, 7, 11, 13, 17] : List ℕ).all
      (fun p => allowPair p (a + i)))

private theorem small_cover (a i : ℕ)
    (hi : i < 390) (ht : twinBool (a + i) = true) :
    i ∈ smallOffsets a := by
  have hpr : (a + i).Prime ∧ (a + i + 2).Prime := by
    simpa [twinBool] using ht
  unfold smallOffsets
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩
  apply List.all_eq_true.mpr
  intro p hp
  have hp2 : 2 ≤ p := by
    simp at hp
    omega
  have h1 := rem_or_eq hp2 hpr.1
  have h2 := rem_or_eq hp2 hpr.2
  simp [allowPair, h1, h2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem small_cert (a : ℕ)
    (ha : 3 ≤ a) (hb : a ≤ 17) :
    gapOK (smallOffsets a) limits = true := by
  interval_cases a <;> decide +kernel

private theorem anchored_bound (x y : ℕ)
    (hx : 2 ≤ x) (hy : y ≤ 390)
    (hfirst : twinBool (x + 1) = true) :
    pi2 (x + y) ≤ pi2 x + pi2 y + 1 := by
  have hwin :
      countWindow (fun i => twinBool (x + 1 + i)) y ≤
        pi2 y + 1 := by
    by_cases ha : 17 < x + 1
    · have hg : wheel ((x + 1) % 210) 0 = true :=
        wheel_sound (a := x + 1) (i := 0) ha
          (by simpa using hfirst)
      have hcert := wheel_cert ((x + 1) % 210)
        (Nat.mod_lt _ (by decide)) hg
      have hc :
          ∀ i < 390, twinBool (x + 1 + i) = true →
            i ∈ wheelOffsets ((x + 1) % 210) := by
        intro i hi ht
        exact List.mem_filter.mpr
          ⟨List.mem_range.mpr hi, wheel_sound ha ht⟩
      have hp :
          ∀ p ∈ ([11, 13, 17] : List ℕ),
            2 ≤ p ∧ p ≤ 17 := by
        intro p hp
        simp at hp
        omega
      exact sieve_sound (x + 1) y ha hy hfirst
        [11, 13, 17] _ hp hc hcert
    · exact finish hy (small_cover (x + 1))
        (small_cert (x + 1) (by omega) (by omega))
  rw [countWindow_pi2]
  omega

theorem OMA.solution : OMA.R_mo_363012_R1.H1 := by
  intro x y hx hy h390
  have general :
      ∀ n z : ℕ, 2 ≤ z → n ≤ 390 →
        pi2 (z + n) ≤ pi2 z + pi2 n + 1 := by
    intro n
    induction n with
    | zero =>
      intro z hz hn
      simp only [Nat.add_zero]
      omega
    | succ n ih =>
      intro z hz hn
      by_cases hf : twinBool (z + 1) = true
      · exact anchored_bound z (n + 1) hz hn hf
      · have he : pi2 (z + 1) = pi2 z := by
          simpa [hf] using piStep z
        have hi := ih (z + 1) (by omega) (by omega)
        have hm := piMono (show n ≤ n + 1 by omega)
        have hsum : z + (n + 1) = z + 1 + n := by omega
        rw [hsum]
        omega
  exact general y x hx h390
