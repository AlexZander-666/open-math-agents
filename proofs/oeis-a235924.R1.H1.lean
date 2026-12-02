import OMAReductions.R_oeis_a235924_R1

/-!
Finite certificates for the A235924 conjecture on the interval from 38 through 1000.
The prime ranks are certified by bounded trial division and exact counting.
The representation witnesses are checked in twenty finite intervals.
-/

namespace A235924PrimeCertificate

def fastPrime (p : ℕ) : Prop :=
  2 ≤ p ∧
    (List.range 130).all
      (fun m => decide (2 ≤ m → m < p → ¬ m ∣ p)) = true

instance (p : ℕ) : Decidable (fastPrime p) := by
  unfold fastPrime
  infer_instance

theorem fastPrime_iff (p : ℕ) (hp : p < 130 * 130) :
    fastPrime p ↔ Nat.Prime p := by
  constructor
  · intro h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨h.1, ?_⟩
    intro m hm2 hm
    have hsq : m * m ≤ p := Nat.le_sqrt.mp hm
    have hm130 : m < 130 := by
      by_contra h
      have hle : 130 ≤ m := Nat.le_of_not_gt h
      have hmul : 130 * 130 ≤ m * m := Nat.mul_le_mul hle hle
      exact (Nat.not_lt_of_ge (hmul.trans hsq)) hp
    have hmp : m < p := hm.trans_lt (Nat.sqrt_lt_self h.1)
    have ht := List.all_eq_true.mp h.2 m (List.mem_range.mpr hm130)
    exact (of_decide_eq_true ht) hm2 hmp
  · intro h
    refine ⟨h.two_le, ?_⟩
    apply List.all_eq_true.mpr
    intro m _
    exact decide_eq_true
      (fun hm2 hmp => (Nat.prime_def_lt'.mp h).2 m hm2 hmp)

theorem count_prime_eq (n : ℕ) (hn : n ≤ 130 * 130) :
    Nat.count Nat.Prime n = Nat.count fastPrime n := by
  unfold Nat.count
  apply List.countP_congr
  intro k hk
  have hk' : k < 130 * 130 := (List.mem_range.mp hk).trans_le hn
  change
    (decide (Nat.Prime k) = true) ↔
      (decide (fastPrime k) = true)
  constructor
  · intro h
    exact decide_eq_true
      ((fastPrime_iff k hk').mpr (of_decide_eq_true h))
  · intro h
    exact decide_eq_true
      ((fastPrime_iff k hk').mp (of_decide_eq_true h))

theorem count_step (a b c d : ℕ)
    (ha : Nat.count fastPrime a = c)
    (hb : Nat.count (fun k => fastPrime (a + k)) b = d) :
    Nat.count fastPrime (a + b) = c + d :=
  (Nat.count_add fastPrime a b).trans
    (congrArg₂ Nat.add ha hb)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_59 : Nat.count fastPrime 59 = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_83 : Nat.count fastPrime 83 = 22 := by
  exact count_step 59 24 16 6 count_59 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_179 : Nat.count fastPrime 179 = 40 := by
  exact count_step 83 96 22 18 count_83 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_191 : Nat.count fastPrime 191 = 42 := by
  exact count_step 179 12 40 2 count_179 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_283 : Nat.count fastPrime 283 = 60 := by
  exact count_step 191 92 42 18 count_191 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_431 : Nat.count fastPrime 431 = 82 := by
  exact count_step 283 148 60 22 count_283 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_797 : Nat.count fastPrime 797 = 138 := by
  exact count_step 431 366 82 56 count_431 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_1087 : Nat.count fastPrime 1087 = 180 := by
  exact count_step 797 290 138 42 count_797 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_1409 : Nat.count fastPrime 1409 = 222 := by
  exact count_step 1087 322 180 42 count_1087 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_1741 : Nat.count fastPrime 1741 = 270 := by
  exact count_step 1409 332 222 48 count_1409 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_2063 : Nat.count fastPrime 2063 = 310 := by
  exact count_step 1741 322 270 40 count_1741 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_2269 : Nat.count fastPrime 2269 = 336 := by
  exact count_step 2063 206 310 26 count_2063 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_2351 : Nat.count fastPrime 2351 = 348 := by
  exact count_step 2269 82 336 12 count_2269 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_7057 : Nat.count fastPrime 7057 = 906 := by
  exact count_step 2351 4706 348 558 count_2351 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_12301 : Nat.count fastPrime 12301 = 1470 := by
  exact count_step 7057 5244 906 564 count_7057 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_14969 : Nat.count fastPrime 14969 = 1752 := by
  exact count_step 12301 2668 1470 282 count_12301 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem count_16703 : Nat.count fastPrime 16703 = 1932 := by
  exact count_step 14969 1734 1752 180 count_14969 (by decide +kernel)

theorem prime_from_check (p : ℕ)
    (h : p < 130 * 130 ∧ fastPrime p) : Nat.Prime p :=
  (fastPrime_iff p h.1).mp h.2

theorem nth_of_count (p i : ℕ)
    (hp : p < 130 * 130 ∧ fastPrime p)
    (hc : Nat.count fastPrime p = i) :
    Nat.nth Nat.Prime i = p := by
  have hx := Nat.nth_count (prime_from_check p hp)
  rw [count_prime_eq p (Nat.le_of_lt hp.1), hc] at hx
  exact hx

theorem nth_16 : Nat.nth Nat.Prime 16 = 59 :=
  nth_of_count 59 16 (by decide +kernel) count_59

theorem nth_22 : Nat.nth Nat.Prime 22 = 83 :=
  nth_of_count 83 22 (by decide +kernel) count_83

theorem nth_40 : Nat.nth Nat.Prime 40 = 179 :=
  nth_of_count 179 40 (by decide +kernel) count_179

theorem nth_42 : Nat.nth Nat.Prime 42 = 191 :=
  nth_of_count 191 42 (by decide +kernel) count_191

theorem nth_60 : Nat.nth Nat.Prime 60 = 283 :=
  nth_of_count 283 60 (by decide +kernel) count_283

theorem nth_82 : Nat.nth Nat.Prime 82 = 431 :=
  nth_of_count 431 82 (by decide +kernel) count_431

theorem nth_138 : Nat.nth Nat.Prime 138 = 797 :=
  nth_of_count 797 138 (by decide +kernel) count_797

theorem nth_180 : Nat.nth Nat.Prime 180 = 1087 :=
  nth_of_count 1087 180 (by decide +kernel) count_1087

theorem nth_222 : Nat.nth Nat.Prime 222 = 1409 :=
  nth_of_count 1409 222 (by decide +kernel) count_1409

theorem nth_270 : Nat.nth Nat.Prime 270 = 1741 :=
  nth_of_count 1741 270 (by decide +kernel) count_1741

theorem nth_310 : Nat.nth Nat.Prime 310 = 2063 :=
  nth_of_count 2063 310 (by decide +kernel) count_2063

theorem nth_336 : Nat.nth Nat.Prime 336 = 2269 :=
  nth_of_count 2269 336 (by decide +kernel) count_2269

theorem nth_348 : Nat.nth Nat.Prime 348 = 2351 :=
  nth_of_count 2351 348 (by decide +kernel) count_2351

theorem nth_906 : Nat.nth Nat.Prime 906 = 7057 :=
  nth_of_count 7057 906 (by decide +kernel) count_7057

theorem nth_1470 : Nat.nth Nat.Prime 1470 = 12301 :=
  nth_of_count 12301 1470 (by decide +kernel) count_12301

theorem nth_1752 : Nat.nth Nat.Prime 1752 = 14969 :=
  nth_of_count 14969 1752 (by decide +kernel) count_14969

theorem nth_1932 : Nat.nth Nat.Prime 1932 = 16703 :=
  nth_of_count 16703 1932 (by decide +kernel) count_16703

def Chain (p : ℕ) : Prop :=
  let q := Nat.nth Nat.Prime (p - 1) - p + 1
  Nat.Prime p ∧ Nat.Prime q ∧
    Nat.Prime (Nat.nth Nat.Prime (q - 1) - q + 1)

theorem chain_17 : Chain 17 := by
  unfold Chain
  rw [nth_16]
  change Nat.Prime 17 ∧ Nat.Prime 43 ∧
    Nat.Prime (Nat.nth Nat.Prime 42 - 43 + 1)
  rw [nth_42]
  exact ⟨prime_from_check 17 (by decide +kernel),
    prime_from_check 43 (by decide +kernel),
    prime_from_check 149 (by decide +kernel)⟩

theorem chain_23 : Chain 23 := by
  unfold Chain
  rw [nth_22]
  change Nat.Prime 23 ∧ Nat.Prime 61 ∧
    Nat.Prime (Nat.nth Nat.Prime 60 - 61 + 1)
  rw [nth_60]
  exact ⟨prime_from_check 23 (by decide +kernel),
    prime_from_check 61 (by decide +kernel),
    prime_from_check 223 (by decide +kernel)⟩

theorem chain_41 : Chain 41 := by
  unfold Chain
  rw [nth_40]
  change Nat.Prime 41 ∧ Nat.Prime 139 ∧
    Nat.Prime (Nat.nth Nat.Prime 138 - 139 + 1)
  rw [nth_138]
  exact ⟨prime_from_check 41 (by decide +kernel),
    prime_from_check 139 (by decide +kernel),
    prime_from_check 659 (by decide +kernel)⟩

theorem chain_61 : Chain 61 := by
  unfold Chain
  rw [nth_60]
  change Nat.Prime 61 ∧ Nat.Prime 223 ∧
    Nat.Prime (Nat.nth Nat.Prime 222 - 223 + 1)
  rw [nth_222]
  exact ⟨prime_from_check 61 (by decide +kernel),
    prime_from_check 223 (by decide +kernel),
    prime_from_check 1187 (by decide +kernel)⟩

theorem chain_83 : Chain 83 := by
  unfold Chain
  rw [nth_82]
  change Nat.Prime 83 ∧ Nat.Prime 349 ∧
    Nat.Prime (Nat.nth Nat.Prime 348 - 349 + 1)
  rw [nth_348]
  exact ⟨prime_from_check 83 (by decide +kernel),
    prime_from_check 349 (by decide +kernel),
    prime_from_check 2003 (by decide +kernel)⟩

theorem chain_181 : Chain 181 := by
  unfold Chain
  rw [nth_180]
  change Nat.Prime 181 ∧ Nat.Prime 907 ∧
    Nat.Prime (Nat.nth Nat.Prime 906 - 907 + 1)
  rw [nth_906]
  exact ⟨prime_from_check 181 (by decide +kernel),
    prime_from_check 907 (by decide +kernel),
    prime_from_check 6151 (by decide +kernel)⟩

theorem chain_271 : Chain 271 := by
  unfold Chain
  rw [nth_270]
  change Nat.Prime 271 ∧ Nat.Prime 1471 ∧
    Nat.Prime (Nat.nth Nat.Prime 1470 - 1471 + 1)
  rw [nth_1470]
  exact ⟨prime_from_check 271 (by decide +kernel),
    prime_from_check 1471 (by decide +kernel),
    prime_from_check 10831 (by decide +kernel)⟩

theorem chain_311 : Chain 311 := by
  unfold Chain
  rw [nth_310]
  change Nat.Prime 311 ∧ Nat.Prime 1753 ∧
    Nat.Prime (Nat.nth Nat.Prime 1752 - 1753 + 1)
  rw [nth_1752]
  exact ⟨prime_from_check 311 (by decide +kernel),
    prime_from_check 1753 (by decide +kernel),
    prime_from_check 13217 (by decide +kernel)⟩

theorem chain_337 : Chain 337 := by
  unfold Chain
  rw [nth_336]
  change Nat.Prime 337 ∧ Nat.Prime 1933 ∧
    Nat.Prime (Nat.nth Nat.Prime 1932 - 1933 + 1)
  rw [nth_1932]
  exact ⟨prime_from_check 337 (by decide +kernel),
    prime_from_check 1933 (by decide +kernel),
    prime_from_check 14771 (by decide +kernel)⟩

theorem chains (p : ℕ)
    (hp : p ∈ ([17, 23, 41, 61, 83, 181, 271, 311, 337] : List ℕ)) :
    Chain p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chain_17
  · exact chain_23
  · exact chain_41
  · exact chain_61
  · exact chain_83
  · exact chain_181
  · exact chain_271
  · exact chain_311
  · exact chain_337

end A235924PrimeCertificate

namespace A235924Witnesses

def phiFast (n : ℕ) : ℕ :=
  (n / n.primeFactors.prod id) *
    n.primeFactors.prod (fun p => p - 1)

lemma phiFast_eq (n : ℕ) : phiFast n = n.totient :=
  (Nat.totient_eq_div_primeFactors_mul n).symm

def Good (n k : ℕ) : Prop :=
  0 < k ∧ k < n ∧
    3 ∣ phiFast (n - k) ∧
    phiFast k + phiFast (n - k) / 3 + 1 ∈
      ([17, 23, 41, 61, 83, 181, 271, 311, 337] : List ℕ)

instance (n k : ℕ) : Decidable (Good n k) := by
  unfold Good
  infer_instance

def hasWitness (n : ℕ) : Bool :=
  (List.range n).any (fun k => decide (Good n k))

lemma hasWitness_sound (n : ℕ) (h : hasWitness n = true) :
    ∃ k, Good n k := by
  unfold hasWitness at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  exact ⟨k, of_decide_eq_true hk⟩

def cover (lo len : ℕ) : Bool :=
  (List.range len).all (fun i => hasWitness (lo + i))

lemma cover_sound (lo len : ℕ) (h : cover lo len = true)
    (n : ℕ) (hn : lo ≤ n) (hn' : n < lo + len) :
    ∃ k, Good n k := by
  unfold cover at h
  have hi : n - lo ∈ List.range len := by
    apply List.mem_range.mpr
    omega
  have hw := List.all_eq_true.mp h (n - lo) hi
  have he : lo + (n - lo) = n := by omega
  rw [he] at hw
  exact hasWitness_sound n hw

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_38 : cover 38 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_88 : cover 88 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_138 : cover 138 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_188 : cover 188 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_238 : cover 238 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_288 : cover 288 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_338 : cover 338 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_388 : cover 388 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_438 : cover 438 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_488 : cover 488 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_538 : cover 538 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_588 : cover 588 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_638 : cover 638 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_688 : cover 688 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_738 : cover 738 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_788 : cover 788 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_838 : cover 838 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_888 : cover 888 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_938 : cover 938 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma cover_988 : cover 988 13 = true := by
  decide +kernel

lemma covered (n : ℕ) (hn : 37 < n) (hn' : n ≤ 1000) :
    ∃ k, Good n k := by
  by_cases h88 : n < 88
  · exact cover_sound 38 50 cover_38 n (by omega) (by omega)
  by_cases h138 : n < 138
  · exact cover_sound 88 50 cover_88 n (by omega) (by omega)
  by_cases h188 : n < 188
  · exact cover_sound 138 50 cover_138 n (by omega) (by omega)
  by_cases h238 : n < 238
  · exact cover_sound 188 50 cover_188 n (by omega) (by omega)
  by_cases h288 : n < 288
  · exact cover_sound 238 50 cover_238 n (by omega) (by omega)
  by_cases h338 : n < 338
  · exact cover_sound 288 50 cover_288 n (by omega) (by omega)
  by_cases h388 : n < 388
  · exact cover_sound 338 50 cover_338 n (by omega) (by omega)
  by_cases h438 : n < 438
  · exact cover_sound 388 50 cover_388 n (by omega) (by omega)
  by_cases h488 : n < 488
  · exact cover_sound 438 50 cover_438 n (by omega) (by omega)
  by_cases h538 : n < 538
  · exact cover_sound 488 50 cover_488 n (by omega) (by omega)
  by_cases h588 : n < 588
  · exact cover_sound 538 50 cover_538 n (by omega) (by omega)
  by_cases h638 : n < 638
  · exact cover_sound 588 50 cover_588 n (by omega) (by omega)
  by_cases h688 : n < 688
  · exact cover_sound 638 50 cover_638 n (by omega) (by omega)
  by_cases h738 : n < 738
  · exact cover_sound 688 50 cover_688 n (by omega) (by omega)
  by_cases h788 : n < 788
  · exact cover_sound 738 50 cover_738 n (by omega) (by omega)
  by_cases h838 : n < 838
  · exact cover_sound 788 50 cover_788 n (by omega) (by omega)
  by_cases h888 : n < 888
  · exact cover_sound 838 50 cover_838 n (by omega) (by omega)
  by_cases h938 : n < 938
  · exact cover_sound 888 50 cover_888 n (by omega) (by omega)
  by_cases h988 : n < 988
  · exact cover_sound 938 50 cover_938 n (by omega) (by omega)
  exact cover_sound 988 13 cover_988 n (by omega) (by omega)

open OMA.S_oeis_a235924

lemma good_P (n k : ℕ) (hg : Good n k) : P n k := by
  rcases hg with ⟨hk, hkn, hd, hp⟩
  rw [phiFast_eq] at hd
  have hpin :
      p n k ∈ ([17, 23, 41, 61, 83, 181, 271, 311, 337] : List ℕ) := by
    simpa only [phiFast_eq, p] using hp
  have hc := A235924PrimeCertificate.chains (p n k) hpin
  change
    (p n k).Prime ∧ (q n k).Prime ∧
      (pr (q n k) - q n k + 1).Prime at hc
  exact ⟨hk, hkn, hd, hc.1, hc.2.1, hc.2.2⟩

end A235924Witnesses

theorem OMA.solution : OMA.R_oeis_a235924_R1.H1 := by
  intro n hn hn'
  obtain ⟨k, hk⟩ := A235924Witnesses.covered n hn hn'
  have hP := A235924Witnesses.good_P n k hk
  have hf : Set.Finite {t : ℕ | OMA.S_oeis_a235924.P n t} :=
    (Set.finite_Iio n).subset (fun t ht => ht.2.1)
  exact (Set.ncard_pos hf).mpr ⟨k, hP⟩
