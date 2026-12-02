import OMAReductions.R_oeis_a342070_R2
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Factorial

/-!
Finite prime-count certificate, using blocks of thirty integers and monotone interval bounds.
The primality argument is adapted from the merged open-math-agents file
proofs/oeis-a342070.R1.H3.lean at commit
6ca9cc378a4738392d94fd80020c0c2f87e321ca,
blob 7396783e4a5b2941ff533dda6e12f4362cdc732b.
The reused source is licensed under Apache-2.0.
-/

namespace AdjacentPrimeIntervals

open scoped Nat.Prime

abbrev Reversal (a k : ℕ) : Prop :=
  2 * π ((a + 1) * k) < π (a * k) + π ((a + 2) * k)

def rawPrime (bound product n : ℕ) : Bool :=
  if n ≤ bound then decide (2 ≤ n ∧ n.minFac = n) else n.gcd product == 1

theorem rawPrime_spec {bound product n : ℕ}
    (hcover : ∀ d ≤ bound, 0 < d → d ∣ product)
    (hdiv : product ∣ bound.factorial)
    (hb : 1 ≤ bound) (hn : n < (bound + 1)^2) :
    rawPrime bound product n = true ↔ n.Prime := by
  by_cases h : n ≤ bound
  · simpa [rawPrime, h] using (Nat.prime_def_minFac (p := n)).symm
  · rw [rawPrime, if_neg h, beq_iff_eq]
    change n.Coprime product ↔ n.Prime
    constructor
    · intro hcop
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro d hd hds hnd
      have hroot : n.sqrt < bound + 1 :=
        Nat.sqrt_lt.mpr (by simpa [pow_two] using hn)
      have hg : d ∣ n.gcd product :=
        Nat.dvd_gcd hnd (hcover d (by omega) (by omega))
      rw [show n.gcd product = 1 from hcop] at hg
      have := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hg
      omega
    · intro hp
      have hfac : n.gcd bound.factorial = 1 :=
        hp.coprime_factorial_of_lt (by omega)
      have hdvd : n.gcd product ∣ n.gcd bound.factorial :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          ((Nat.gcd_dvd_right _ _).trans hdiv)
      rw [hfac] at hdvd
      exact Nat.dvd_one.mp hdvd

def divisorsChecked (product : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => (product % (n + 1) == 0) && divisorsChecked product n

theorem divisorsChecked_sound (product : ℕ) (bound : ℕ) :
    divisorsChecked product bound = true → ∀ d ≤ bound, 0 < d → d ∣ product := by
  induction bound with
  | zero =>
    intro h d hd hp
    omega
  | succ bound ih =>
    intro h d hd hp
    have hparts : product % (bound + 1) = 0 ∧ divisorsChecked product bound = true := by
      simpa only [divisorsChecked, Bool.and_eq_true_iff, beq_iff_eq] using h
    by_cases heq : d = bound + 1
    · subst d
      exact Nat.dvd_of_mod_eq_zero hparts.1
    · exact ih hparts.2 d (by omega) hp

end AdjacentPrimeIntervals

namespace PrimePairScan

open scoped Nat.Prime

def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) :
    forceNat n f = f n := by
  cases n <;> rfl

theorem count_succ (n : ℕ) :
    π (n + 1) = π n + (if (n + 1).Prime then 1 else 0) :=
  Nat.count_succ Nat.Prime (n + 1)

theorem not_prime_of_even_ne_two {n : ℕ}
    (heven : n % 2 = 0) (hne : n ≠ 2) : ¬ n.Prime := by
  intro hp
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
  rcases (Nat.dvd_prime hp).mp hdiv with h | h
  · omega
  · omega

def evenCeil (n : ℕ) : ℕ := 2 * ((n + 1) / 2)

theorem evenCeil_even (n : ℕ) : evenCeil n % 2 = 0 := by
  unfold evenCeil
  omega

theorem evenCeil_count (n : ℕ) :
    π (evenCeil n) = π n + if n = 1 then 1 else 0 := by
  by_cases hn : n = 1
  · subst n
    decide
  · rw [if_neg hn]
    have hcases : evenCeil n = n ∨ evenCeil n = n + 1 := by
      unfold evenCeil
      omega
    rcases hcases with heq | heq
    · rw [heq, Nat.add_zero]
    · have heven : (n + 1) % 2 = 0 := by
        rw [← heq]
        exact evenCeil_even n
      have hnot : ¬ (n + 1).Prime :=
        not_prime_of_even_ne_two heven (by omega)
      rw [heq, count_succ, if_neg hnot]

def evenStep (test : ℕ → Bool) (k : ℕ) : ℕ :=
  if k = 0 then 1 else if test (k + 1) then 1 else 0

theorem evenStep_spec {test : ℕ → Bool} {limit k : ℕ}
    (htest : ∀ n, n < limit → (test n = true ↔ n.Prime))
    (heven : k % 2 = 0) (hbound : k + 1 < limit) :
    π k + evenStep test k = π (k + 2) := by
  by_cases hk : k = 0
  · subst k
    simpa [evenStep] using (show π 0 + 1 = π 2 from by decide)
  · have hnot : ¬ (k + 2).Prime :=
      not_prime_of_even_ne_two (by omega) (by omega)
    have hsecond : π (k + 2) =
        π (k + 1) + (if (k + 2).Prime then 1 else 0) := by
      simpa only [Nat.add_assoc] using count_succ (k + 1)
    rw [if_neg hnot, Nat.add_zero] at hsecond
    rw [hsecond, count_succ, evenStep, if_neg hk]
    simp only [htest (k + 1) hbound, Nat.add_zero]

def pairScan (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, count => count
  | pairs + 1, k, count =>
      forceNat (k + 2) (fun next =>
        forceNat (count + evenStep test k) (fun value =>
          pairScan test pairs next value))

theorem pairScan_spec {test : ℕ → Bool} {limit : ℕ}
    (htest : ∀ n, n < limit → (test n = true ↔ n.Prime))
    {pairs k : ℕ} (heven : k % 2 = 0) (hbound : k + 2 * pairs ≤ limit) :
    pairScan test pairs k (π k) = π (k + 2 * pairs) := by
  induction pairs generalizing k with
  | zero => rfl
  | succ pairs ih =>
    have hnext := evenStep_spec htest heven (show k + 1 < limit by omega)
    simp only [pairScan, forceNat_eq]
    rw [hnext]
    have hrec := ih (k := k + 2) (by omega) (by omega)
    rw [hrec]
    congr 1
    omega

def scan (test : ℕ → Bool) (length k count : ℕ) : ℕ :=
  let start := evenCeil k
  let stop := evenCeil (k + length)
  let pairs := (stop - start) / 2
  pairScan test pairs start (count + if k = 1 then 1 else 0) -
    if k + length = 1 then 1 else 0

theorem scan_spec {test : ℕ → Bool} {limit : ℕ}
    (htest : ∀ n, n < limit → (test n = true ↔ n.Prime))
    {length k : ℕ} (hbound : k + length < limit) :
    scan test length k (π k) = π (k + length) := by
  have hstartEven := evenCeil_even k
  have hstopEven := evenCeil_even (k + length)
  have horder : evenCeil k ≤ evenCeil (k + length) := by
    unfold evenCeil
    omega
  have hsum : evenCeil k +
      2 * ((evenCeil (k + length) - evenCeil k) / 2) = evenCeil (k + length) := by
    omega
  have hlimit : evenCeil (k + length) ≤ limit := by
    unfold evenCeil
    omega
  have hcalc := pairScan_spec htest
    (pairs := (evenCeil (k + length) - evenCeil k) / 2)
    (k := evenCeil k) hstartEven (by omega)
  dsimp only [scan]
  rw [← evenCeil_count k, hcalc, hsum, evenCeil_count (k + length)]
  omega

end PrimePairScan

namespace PrimeWheel30Scan

open scoped Nat.Prime

theorem not_prime_of_small_divisor {n d : ℕ}
    (hdiv : n % d = 0) (hd : 2 ≤ d) (hlarge : d < n) : ¬ n.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdiv) with h | h
  · omega
  · omega

def blockStep (test : ℕ → Bool) (k : ℕ) : ℕ :=
  if k = 0 then 10 else
    (if test (k + 1) then 1 else 0) +
    (if test (k + 7) then 1 else 0) +
    (if test (k + 11) then 1 else 0) +
    (if test (k + 13) then 1 else 0) +
    (if test (k + 17) then 1 else 0) +
    (if test (k + 19) then 1 else 0) +
    (if test (k + 23) then 1 else 0) +
    (if test (k + 29) then 1 else 0)

theorem blockStep_spec {test : ℕ → Bool} {limit k : ℕ}
    (htest : ∀ n, n < limit → (test n = true ↔ n.Prime))
    (hmod : k % 30 = 0) (hbound : k + 30 ≤ limit) :
    π k + blockStep test k = π (k + 30) := by
  by_cases hk : k = 0
  · subst k
    simpa [blockStep] using (show π 0 + 10 = π 30 from by decide)
  · have hk30 : 30 ≤ k := by omega
    have c2 (r : ℕ) (hr : r % 2 = 0) : ¬ (k + r).Prime :=
      not_prime_of_small_divisor (d := 2) (by omega) (by decide) (by omega)
    have c3 (r : ℕ) (hr : r % 3 = 0) : ¬ (k + r).Prime :=
      not_prime_of_small_divisor (d := 3) (by omega) (by decide) (by omega)
    have c5 (r : ℕ) (hr : r % 5 = 0) : ¬ (k + r).Prime :=
      not_prime_of_small_divisor (d := 5) (by omega) (by decide) (by omega)
    have np2 := c2 2 (by decide)
    have np3 := c3 3 (by decide)
    have np4 := c2 4 (by decide)
    have np5 := c5 5 (by decide)
    have np6 := c2 6 (by decide)
    have np8 := c2 8 (by decide)
    have np9 := c3 9 (by decide)
    have np10 := c2 10 (by decide)
    have np12 := c2 12 (by decide)
    have np14 := c2 14 (by decide)
    have np15 := c3 15 (by decide)
    have np16 := c2 16 (by decide)
    have np18 := c2 18 (by decide)
    have np20 := c2 20 (by decide)
    have np21 := c3 21 (by decide)
    have np22 := c2 22 (by decide)
    have np24 := c2 24 (by decide)
    have np25 := c5 25 (by decide)
    have np26 := c2 26 (by decide)
    have np27 := c3 27 (by decide)
    have np28 := c2 28 (by decide)
    have np30 := c2 30 (by decide)
    have step (r : ℕ) : π (k + (r + 1)) =
        π (k + r) + (if (k + (r + 1)).Prime then 1 else 0) := by
      simpa only [Nat.add_assoc] using PrimePairScan.count_succ (k + r)
    rw [blockStep, if_neg hk]
    simp only [htest (k + 1) (by omega), htest (k + 7) (by omega),
      htest (k + 11) (by omega), htest (k + 13) (by omega),
      htest (k + 17) (by omega), htest (k + 19) (by omega),
      htest (k + 23) (by omega), htest (k + 29) (by omega)]
    rw [step 29, step 28, step 27, step 26, step 25, step 24, step 23,
      step 22, step 21, step 20, step 19, step 18, step 17, step 16,
      step 15, step 14, step 13, step 12, step 11, step 10, step 9,
      step 8, step 7, step 6, step 5, step 4, step 3, step 2, step 1, step 0]
    simp only [if_neg np2, if_neg np3, if_neg np4, if_neg np5, if_neg np6,
      if_neg np8, if_neg np9, if_neg np10, if_neg np12, if_neg np14,
      if_neg np15, if_neg np16, if_neg np18, if_neg np20, if_neg np21,
      if_neg np22, if_neg np24, if_neg np25, if_neg np26, if_neg np27,
      if_neg np28, if_neg np30, Nat.add_zero, Nat.add_assoc]

def blockScan (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, count => count
  | blocks + 1, k, count =>
      PrimePairScan.forceNat (k + 30) (fun next =>
        PrimePairScan.forceNat (count + blockStep test k) (fun value =>
          blockScan test blocks next value))

theorem blockScan_spec {test : ℕ → Bool} {limit : ℕ}
    (htest : ∀ n, n < limit → (test n = true ↔ n.Prime))
    {blocks k : ℕ} (hmod : k % 30 = 0) (hbound : k + 30 * blocks ≤ limit) :
    blockScan test blocks k (π k) = π (k + 30 * blocks) := by
  induction blocks generalizing k with
  | zero => rfl
  | succ blocks ih =>
    have hnext := blockStep_spec htest hmod (show k + 30 ≤ limit by omega)
    simp only [blockScan, PrimePairScan.forceNat_eq]
    rw [hnext]
    have hrec := ih (k := k + 30) (by omega) (by omega)
    rw [hrec]
    congr 1
    omega

def ceiling30 (n : ℕ) : ℕ := 30 * ((n + 29) / 30)

def scan (test : ℕ → Bool) (length k count : ℕ) : ℕ :=
  let finish := k + length
  let start := ceiling30 k
  if finish < start then PrimePairScan.scan test length k count else
    let prefixCount := PrimePairScan.scan test (start - k) k count
    let blocks := (finish - start) / 30
    let stop := start + 30 * blocks
    let middle := blockScan test blocks start prefixCount
    PrimePairScan.scan test (finish - stop) stop middle

theorem scan_spec {test : ℕ → Bool} {limit : ℕ}
    (htest : ∀ n, n < limit → (test n = true ↔ n.Prime))
    {length k : ℕ} (hbound : k + length < limit) :
    scan test length k (π k) = π (k + length) := by
  dsimp only [scan]
  split
  · exact PrimePairScan.scan_spec htest hbound
  · rename_i hlong
    let start := ceiling30 k
    let blocks := (k + length - start) / 30
    let stop := start + 30 * blocks
    have hstart : k ≤ start := by
      dsimp [start, ceiling30]
      omega
    have hstart_le : start ≤ k + length := by
      dsimp [start]
      omega
    have hmod : start % 30 = 0 := by
      dsimp [start, ceiling30]
      omega
    have hstop : stop ≤ k + length := by
      dsimp [stop, blocks]
      omega
    have hprefixSum : k + (start - k) = start := by omega
    have hprefix : PrimePairScan.scan test (start - k) k (π k) = π start := by
      have h := PrimePairScan.scan_spec htest
        (length := start - k) (k := k) (by omega)
      simpa only [hprefixSum] using h
    have hbody : blockScan test blocks start (π start) = π stop := by
      apply blockScan_spec htest hmod
      change stop ≤ limit
      omega
    have htailSum : stop + (k + length - stop) = k + length := by omega
    have htail : PrimePairScan.scan test (k + length - stop) stop (π stop) =
        π (k + length) := by
      have h := PrimePairScan.scan_spec htest
        (length := k + length - stop) (k := stop) (by omega)
      simpa only [htailSum] using h
    change PrimePairScan.scan test (k + length - stop) stop
      (blockScan test blocks start
        (PrimePairScan.scan test (start - k) k (π k))) = π (k + length)
    rw [hprefix, hbody, htail]

end PrimeWheel30Scan

namespace PrimeCountChain

open scoped Nat.Prime
open PrimeWheel30Scan

def countsChecked (test : ℕ → Bool) (limit : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | k, count, (j, value) :: rest =>
      decide (k ≤ j ∧ j < limit) &&
        ((scan test (j - k) k count == value) &&
          countsChecked test limit j value rest)

theorem countsChecked_sound {test : ℕ → Bool} {limit : ℕ}
    (htest : ∀ n, n < limit → (test n = true ↔ n.Prime))
    (xs : List (ℕ × ℕ)) :
    ∀ k count, π k = count → countsChecked test limit k count xs = true →
      ∀ p ∈ xs, π p.1 = p.2 := by
  induction xs with
  | nil =>
    intro k count hstart hcheck p hp
    simp at hp
  | cons entry xs ih =>
    rcases entry with ⟨j, value⟩
    intro k count hstart hcheck p hp
    have hparts : (k ≤ j ∧ j < limit) ∧
        scan test (j - k) k count = value ∧
        countsChecked test limit j value xs = true := by
      simpa only [countsChecked, Bool.and_eq_true_iff, decide_eq_true_eq,
        beq_iff_eq] using hcheck
    rcases hparts with ⟨⟨hle, hbound⟩, hscan, hrest⟩
    have hsum : k + (j - k) = j := by omega
    have hcalc := scan_spec htest (length := j - k) (k := k) (by omega)
    rw [hstart, hsum] at hcalc
    have hvalue : π j = value := hcalc.symm.trans hscan
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hvalue
    · exact ih j value hvalue hrest p hp

structure CountChunk where
  start : ℕ × ℕ
  values : List (ℕ × ℕ)

def chunkChecked (test : ℕ → Bool) (limit : ℕ) (chunk : CountChunk) : Bool :=
  countsChecked test limit chunk.start.1 chunk.start.2 chunk.values

def linkedChunks : (ℕ × ℕ) → List CountChunk → Bool
  | _, [] => true
  | start, chunk :: rest =>
      (chunk.start == start) &&
        linkedChunks (chunk.values.getLastD chunk.start) rest

theorem linkedChunks_sound {test : ℕ → Bool} {limit : ℕ}
    (htest : ∀ n, n < limit → (test n = true ↔ n.Prime))
    (chunks : List CountChunk) :
    ∀ start : ℕ × ℕ, π start.1 = start.2 →
      linkedChunks start chunks = true →
      (∀ c ∈ chunks, chunkChecked test limit c = true) →
      ∀ p ∈ chunks.flatMap CountChunk.values, π p.1 = p.2 := by
  induction chunks with
  | nil =>
    intro start hstart hlinked hchecked p hp
    simp at hp
  | cons c chunks ih =>
    intro start hstart hlinked hchecked p hp
    have hparts : c.start = start ∧
        linkedChunks (c.values.getLastD c.start) chunks = true := by
      simpa only [linkedChunks, Bool.and_eq_true_iff, beq_iff_eq] using hlinked
    have hbase : π c.start.1 = c.start.2 := by
      rw [hparts.1]
      exact hstart
    have hvalues := countsChecked_sound htest c.values c.start.1 c.start.2
      hbase (hchecked c (by simp))
    have hlast : π (c.values.getLastD c.start).1 =
        (c.values.getLastD c.start).2 := by
      have hmem : c.values.getLastD c.start ∈ c.start :: c.values :=
        List.getLastD_mem_cons
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · rw [heq]
        exact hbase
      · exact hvalues _ hmem
    have htail := ih (c.values.getLastD c.start) hlast hparts.2
      (fun c hc => hchecked c (List.mem_cons_of_mem _ hc))
    simp only [List.flatMap_cons, List.mem_append] at hp
    rcases hp with hp | hp
    · exact hvalues p hp
    · exact htail p hp

end PrimeCountChain

namespace PrimeCountChain

open scoped Nat.Prime

def lookup : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (key, value) :: rest, n =>
      if n == key then some value else lookup rest n

theorem lookup_sound {counts : List (ℕ × ℕ)} :
    (∀ p ∈ counts, π p.1 = p.2) →
      ∀ {n c : ℕ}, lookup counts n = some c → π n = c := by
  induction counts with
  | nil =>
    intro _ n c hlookup
    simp [lookup] at hlookup
  | cons entry rest ih =>
    rcases entry with ⟨key, value⟩
    intro hcounts n c hlookup
    by_cases hkey : n = key
    · subst n
      have hvalue : value = c := by simpa [lookup] using hlookup
      have hprime := hcounts (key, value) (by simp)
      simpa only [Prod.fst, Prod.snd, hvalue] using hprime
    · apply ih (fun p hp => hcounts p (List.mem_cons_of_mem _ hp))
      simpa [lookup, hkey] using hlookup

end PrimeCountChain

namespace PrimeCountChain

open scoped Nat.Prime

def chunkLookup : List CountChunk → ℕ → Option ℕ
  | [], _ => none
  | [c], n => lookup c.values n
  | c :: d :: rest, n =>
      if n ≤ d.start.1 then lookup c.values n else chunkLookup (d :: rest) n

theorem chunkLookup_sound {chunks : List CountChunk} :
    (∀ p ∈ chunks.flatMap CountChunk.values, π p.1 = p.2) →
      ∀ {n value : ℕ}, chunkLookup chunks n = some value → π n = value := by
  induction chunks with
  | nil =>
    intro _ n value hlookup
    simp [chunkLookup] at hlookup
  | cons c chunks ih =>
    intro hcounts n value hlookup
    have hhead : ∀ p ∈ c.values, π p.1 = p.2 := by
      intro p hp
      apply hcounts p
      simp only [List.flatMap_cons, List.mem_append]
      exact Or.inl hp
    have htail : ∀ p ∈ chunks.flatMap CountChunk.values, π p.1 = p.2 := by
      intro p hp
      apply hcounts p
      simp only [List.flatMap_cons, List.mem_append]
      exact Or.inr hp
    cases chunks with
    | nil =>
      apply lookup_sound hhead
      simpa only [chunkLookup] using hlookup
    | cons d rest =>
      by_cases hnext : n ≤ d.start.1
      · apply lookup_sound hhead
        simpa only [chunkLookup, if_pos hnext] using hlookup
      · apply ih htail
        simpa only [chunkLookup, if_neg hnext] using hlookup

def chunkValidIntervalBool (chunks : List CountChunk) (lo hi : ℕ) : Bool :=
  match chunkLookup chunks hi, chunkLookup chunks (2 * lo), chunkLookup chunks (3 * hi) with
  | some a, some b, some c => decide (a + c ≤ 2 * b)
  | _, _, _ => false

theorem chunkValidIntervalBool_sound {chunks : List CountChunk} {lo hi : ℕ}
    (hcounts : ∀ p ∈ chunks.flatMap CountChunk.values, π p.1 = p.2)
    (hvalid : chunkValidIntervalBool chunks lo hi = true) {k : ℕ}
    (hlo : lo ≤ k) (hhi : k ≤ hi) :
    π (3 * k) - π (2 * k) ≤ π (2 * k) - π k := by
  cases ha : chunkLookup chunks hi with
  | none => simp [chunkValidIntervalBool, ha] at hvalid
  | some a =>
    cases hb : chunkLookup chunks (2 * lo) with
    | none => simp [chunkValidIntervalBool, ha, hb] at hvalid
    | some b =>
      cases hc : chunkLookup chunks (3 * hi) with
      | none => simp [chunkValidIntervalBool, ha, hb, hc] at hvalid
      | some c =>
        have hsum : a + c ≤ 2 * b := by
          simpa [chunkValidIntervalBool, ha, hb, hc] using hvalid
        have cHi : π hi = a := chunkLookup_sound hcounts ha
        have cTwiceLo : π (2 * lo) = b := chunkLookup_sound hcounts hb
        have cThriceHi : π (3 * hi) = c := chunkLookup_sound hcounts hc
        have upperLo := Nat.monotone_primeCounting hhi
        have lowerMid := Nat.monotone_primeCounting (Nat.mul_le_mul_left 2 hlo)
        have upperHi := Nat.monotone_primeCounting (Nat.mul_le_mul_left 3 hhi)
        rw [cHi] at upperLo
        rw [cTwiceLo] at lowerMid
        rw [cThriceHi] at upperHi
        omega

def chunkCoveredEnds (chunks : List CountChunk) (stop : ℕ) :
    ℕ → List ℕ → Bool
  | next, [] => decide (stop < next)
  | next, hi :: rest =>
      decide (next ≤ hi ∧ hi ≤ stop) &&
        (chunkValidIntervalBool chunks next hi &&
          chunkCoveredEnds chunks stop (hi + 1) rest)

theorem chunkCoveredEnds_sound {chunks : List CountChunk}
    (hcounts : ∀ p ∈ chunks.flatMap CountChunk.values, π p.1 = p.2)
    (stop : ℕ) (xs : List ℕ) :
    ∀ next, chunkCoveredEnds chunks stop next xs = true →
      ∀ k, next ≤ k → k ≤ stop →
        π (3 * k) - π (2 * k) ≤ π (2 * k) - π k := by
  induction xs with
  | nil =>
    intro next hcheck k hlo hhi
    have hstop : stop < next := by
      simpa only [chunkCoveredEnds, decide_eq_true_eq] using hcheck
    omega
  | cons hi xs ih =>
    intro next hcheck k hlo hhi
    have hparts : (next ≤ hi ∧ hi ≤ stop) ∧
        chunkValidIntervalBool chunks next hi = true ∧
        chunkCoveredEnds chunks stop (hi + 1) xs = true := by
      simpa only [chunkCoveredEnds, Bool.and_eq_true_iff, decide_eq_true_eq] using hcheck
    rcases hparts with ⟨⟨hnext, hstop⟩, hvalid, hrest⟩
    by_cases hk : k ≤ hi
    · exact chunkValidIntervalBool_sound hcounts hvalid hlo hk
    · exact ih (hi + 1) hrest k (by omega) hhi

theorem chunkCompactCoverage {chunks : List CountChunk} {ends : List ℕ}
    (hcounts : ∀ p ∈ chunks.flatMap CountChunk.values, π p.1 = p.2)
    (hcheck : chunkCoveredEnds chunks 758710 1324 ends = true) :
    ∀ k : ℕ, 1323 < k → k < 758711 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k := by
  intro k hlo hhi
  exact chunkCoveredEnds_sound hcounts 758710 ends 1324 hcheck k (by omega) (by omega)

end PrimeCountChain

namespace PrimeCountCertificate

open scoped Nat.Prime
open PrimeCountChain

private def product : ℕ :=
  0x2b1a436c7313136f68270ec4684ae961fc8d090d147c46de92a89dc18679cab0f8fc07af5ae942487e20d88a579946cfde9fde0415cc54924c4e7b1ad6702e5250c9454c5d00a867ec794e776bf61e84055ab55f1b05d1ec803d61b14be57fe23320b3a60328c36d456d618ba2c2dc61cd505257f0f362048f94b22e736cc1897ca374dd638e2b7d14af4306615bc23c4641ef513039ff8765a4ebe4e3144bf4aba91c40d9c4455c779d7876f404dfea4517c613484ff4750e2e9733d1a285b5e3c861185625878e341b88bcc5a5e7b85208de9cf0a93bd289b57f2f1ac86a1a87d2049b83081b36f2c830fd5e259653af99d95cf481cddab2ccbbcc54ea36c0690a7c65d37aaf085db4f9e4b01725400

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem product_cover :
    ∀ d ≤ 1508, 0 < d → d ∣ product := by
  exact AdjacentPrimeIntervals.divisorsChecked_sound product 1508 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem product_dvd_factorial :
    product ∣ (1508 : ℕ).factorial := by
  decide +kernel

private def test (n : ℕ) : Bool :=
  AdjacentPrimeIntervals.rawPrime 1508 product n

private theorem test_correct (n : ℕ) (hn : n < 2277081) :
    test n = true ↔ n.Prime :=
  AdjacentPrimeIntervals.rawPrime_spec product_cover product_dvd_factorial
    (by decide) hn

private def c0 : CountChunk :=
  ⟨(0, 0),
   [(1323, 216), (1329, 217), (1337, 217), (1349, 217), (1375, 220),
    (1410, 223), (1446, 228), (1480, 233), (1506, 239), (1534, 242),
    (1559, 246), (1582, 249), (1596, 250), (1612, 254), (1634, 258),
    (1655, 259), (1666, 261), (1692, 263), (1715, 267), (1732, 269),
    (1753, 273), (1774, 274), (1806, 279), (1839, 282), (1879, 289),
    (1906, 291), (1940, 295), (1975, 298), (2022, 306), (2062, 310),
    (2092, 316), (2122, 319), (2157, 325), (2202, 327), (2238, 332),
    (2274, 338), (2315, 344), (2339, 346), (2380, 352), (2412, 358),
    (2449, 363), (2477, 367), (2515, 368), (2560, 375), (2616, 379),
    (2646, 382), (2648, 383), (2660, 385), (2664, 386), (2676, 387),
    (2698, 392), (2700, 393), (2723, 397), (2752, 401), (2762, 402),
    (2806, 409), (2822, 410), (2845, 413), (2893, 418), (2894, 418),
    (2934, 423), (2962, 426), (2999, 430), (3014, 432)]⟩

private def c1 : CountChunk :=
  ⟨(3014, 432),
   [(3042, 436), (3070, 439), (3082, 440), (3120, 444), (3132, 445),
    (3166, 447), (3177, 449), (3194, 452), (3226, 456), (3239, 457),
    (3270, 461), (3294, 462), (3312, 465), (3334, 470), (3346, 471),
    (3386, 476), (3390, 477), (3432, 480), (3440, 481), (3466, 485),
    (3495, 488), (3508, 489), (3550, 497), (3555, 497), (3614, 505),
    (3615, 505), (3672, 512), (3680, 514), (3720, 519), (3757, 522),
    (3760, 522), (3797, 528), (3814, 529), (3864, 536), (3882, 538),
    (3940, 546), (3952, 548), (3969, 549), (3987, 549), (4006, 552),
    (4011, 553), (4046, 557), (4047, 557), (4067, 560), (4125, 566),
    (4126, 566), (4179, 574), (4186, 574), (4228, 578), (4230, 579),
    (4246, 582), (4273, 587), (4316, 590), (4319, 590), (4338, 592),
    (4356, 594), (4406, 599), (4409, 600), (4440, 602), (4470, 607),
    (4478, 607), (4518, 613), (4539, 615), (4550, 617)]⟩

private def c2 : CountChunk :=
  ⟨(4550, 617),
   [(4602, 622), (4632, 624), (4666, 631), (4677, 632), (4680, 633),
    (4732, 638), (4746, 639), (4762, 641), (4788, 643), (4820, 649),
    (4826, 649), (4836, 650), (4900, 654), (4902, 654), (4912, 656),
    (4956, 662), (4965, 663), (4998, 668), (5032, 674), (5076, 677),
    (5086, 679), (5122, 685), (5145, 685), (5170, 688), (5196, 691),
    (5234, 696), (5259, 697), (5262, 698), (5322, 704), (5330, 705),
    (5350, 707), (5398, 711), (5418, 715), (5433, 717), (5448, 720),
    (5517, 728), (5518, 728), (5526, 730), (5587, 737), (5614, 738),
    (5637, 739), (5673, 747), (5692, 749), (5718, 753), (5746, 756),
    (5788, 759), (5820, 763), (5823, 764), (5870, 773), (5874, 773),
    (5925, 778), (5927, 779), (5990, 783), (6000, 783), (6066, 790),
    (6086, 793), (6130, 798), (6166, 803), (6186, 804), (6195, 804),
    (6265, 814), (6266, 814), (6276, 816), (6356, 827)]⟩

private def c3 : CountChunk :=
  ⟨(6356, 827),
   [(6357, 827), (6366, 829), (6471, 839), (6472, 839), (6480, 840),
    (6575, 850), (6590, 852), (6606, 853), (6683, 861), (6694, 863),
    (6714, 866), (6782, 873), (6785, 873), (6822, 876), (6879, 885),
    (6882, 885), (6945, 890), (6990, 898), (6992, 899), (7017, 902),
    (7102, 909), (7112, 911), (7140, 914), (7192, 918), (7232, 924),
    (7236, 924), (7252, 927), (7332, 934), (7346, 935), (7347, 935),
    (7424, 941), (7431, 941), (7442, 942), (7516, 951), (7536, 954),
    (7545, 956), (7596, 965), (7620, 967), (7680, 973), (7705, 978),
    (7730, 981), (7824, 989), (7848, 991), (7882, 996), (7942, 1003),
    (7992, 1006), (8014, 1009), (8052, 1011), (8094, 1018), (8136, 1022),
    (8169, 1025), (8183, 1027), (8254, 1035), (8286, 1038), (8307, 1042),
    (8360, 1046), (8418, 1051), (8430, 1054), (8458, 1057), (8535, 1063),
    (8544, 1066), (8548, 1066), (8640, 1075), (8667, 1078)]⟩

private def c4 : CountChunk :=
  ⟨(8667, 1078),
   [(8679, 1080), (8714, 1086), (8778, 1093), (8802, 1095), (8820, 1098),
    (8900, 1108), (8942, 1112), (8997, 1116), (9012, 1120), (9080, 1127),
    (9126, 1130), (9143, 1133), (9206, 1141), (9246, 1146), (9282, 1149),
    (9334, 1154), (9396, 1161), (9435, 1168), (9466, 1172), (9531, 1179),
    (9543, 1181), (9642, 1190), (9717, 1197), (9732, 1199), (9826, 1211),
    (9828, 1211), (9882, 1218), (9928, 1223), (9998, 1229), (10038, 1232),
    (10045, 1233), (10169, 1249), (10170, 1249), (10174, 1249), (10293, 1262),
    (10320, 1265), (10342, 1269), (10417, 1274), (10485, 1282), (10526, 1286),
    (10535, 1288), (10665, 1301), (10686, 1302), (10702, 1304), (10807, 1315),
    (10845, 1317), (10868, 1322), (10969, 1331), (11016, 1336), (11038, 1337),
    (11116, 1346), (11160, 1351), (11176, 1354), (11263, 1362), (11271, 1362),
    (11348, 1370), (11391, 1374), (11417, 1377), (11494, 1386), (11576, 1392),
    (11592, 1394), (11648, 1399), (11750, 1409), (11759, 1409)]⟩

private def c5 : CountChunk :=
  ⟨(11759, 1409),
   [(11820, 1416), (11856, 1421), (11923, 1428), (11982, 1437), (12018, 1440),
    (12108, 1449), (12134, 1452), (12201, 1458), (12262, 1465), (12310, 1471),
    (12378, 1477), (12392, 1479), (12487, 1490), (12532, 1496), (12537, 1496),
    (12640, 1509), (12684, 1514), (12716, 1518), (12797, 1525), (12819, 1527),
    (12946, 1541), (12955, 1542), (12957, 1542), (13068, 1556), (13107, 1559),
    (13152, 1564), (13227, 1572), (13276, 1577), (13368, 1586), (13410, 1589),
    (13450, 1593), (13572, 1605), (13617, 1609), (13657, 1613), (13760, 1628),
    (13806, 1632), (13840, 1635), (13982, 1650), (13985, 1650), (13998, 1651),
    (14153, 1666), (14196, 1669), (14206, 1670), (14314, 1678), (14386, 1684),
    (14460, 1695), (14506, 1699), (14513, 1699), (14666, 1717), (14716, 1721),
    (14736, 1724), (14850, 1739), (14917, 1746), (14994, 1754), (15074, 1760),
    (15100, 1763), (15242, 1779), (15258, 1779), (15280, 1784), (15412, 1800),
    (15460, 1805), (15510, 1810), (15629, 1822), (15650, 1826)]⟩

private def c6 : CountChunk :=
  ⟨(15650, 1826),
   [(15786, 1840), (15830, 1847), (15886, 1850), (16006, 1863), (16050, 1865),
    (16106, 1875), (16165, 1879), (16299, 1891), (16347, 1895), (16368, 1898),
    (16552, 1915), (16554, 1916), (16616, 1921), (16758, 1936), (16761, 1937),
    (16862, 1944), (16983, 1958), (17019, 1961), (17090, 1969), (17230, 1983),
    (17238, 1984), (17336, 1993), (17462, 2007), (17469, 2008), (17558, 2018),
    (17622, 2025), (17712, 2033), (17781, 2039), (17802, 2042), (17960, 2059),
    (17970, 2059), (18026, 2065), (18179, 2082), (18198, 2084), (18288, 2095),
    (18390, 2106), (18404, 2108), (18566, 2125), (18585, 2126), (18644, 2130),
    (18795, 2144), (18872, 2149), (18895, 2149), (19071, 2165), (19088, 2169),
    (19142, 2172), (19286, 2186), (19382, 2194), (19416, 2197), (19466, 2207),
    (19596, 2222), (19658, 2225), (19725, 2232), (19815, 2242), (19858, 2246),
    (20044, 2266), (20049, 2267), (20092, 2271), (20270, 2291), (20340, 2296),
    (20355, 2299), (20503, 2313), (20588, 2321), (20637, 2325)]⟩

private def c7 : CountChunk :=
  ⟨(20637, 2325),
   [(20729, 2333), (20836, 2344), (20970, 2358), (20980, 2358), (21072, 2370),
    (21239, 2387), (21306, 2391), (21374, 2397), (21562, 2419), (21576, 2421),
    (21616, 2428), (21756, 2440), (21880, 2454), (21940, 2459), (21996, 2463),
    (22163, 2486), (22234, 2490), (22272, 2493), (22468, 2512), (22528, 2517),
    (22608, 2524), (22753, 2543), (22836, 2550), (22860, 2552), (23042, 2572),
    (23115, 2580), (23154, 2583), (23330, 2601), (23472, 2611), (23520, 2614),
    (23622, 2627), (23826, 2649), (23848, 2652), (23864, 2653), (24106, 2682),
    (24156, 2689), (24218, 2694), (24347, 2703), (24549, 2723), (24619, 2727),
    (24622, 2727), (24915, 2752), (24921, 2754), (24976, 2759), (25226, 2782),
    (25282, 2788), (25290, 2788), (25555, 2813), (25596, 2818), (25632, 2822),
    (25846, 2843), (25912, 2849), (26001, 2860), (26179, 2877), (26216, 2881),
    (26334, 2893), (26497, 2910), (26554, 2913), (26700, 2928), (26815, 2941),
    (26902, 2951), (27036, 2964), (27114, 2974), (27316, 2989)]⟩

private def c8 : CountChunk :=
  ⟨(27316, 2989),
   [(27408, 2995), (27429, 2997), (27682, 3018), (27742, 3025), (27846, 3040),
    (27972, 3053), (28050, 3059), (28305, 3082), (28308, 3083), (28404, 3090),
    (28629, 3117), (28630, 3117), (28758, 3132), (28926, 3148), (29028, 3158),
    (29147, 3168), (29196, 3173), (29434, 3198), (29484, 3203), (29580, 3210),
    (29784, 3227), (29836, 3231), (30010, 3245), (30135, 3259), (30202, 3266),
    (30443, 3287), (30507, 3293), (30562, 3300), (30858, 3327), (30879, 3330),
    (30922, 3333), (31251, 3368), (31260, 3370), (31266, 3370), (31605, 3400),
    (31649, 3404), (31662, 3405), (31995, 3432), (32014, 3434), (32058, 3438),
    (32332, 3468), (32386, 3476), (32421, 3479), (32696, 3507), (32756, 3512),
    (32907, 3525), (33105, 3548), (33106, 3548), (33348, 3571), (33494, 3586),
    (33518, 3587), (33789, 3618), (33850, 3624), (33968, 3637), (34217, 3656),
    (34251, 3657), (34462, 3680), (34588, 3693), (34728, 3708), (34926, 3727),
    (34948, 3728), (35277, 3757), (35294, 3760), (35426, 3773)]⟩

private def c9 : CountChunk :=
  ⟨(35426, 3773),
   [(35654, 3793), (35769, 3800), (35922, 3815), (36046, 3829), (36324, 3855),
    (36360, 3858), (36489, 3868), (36810, 3904), (36930, 3917), (36937, 3918),
    (37290, 3948), (37362, 3956), (37461, 3964), (37786, 3997), (37792, 3997),
    (37920, 4009), (38256, 4037), (38286, 4040), (38391, 4051), (38713, 4080),
    (38766, 4085), (38865, 4094), (39172, 4124), (39194, 4126), (39321, 4139),
    (39632, 4168), (39670, 4170), (39828, 4185), (40090, 4210), (40133, 4216),
    (40350, 4232), (40542, 4250), (40626, 4257), (40971, 4289), (41008, 4291),
    (41146, 4305), (41460, 4336), (41520, 4342), (41668, 4359), (41955, 4386),
    (41962, 4388), (42163, 4406), (42459, 4440), (42480, 4444), (42648, 4457),
    (42942, 4488), (43113, 4504), (43126, 4505), (43539, 4535), (43576, 4538),
    (43762, 4557), (44070, 4586), (44148, 4595), (44328, 4612), (44569, 4633),
    (44751, 4650), (44938, 4668), (45069, 4679), (45300, 4699), (45508, 4718),
    (45575, 4724), (45840, 4748), (46083, 4767), (46086, 4767)]⟩

private def c10 : CountChunk :=
  ⟨(46086, 4767),
   [(46380, 4794), (46576, 4813), (46662, 4821), (46887, 4844), (47146, 4864),
    (47246, 4871), (47490, 4893), (47702, 4917), (47730, 4920), (48018, 4947),
    (48214, 4963), (48324, 4972), (48495, 4989), (48696, 5008), (48947, 5031),
    (49041, 5041), (49240, 5061), (49558, 5092), (49656, 5099), (49832, 5118),
    (50128, 5147), (50274, 5160), (50454, 5176), (50675, 5195), (50949, 5216),
    (51112, 5230), (51246, 5244), (51690, 5290), (51694, 5291), (51856, 5305),
    (52360, 5349), (52386, 5353), (52430, 5355), (52996, 5407), (53063, 5412),
    (53136, 5421), (53632, 5466), (53638, 5467), (53880, 5487), (54230, 5518),
    (54286, 5521), (54537, 5548), (54818, 5575), (54894, 5581), (55212, 5608),
    (55486, 5631), (55559, 5637), (55932, 5678), (56102, 5693), (56225, 5703),
    (56685, 5747), (56810, 5760), (56882, 5766), (57426, 5822), (57505, 5828),
    (57518, 5828), (58108, 5883), (58146, 5886), (58296, 5902), (58766, 5945),
    (58788, 5947), (59162, 5982), (59402, 6005), (59445, 6010)]⟩

private def c11 : CountChunk :=
  ⟨(59445, 6010),
   [(59999, 6057), (60022, 6059), (60132, 6070), (60652, 6114), (60810, 6129),
    (60888, 6134), (61319, 6168), (61509, 6187), (61718, 6210), (62002, 6232),
    (62187, 6249), (62534, 6278), (62719, 6294), (62940, 6314), (63300, 6341),
    (63432, 6357), (63717, 6389), (63992, 6412), (64143, 6424), (64686, 6469),
    (64774, 6474), (64860, 6481), (65514, 6540), (65623, 6554), (65640, 6556),
    (66212, 6608), (66345, 6615), (66489, 6628), (66990, 6675), (67119, 6685),
    (67404, 6712), (67702, 6742), (67872, 6760), (68259, 6793), (68436, 6802),
    (68683, 6826), (69126, 6864), (69178, 6869), (69496, 6900), (69898, 6927),
    (69990, 6933), (70304, 6967), (70590, 6994), (70866, 7015), (71120, 7041),
    (71310, 7058), (71592, 7089), (72012, 7128), (72094, 7137), (72318, 7158),
    (72858, 7200), (72980, 7217), (73041, 7223), (73646, 7272), (73857, 7289),
    (73876, 7291), (74445, 7343), (74726, 7368), (74745, 7370), (75238, 7414),
    (75574, 7445), (75678, 7454), (76113, 7493), (76514, 7527)]⟩

private def c12 : CountChunk :=
  ⟨(76514, 7527),
   [(76665, 7539), (76992, 7567), (77428, 7606), (77538, 7617), (77873, 7653),
    (78346, 7692), (78537, 7705), (78856, 7734), (79342, 7775), (79491, 7788),
    (79820, 7817), (80268, 7860), (80445, 7873), (80724, 7900), (81254, 7952),
    (81342, 7958), (81619, 7982), (82224, 8041), (82294, 8047), (82528, 8066),
    (83226, 8124), (83338, 8134), (83384, 8138), (84150, 8203), (84230, 8212),
    (84328, 8220), (85065, 8283), (85212, 8296), (85298, 8304), (85930, 8358),
    (86228, 8382), (86274, 8388), (86842, 8436), (87154, 8464), (87441, 8488),
    (87752, 8523), (88142, 8553), (88674, 8590), (88740, 8593), (89140, 8636),
    (89606, 8678), (90030, 8719), (90140, 8729), (90524, 8763), (91152, 8815),
    (91329, 8831), (91467, 8846), (92168, 8899), (92430, 8929), (92574, 8941),
    (93154, 8998), (93402, 9020), (93798, 9050), (94294, 9093), (94429, 9106),
    (94947, 9152), (95406, 9196), (95444, 9201), (95985, 9250), (96487, 9293),
    (96650, 9304), (97158, 9348), (97570, 9382), (97896, 9410)]⟩

private def c13 : CountChunk :=
  ⟨(97896, 9410),
   [(98268, 9436), (98709, 9474), (99118, 9515), (99315, 9532), (99870, 9581),
    (100258, 9610), (100482, 9630), (101047, 9676), (101352, 9706), (101550, 9726),
    (102160, 9783), (102494, 9812), (102651, 9828), (103236, 9871), (103714, 9910),
    (103764, 9911), (104402, 9970), (104844, 10010), (104862, 10012), (105586, 10073),
    (105882, 10094), (106128, 10115), (106755, 10176), (106962, 10195), (107278, 10221),
    (107940, 10269), (108138, 10287), (108574, 10327), (109092, 10371), (109467, 10406),
    (109790, 10432), (110213, 10465), (110811, 10516), (111120, 10545), (111399, 10566),
    (112086, 10625), (112452, 10660), (112572, 10667), (113358, 10739), (113766, 10769),
    (113777, 10770), (114768, 10853), (115005, 10872), (115012, 10872), (116139, 10974),
    (116218, 10981), (116305, 10988), (117516, 11088), (117534, 11090), (117585, 11095),
    (118806, 11199), (118853, 11202), (119010, 11214), (120000, 11301), (120029, 11303),
    (120399, 11334), (121270, 11410), (121306, 11413), (121878, 11463), (122510, 11525),
    (122640, 11534), (123438, 11599), (123820, 11635), (124006, 11652)]⟩

private def c14 : CountChunk :=
  ⟨(124006, 11652),
   [(125004, 11735), (125140, 11746), (125440, 11772), (126489, 11862), (126526, 11866),
    (126866, 11894), (127932, 11983), (127944, 11983), (128288, 12009), (129339, 12104),
    (129377, 12107), (129722, 12139), (130728, 12226), (130773, 12228), (131248, 12262),
    (132103, 12334), (132210, 12342), (132692, 12386), (133435, 12452), (133707, 12473),
    (134240, 12516), (134843, 12563), (135207, 12593), (135746, 12648), (136384, 12700),
    (136725, 12734), (137368, 12789), (137942, 12836), (138249, 12863), (138994, 12926),
    (139438, 12961), (139728, 12985), (140610, 13060), (140960, 13094), (141438, 13132),
    (142242, 13208), (142513, 13223), (143106, 13269), (144026, 13344), (144092, 13349),
    (144972, 13420), (145502, 13463), (145718, 13483), (146841, 13577), (147017, 13592),
    (147294, 13616), (148410, 13706), (148674, 13728), (148892, 13747), (149890, 13838),
    (150384, 13883), (150478, 13890), (151316, 13960), (152025, 14025), (152228, 14043),
    (152729, 14085), (153738, 14168), (153986, 14186), (154320, 14217), (155568, 14319),
    (155748, 14341), (155889, 14354)]⟩

private def c15 : CountChunk :=
  ⟨(155889, 14354),
   [(157290, 14465), (157375, 14473), (157714, 14497), (158926, 14593), (159189, 14612),
    (159642, 14652), (160546, 14726), (160914, 14763), (161450, 14802), (162307, 14873),
    (162858, 14921), (163240, 14952), (164010, 15016), (164682, 15073), (165058, 15098),
    (165828, 15161), (166677, 15227), (166770, 15233), (167682, 15315), (168462, 15371),
    (168675, 15387), (169575, 15458), (170132, 15508), (170646, 15554), (171484, 15622),
    (171862, 15655), (172515, 15710), (173314, 15780), (173686, 15805), (174324, 15861),
    (175225, 15928), (175506, 15950), (176298, 16017), (177093, 16092), (177350, 16112),
    (178206, 16175), (179040, 16251), (179214, 16267), (179997, 16341), (181006, 16415),
    (181050, 16418), (181956, 16488), (182936, 16578), (182947, 16578), (183957, 16658),
    (184862, 16734), (184932, 16738), (186006, 16836), (186806, 16905), (186829, 16905),
    (188157, 17010)]⟩

private def c16 : CountChunk :=
  ⟨(188157, 17010),
   [(188737, 17059), (188860, 17069), (190296, 17187), (190689, 17219), (190890, 17238),
    (192429, 17364), (192616, 17381), (192976, 17412), (194552, 17536), (194580, 17537),
    (195142, 17587), (196406, 17688), (196869, 17724), (197420, 17774), (198385, 17852),
    (199035, 17909), (199742, 17963), (200427, 18020), (201357, 18087), (202096, 18156),
    (202449, 18182), (203616, 18272), (204322, 18326), (204399, 18335), (206049, 18470),
    (206332, 18496), (206474, 18509), (208335, 18664), (208488, 18677), (208806, 18704),
    (210390, 18843), (210912, 18885), (211174, 18904), (212446, 19005), (213360, 19079),
    (213512, 19089), (214663, 19185), (215882, 19277), (216036, 19288), (216775, 19344),
    (218186, 19459), (218574, 19488), (219089, 19536), (220428, 19650)]⟩

private def c17 : CountChunk :=
  ⟨(220428, 19650),
   [(220938, 19694), (221374, 19724), (222800, 19840), (223335, 19889), (223693, 19916),
    (225146, 20031), (225714, 20080), (226072, 20109), (227556, 20227), (228339, 20287),
    (228476, 20300), (230012, 20438), (230756, 20499), (230976, 20519), (232612, 20645),
    (233012, 20675), (233619, 20719), (235172, 20847), (235259, 20854), (236568, 20948),
    (237602, 21024), (237708, 21033), (239460, 21177), (240044, 21226), (240060, 21229),
    (242172, 21404), (242494, 21430), (242542, 21434), (244857, 21622), (244912, 21629),
    (245022, 21633), (247375, 21822), (247584, 21838), (247642, 21845), (249950, 22040),
    (250152, 22058), (250282, 22065), (252609, 22250), (252690, 22254), (253054, 22284)]⟩

private def c18 : CountChunk :=
  ⟨(253054, 22284),
   [(255193, 22459), (255195, 22459), (255866, 22512), (257790, 22657), (257830, 22659),
    (258756, 22743), (260412, 22865), (260526, 22874), (261548, 22953), (263130, 23078),
    (263256, 23087), (264208, 23168), (265870, 23300), (266022, 23310), (266872, 23380),
    (268596, 23526), (268818, 23546), (269688, 23621), (271392, 23757), (271572, 23771),
    (272770, 23868), (274129, 23969), (274401, 23990), (275886, 24108), (276780, 24185),
    (277290, 24227), (278878, 24350), (279537, 24395), (280206, 24448), (281922, 24596),
    (282249, 24623), (283287, 24704), (285028, 24845), (285043, 24846)]⟩

private def c19 : CountChunk :=
  ⟨(285043, 24846),
   [(286332, 24937), (287862, 25054), (288186, 25073), (289461, 25183), (290690, 25285),
    (291006, 25308), (292710, 25441), (293598, 25501), (294036, 25535), (296127, 25700),
    (296626, 25739), (296822, 25759), (299610, 25967), (299670, 25970), (299782, 25982),
    (302634, 26206), (302749, 26212), (303141, 26250), (305460, 26447), (305856, 26479),
    (306480, 26529), (308642, 26696), (308938, 26716), (309708, 26781), (311780, 26935),
    (312243, 26971), (313206, 27048), (314752, 27179), (315502, 27233), (316758, 27335)]⟩

private def c20 : CountChunk :=
  ⟨(316758, 27335),
   [(317854, 27429), (318606, 27490), (320265, 27632), (321094, 27696), (321756, 27749),
    (323820, 27909), (324616, 27970), (324772, 27984), (327276, 28183), (327934, 28245),
    (328022, 28251), (330639, 28453), (331175, 28497), (331658, 28538), (334197, 28734),
    (334370, 28745), (335366, 28826), (337516, 28996), (337716, 29013), (339152, 29126),
    (340713, 29240), (341331, 29292), (342970, 29418), (344052, 29503), (345015, 29582),
    (346630, 29711), (347403, 29771), (348915, 29888)]⟩

private def c21 : CountChunk :=
  ⟨(348915, 29888),
   [(350452, 30008), (350805, 30036), (352755, 30195), (354188, 30309), (354260, 30315),
    (356559, 30492), (357845, 30595), (358082, 30608), (360087, 30763), (361462, 30860),
    (362014, 30905), (363810, 31048), (364996, 31140), (365896, 31212), (367530, 31343),
    (368627, 31430), (369866, 31511), (371460, 31631), (372297, 31691), (373660, 31799),
    (375420, 31944), (375894, 31980), (377476, 32101), (379485, 32256), (379578, 32264),
    (381380, 32401)]⟩

private def c22 : CountChunk :=
  ⟨(381380, 32401),
   [(383164, 32538), (383796, 32585), (385234, 32701), (386962, 32834), (388131, 32917),
    (389106, 32993), (390726, 33125), (392319, 33258), (392814, 33296), (394399, 33428),
    (396309, 33572), (396772, 33608), (398097, 33707), (400305, 33884), (400856, 33921),
    (402019, 34001), (404529, 34197), (404900, 34215), (405916, 34297), (408800, 34517),
    (409152, 34542), (409924, 34606), (412666, 34825), (413826, 34900), (414055, 34917)]⟩

private def c23 : CountChunk :=
  ⟨(414055, 34917),
   [(416672, 35131), (418314, 35255), (418330, 35256), (420782, 35450), (422487, 35578),
    (422880, 35606), (424894, 35772), (426709, 35899), (427539, 35969), (429328, 36096),
    (430855, 36223), (432276, 36341), (433552, 36448), (434974, 36563), (436506, 36683),
    (438180, 36801), (439339, 36885), (441051, 37024), (442750, 37153), (443665, 37236),
    (445230, 37364)]⟩

private def c24 : CountChunk :=
  ⟨(445230, 37364),
   [(447388, 37511), (448060, 37561), (449670, 37680), (452146, 37883), (452593, 37913),
    (453948, 38004), (456954, 38235), (457052, 38244), (458187, 38327), (461514, 38574),
    (461616, 38581), (462960, 38677), (466026, 38916), (466180, 38929), (467667, 39038),
    (470520, 39269), (470815, 39293), (472125, 39397), (475206, 39632), (475539, 39662),
    (476778, 39765)]⟩

private def c25 : CountChunk :=
  ⟨(476778, 39765),
   [(480090, 40015), (480177, 40024), (481638, 40132), (484706, 40368), (484990, 40381),
    (486921, 40519), (489279, 40709), (489826, 40751), (492030, 40924), (493963, 41065),
    (494752, 41133), (497484, 41341), (498433, 41412), (499902, 41531), (502873, 41752),
    (503046, 41761), (505220, 41931), (507486, 42101), (508725, 42194)]⟩

private def c26 : CountChunk :=
  ⟨(508725, 42194),
   [(510388, 42324), (512329, 42462), (514452, 42630), (515662, 42711), (517220, 42842),
    (519942, 43056), (520826, 43121), (522083, 43225), (525675, 43494), (526262, 43542),
    (526942, 43599), (531279, 43924), (531742, 43954), (531862, 43963), (536697, 44327),
    (537120, 44367), (537194, 44374)]⟩

private def c27 : CountChunk :=
  ⟨(537194, 44374),
   [(541663, 44697), (542786, 44783), (543018, 44801), (546738, 45076), (548260, 45185),
    (548841, 45232), (551773, 45461), (553562, 45592), (554796, 45686), (556905, 45845),
    (559076, 45999), (560487, 46117), (562332, 46241), (564500, 46414), (566211, 46539),
    (567649, 46637)]⟩

private def c28 : CountChunk :=
  ⟨(567649, 46637),
   [(570088, 46830), (572067, 46983), (573160, 47069), (575726, 47261), (577848, 47421),
    (578562, 47476), (581382, 47693), (583656, 47866), (584000, 47891), (587198, 48142),
    (589218, 48298), (589752, 48333), (593254, 48592), (595155, 48740), (595546, 48771),
    (599342, 49047)]⟩

private def c29 : CountChunk :=
  ⟨(599342, 49047),
   [(601281, 49196), (601543, 49216), (605500, 49515), (607347, 49660), (607515, 49668),
    (611714, 49982), (613197, 50095), (613484, 50121), (617878, 50464), (618996, 50538),
    (619364, 50568), (624488, 50947), (625005, 50986), (625076, 50990), (630999, 51408),
    (631006, 51409), (631170, 51418)]⟩

private def c30 : CountChunk :=
  ⟨(631170, 51418),
   [(636963, 51866), (637214, 51882), (637338, 51894), (643167, 52303), (643514, 52325),
    (643989, 52359), (649239, 52764), (649546, 52790), (650325, 52848), (655359, 53228),
    (655870, 53263), (657267, 53360), (661622, 53693), (662352, 53743)]⟩

private def c31 : CountChunk :=
  ⟨(662352, 53743),
   [(664122, 53878), (667959, 54165), (668742, 54216), (671079, 54390), (674082, 54617),
    (675034, 54687), (678216, 54913), (680283, 55083), (681428, 55173), (685428, 55466),
    (686569, 55550), (688106, 55671), (692268, 55971), (692892, 56022), (694808, 56166)]⟩

private def c32 : CountChunk :=
  ⟨(694808, 56166),
   [(699036, 56473), (699372, 56501), (701612, 56665), (705777, 56978), (706007, 56998),
    (708522, 57197), (712557, 57498), (712806, 57514), (715692, 57725), (719049, 57959),
    (720132, 58038), (722926, 58252), (725700, 58466), (727482, 58600)]⟩

private def c33 : CountChunk :=
  ⟨(727482, 58600),
   [(729994, 58789), (732453, 58967), (734736, 59133), (737256, 59321), (739350, 59481),
    (742125, 59680), (744596, 59847), (746329, 59972), (749850, 60226), (751790, 60374),
    (753499, 60497), (757827, 60812), (758710, 60876), (758972, 60900)]⟩

private def c34 : CountChunk :=
  ⟨(758972, 60900),
   [(765579, 61403), (766330, 61462), (773490, 61989), (773926, 62024), (781236, 62557),
    (781454, 62578), (788800, 63120), (789390, 63164)]⟩

private def c35 : CountChunk :=
  ⟨(789390, 63164),
   [(796196, 63674), (797610, 63783), (804040, 64244), (805788, 64382), (811834, 64821),
    (814176, 64991), (819850, 65407)]⟩

private def c36 : CountChunk :=
  ⟨(819850, 65407),
   [(822387, 65597), (828112, 66034), (830340, 66185), (836662, 66650), (838611, 66789),
    (844976, 67257), (846747, 67375)]⟩

private def c37 : CountChunk :=
  ⟨(846747, 67375),
   [(853420, 67862), (855129, 67982), (861712, 68468), (863586, 68606), (869950, 69091),
    (872070, 69237), (878680, 69723)]⟩

private def c38 : CountChunk :=
  ⟨(878680, 69723),
   [(880794, 69885), (887332, 70360), (889878, 70544), (896122, 71006), (899010, 71214),
    (905188, 71649), (908247, 71882)]⟩

private def c39 : CountChunk :=
  ⟨(908247, 71882),
   [(914106, 72298), (917568, 72551), (923234, 72970), (926814, 73248), (932362, 73639),
    (936729, 73957)]⟩

private def c40 : CountChunk :=
  ⟨(936729, 73957),
   [(941632, 74313), (946506, 74661), (951080, 74992), (955818, 75328), (960356, 75644),
    (965268, 76015), (969414, 76305)]⟩

private def c41 : CountChunk :=
  ⟨(969414, 76305),
   [(974316, 76666), (978560, 76972), (983802, 77335), (987928, 77627), (993525, 78029),
    (996868, 78267)]⟩

private def c42 : CountChunk :=
  ⟨(996868, 78267),
   [(1003110, 78741), (1005748, 78926), (1012548, 79435), (1014974, 79607), (1022139, 80134),
    (1024660, 80308)]⟩

private def c43 : CountChunk :=
  ⟨(1024660, 80308),
   [(1032156, 80843), (1034442, 81016), (1042209, 81571), (1044168, 81709), (1052415, 82296),
    (1053886, 82397)]⟩

private def c44 : CountChunk :=
  ⟨(1053886, 82397),
   [(1062780, 83015), (1063726, 83089), (1073396, 83790), (1073535, 83799), (1083328, 84517),
    (1084386, 84590)]⟩

private def c45 : CountChunk :=
  ⟨(1084386, 84590),
   [(1093478, 85240), (1094988, 85364), (1103548, 85972), (1105881, 86148), (1113812, 86736),
    (1116891, 86951)]⟩

private def c46 : CountChunk :=
  ⟨(1116891, 86951),
   [(1124666, 87497), (1127682, 87714), (1135300, 88276), (1138455, 88492), (1146322, 89035),
    (1149492, 89262)]⟩

private def c47 : CountChunk :=
  ⟨(1149492, 89262),
   [(1157126, 89820), (1160886, 90090), (1168002, 90628), (1172178, 90922), (1179506, 91454)]⟩

private def c48 : CountChunk :=
  ⟨(1179506, 91454),
   [(1183197, 91728), (1191094, 92301), (1194291, 92533), (1203088, 93147), (1206057, 93347)]⟩

private def c49 : CountChunk :=
  ⟨(1206057, 93347),
   [(1215032, 93994), (1217748, 94191), (1226970, 94842), (1229772, 95036), (1238730, 95650)]⟩

private def c50 : CountChunk :=
  ⟨(1238730, 95650),
   [(1242165, 95897), (1250154, 96482), (1254990, 96812), (1262000, 97321), (1267461, 97722)]⟩

private def c51 : CountChunk :=
  ⟨(1267461, 97722),
   [(1273928, 98193), (1280127, 98615), (1286336, 99060), (1292565, 99501), (1298480, 99916)]⟩

private def c52 : CountChunk :=
  ⟨(1298480, 99916),
   [(1304922, 100373), (1310720, 100786), (1318017, 101297), (1323246, 101682), (1330995, 102210)]⟩

private def c53 : CountChunk :=
  ⟨(1330995, 102210),
   [(1335920, 102553), (1344180, 103159), (1348166, 103427), (1357779, 104099), (1360568, 104300)]⟩

private def c54 : CountChunk :=
  ⟨(1360568, 104300),
   [(1371156, 105054), (1373140, 105184), (1384848, 106015), (1385786, 106089)]⟩

private def c55 : CountChunk :=
  ⟨(1385786, 106089),
   [(1398540, 107011), (1398746, 107028), (1412016, 107950), (1412445, 107985)]⟩

private def c56 : CountChunk :=
  ⟨(1412445, 107985),
   [(1425116, 108852), (1426617, 108964), (1438100, 109795), (1440531, 109960)]⟩

private def c57 : CountChunk :=
  ⟨(1440531, 109960),
   [(1451402, 110733), (1454118, 110920), (1464908, 111688), (1467837, 111901)]⟩

private def c58 : CountChunk :=
  ⟨(1467837, 111901),
   [(1478702, 112652), (1481889, 112879), (1492660, 113653), (1495299, 113842)]⟩

private def c59 : CountChunk :=
  ⟨(1495299, 113842),
   [(1507000, 114680), (1508619, 114782), (1522458, 115751)]⟩

private def c60 : CountChunk :=
  ⟨(1522458, 115751),
   [(1536987, 116752), (1551660, 117774)]⟩

private def c61 : CountChunk :=
  ⟨(1551660, 117774),
   [(1566249, 118807), (1580826, 119819)]⟩

private def c62 : CountChunk :=
  ⟨(1580826, 119819),
   [(1595586, 120831), (1610091, 121851)]⟩

private def c63 : CountChunk :=
  ⟨(1610091, 121851),
   [(1624989, 122883), (1640214, 123958)]⟩

private def c64 : CountChunk :=
  ⟨(1640214, 123958),
   [(1655319, 125019), (1670715, 126099)]⟩

private def c65 : CountChunk :=
  ⟨(1670715, 126099),
   [(1686996, 127231), (1702947, 128357)]⟩

private def c66 : CountChunk :=
  ⟨(1702947, 128357),
   [(1719480, 129483), (1735686, 130594)]⟩

private def c67 : CountChunk :=
  ⟨(1735686, 130594),
   [(1752000, 131749)]⟩

private def c68 : CountChunk :=
  ⟨(1752000, 131749),
   [(1769256, 132923)]⟩

private def c69 : CountChunk :=
  ⟨(1769256, 132923),
   [(1786638, 134137)]⟩

private def c70 : CountChunk :=
  ⟨(1786638, 134137),
   [(1804629, 135386)]⟩

private def c71 : CountChunk :=
  ⟨(1804629, 135386),
   [(1822545, 136626)]⟩

private def c72 : CountChunk :=
  ⟨(1822545, 136626),
   [(1840452, 137867)]⟩

private def c73 : CountChunk :=
  ⟨(1840452, 137867),
   [(1858092, 139116)]⟩

private def c74 : CountChunk :=
  ⟨(1858092, 139116),
   [(1875228, 140310)]⟩

private def c75 : CountChunk :=
  ⟨(1875228, 140310),
   [(1892997, 141556)]⟩

private def c76 : CountChunk :=
  ⟨(1892997, 141556),
   [(1910889, 142776)]⟩

private def c77 : CountChunk :=
  ⟨(1910889, 142776),
   [(1929501, 144083)]⟩

private def c78 : CountChunk :=
  ⟨(1929501, 144083),
   [(1947717, 145356)]⟩

private def c79 : CountChunk :=
  ⟨(1947717, 145356),
   [(1966077, 146604)]⟩

private def c80 : CountChunk :=
  ⟨(1966077, 146604),
   [(1984866, 147879)]⟩

private def c81 : CountChunk :=
  ⟨(1984866, 147879),
   [(2003877, 149199)]⟩

private def c82 : CountChunk :=
  ⟨(2003877, 149199),
   [(2022246, 150489)]⟩

private def c83 : CountChunk :=
  ⟨(2022246, 150489),
   [(2040849, 151771)]⟩

private def c84 : CountChunk :=
  ⟨(2040849, 151771),
   [(2059707, 153050)]⟩

private def c85 : CountChunk :=
  ⟨(2059707, 153050),
   [(2078676, 154345)]⟩

private def c86 : CountChunk :=
  ⟨(2078676, 154345),
   [(2098116, 155677)]⟩

private def c87 : CountChunk :=
  ⟨(2098116, 155677),
   [(2118021, 157058)]⟩

private def c88 : CountChunk :=
  ⟨(2118021, 157058),
   [(2137671, 158402)]⟩

private def c89 : CountChunk :=
  ⟨(2137671, 158402),
   [(2157147, 159745)]⟩

private def c90 : CountChunk :=
  ⟨(2157147, 159745),
   [(2177100, 161124)]⟩

private def c91 : CountChunk :=
  ⟨(2177100, 161124),
   [(2197359, 162499)]⟩

private def c92 : CountChunk :=
  ⟨(2197359, 162499),
   [(2218050, 163895)]⟩

private def c93 : CountChunk :=
  ⟨(2218050, 163895),
   [(2238987, 165332)]⟩

private def c94 : CountChunk :=
  ⟨(2238987, 165332),
   [(2260497, 166809)]⟩

private def c95 : CountChunk :=
  ⟨(2260497, 166809),
   [(2276130, 167911)]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked0 : chunkChecked test 2277081 c0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked1 : chunkChecked test 2277081 c1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked2 : chunkChecked test 2277081 c2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked3 : chunkChecked test 2277081 c3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked4 : chunkChecked test 2277081 c4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked5 : chunkChecked test 2277081 c5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked6 : chunkChecked test 2277081 c6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked7 : chunkChecked test 2277081 c7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked8 : chunkChecked test 2277081 c8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked9 : chunkChecked test 2277081 c9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked10 : chunkChecked test 2277081 c10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked11 : chunkChecked test 2277081 c11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked12 : chunkChecked test 2277081 c12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked13 : chunkChecked test 2277081 c13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked14 : chunkChecked test 2277081 c14 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked15 : chunkChecked test 2277081 c15 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked16 : chunkChecked test 2277081 c16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked17 : chunkChecked test 2277081 c17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked18 : chunkChecked test 2277081 c18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked19 : chunkChecked test 2277081 c19 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked20 : chunkChecked test 2277081 c20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked21 : chunkChecked test 2277081 c21 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked22 : chunkChecked test 2277081 c22 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked23 : chunkChecked test 2277081 c23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked24 : chunkChecked test 2277081 c24 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked25 : chunkChecked test 2277081 c25 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked26 : chunkChecked test 2277081 c26 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked27 : chunkChecked test 2277081 c27 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked28 : chunkChecked test 2277081 c28 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked29 : chunkChecked test 2277081 c29 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked30 : chunkChecked test 2277081 c30 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked31 : chunkChecked test 2277081 c31 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked32 : chunkChecked test 2277081 c32 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked33 : chunkChecked test 2277081 c33 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked34 : chunkChecked test 2277081 c34 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked35 : chunkChecked test 2277081 c35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked36 : chunkChecked test 2277081 c36 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked37 : chunkChecked test 2277081 c37 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked38 : chunkChecked test 2277081 c38 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked39 : chunkChecked test 2277081 c39 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked40 : chunkChecked test 2277081 c40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked41 : chunkChecked test 2277081 c41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked42 : chunkChecked test 2277081 c42 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked43 : chunkChecked test 2277081 c43 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked44 : chunkChecked test 2277081 c44 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked45 : chunkChecked test 2277081 c45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked46 : chunkChecked test 2277081 c46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked47 : chunkChecked test 2277081 c47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked48 : chunkChecked test 2277081 c48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked49 : chunkChecked test 2277081 c49 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked50 : chunkChecked test 2277081 c50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked51 : chunkChecked test 2277081 c51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked52 : chunkChecked test 2277081 c52 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked53 : chunkChecked test 2277081 c53 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked54 : chunkChecked test 2277081 c54 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked55 : chunkChecked test 2277081 c55 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked56 : chunkChecked test 2277081 c56 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked57 : chunkChecked test 2277081 c57 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked58 : chunkChecked test 2277081 c58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked59 : chunkChecked test 2277081 c59 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked60 : chunkChecked test 2277081 c60 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked61 : chunkChecked test 2277081 c61 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked62 : chunkChecked test 2277081 c62 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked63 : chunkChecked test 2277081 c63 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked64 : chunkChecked test 2277081 c64 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked65 : chunkChecked test 2277081 c65 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked66 : chunkChecked test 2277081 c66 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked67 : chunkChecked test 2277081 c67 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked68 : chunkChecked test 2277081 c68 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked69 : chunkChecked test 2277081 c69 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked70 : chunkChecked test 2277081 c70 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked71 : chunkChecked test 2277081 c71 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked72 : chunkChecked test 2277081 c72 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked73 : chunkChecked test 2277081 c73 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked74 : chunkChecked test 2277081 c74 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked75 : chunkChecked test 2277081 c75 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked76 : chunkChecked test 2277081 c76 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked77 : chunkChecked test 2277081 c77 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked78 : chunkChecked test 2277081 c78 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked79 : chunkChecked test 2277081 c79 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked80 : chunkChecked test 2277081 c80 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked81 : chunkChecked test 2277081 c81 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked82 : chunkChecked test 2277081 c82 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked83 : chunkChecked test 2277081 c83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked84 : chunkChecked test 2277081 c84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked85 : chunkChecked test 2277081 c85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked86 : chunkChecked test 2277081 c86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked87 : chunkChecked test 2277081 c87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked88 : chunkChecked test 2277081 c88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked89 : chunkChecked test 2277081 c89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked90 : chunkChecked test 2277081 c90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked91 : chunkChecked test 2277081 c91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked92 : chunkChecked test 2277081 c92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked93 : chunkChecked test 2277081 c93 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked94 : chunkChecked test 2277081 c94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem checked95 : chunkChecked test 2277081 c95 = true := by
  decide +kernel

private def chunks : List CountChunk :=
  [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23,
    c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35,
    c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47,
    c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59,
    c60, c61, c62, c63, c64, c65, c66, c67, c68, c69, c70, c71,
    c72, c73, c74, c75, c76, c77, c78, c79, c80, c81, c82, c83,
    c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem chunks_linked : linkedChunks (0, 0) chunks = true := by
  decide +kernel

private theorem chunks_checked :
    ∀ c ∈ chunks, chunkChecked test 2277081 c = true := by
  intro c hc
  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74
  · exact checked75
  · exact checked76
  · exact checked77
  · exact checked78
  · exact checked79
  · exact checked80
  · exact checked81
  · exact checked82
  · exact checked83
  · exact checked84
  · exact checked85
  · exact checked86
  · exact checked87
  · exact checked88
  · exact checked89
  · exact checked90
  · exact checked91
  · exact checked92
  · exact checked93
  · exact checked94
  · exact checked95

private theorem counts_correct :
    ∀ p ∈ chunks.flatMap CountChunk.values, π p.1 = p.2 :=
  linkedChunks_sound test_correct chunks (0, 0) (by simp)
    chunks_linked chunks_checked

private theorem joinCoverage {lo mid hi : ℕ}
    (left : ∀ k : ℕ, lo ≤ k → k ≤ mid →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k)
    (right : ∀ k : ℕ, mid + 1 ≤ k → k ≤ hi →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k) :
    ∀ k : ℕ, lo ≤ k → k ≤ hi →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k := by
  intro k hlo hhi
  by_cases hmid : k ≤ mid
  · exact left k hlo hmid
  · exact right k (by omega) hhi

private def ends0 : List ℕ :=
  [1329, 1337, 1349, 1375, 1410, 1446, 1480, 1506,
    1534, 1559, 1582, 1596, 1612, 1634, 1655, 1666,
    1692, 1715, 1732, 1753, 1774, 1806, 1839, 1879,
    1906, 1940, 1975, 2022, 2062, 2092, 2122, 2157]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover0 :
    ∀ k : ℕ, 1324 ≤ k → k ≤ 2157 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 2157 ends0 1324 (by decide +kernel)

private def ends1 : List ℕ :=
  [2202, 2238, 2274, 2315, 2339, 2380, 2412, 2449,
    2477, 2515, 2560, 2616, 2664, 2698, 2723, 2762,
    2806, 2845, 2893, 2934, 2999, 3042, 3082, 3132,
    3177, 3239, 3294, 3346, 3390, 3440, 3495, 3555]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover1 :
    ∀ k : ℕ, 2158 ≤ k → k ≤ 3555 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 3555 ends1 2158 (by decide +kernel)

private def ends2 : List ℕ :=
  [3615, 3672, 3720, 3757, 3797, 3864, 3940, 4006,
    4067, 4126, 4179, 4228, 4273, 4319, 4356, 4409,
    4470, 4539, 4602, 4666, 4732, 4820, 4912, 4998,
    5086, 5170, 5262, 5350, 5433, 5518, 5587, 5673]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover2 :
    ∀ k : ℕ, 3556 ≤ k → k ≤ 5673 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 5673 ends2 3556 (by decide +kernel)

private def ends3 : List ℕ :=
  [5746, 5823, 5874, 5927, 5990, 6066, 6130, 6195,
    6265, 6357, 6472, 6575, 6683, 6785, 6879, 6990,
    7102, 7192, 7252, 7332, 7424, 7536, 7620, 7705,
    7824, 7942, 8052, 8183, 8307, 8430, 8544, 8667]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover3 :
    ∀ k : ℕ, 5674 ≤ k → k ≤ 8667 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 8667 ends3 5674 (by decide +kernel)

private def ends4 : List ℕ :=
  [8778, 8900, 9012, 9143, 9282, 9435, 9543, 9642,
    9732, 9828, 9928, 10045, 10169, 10293, 10417, 10535,
    10686, 10807, 10969, 11116, 11263, 11417, 11576, 11759,
    11923, 12108, 12310, 12487, 12640, 12797, 12955, 13107]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover4 :
    ∀ k : ℕ, 8668 ≤ k → k ≤ 13107 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 13107 ends4 8668 (by decide +kernel)

private def ends5 : List ℕ :=
  [13276, 13450, 13657, 13840, 13985, 14153, 14314, 14513,
    14716, 14917, 15100, 15280, 15460, 15629, 15830, 16006,
    16165, 16347, 16552, 16758, 16983, 17230, 17462, 17712,
    17960, 18179, 18404, 18644, 18895, 19142, 19382, 19596]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover5 :
    ∀ k : ℕ, 13108 ≤ k → k ≤ 19596 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 19596 ends5 13108 (by decide +kernel)

private def ends6 : List ℕ :=
  [19815, 20044, 20270, 20503, 20729, 20980, 21239, 21562,
    21880, 22163, 22468, 22753, 23042, 23330, 23622, 23864,
    24106, 24347, 24619, 24915, 25226, 25555, 25846, 26179,
    26497, 26815, 27114, 27408, 27742, 28050, 28404, 28758]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover6 :
    ∀ k : ℕ, 19597 ≤ k → k ≤ 28758 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 28758 ends6 19597 (by decide +kernel)

private def ends7 : List ℕ :=
  [29147, 29580, 30010, 30443, 30858, 31266, 31649, 31995,
    32386, 32756, 33105, 33494, 33850, 34217, 34588, 34948,
    35294, 35654, 36046, 36489, 36937, 37362, 37786, 38256,
    38713, 39172, 39670, 40133, 40626, 41146, 41668, 42163]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover7 :
    ∀ k : ℕ, 28759 ≤ k → k ≤ 42163 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 42163 ends7 28759 (by decide +kernel)

private def ends8 : List ℕ :=
  [42648, 43113, 43576, 44070, 44569, 45069, 45575, 46083,
    46576, 47146, 47702, 48324, 48947, 49558, 50128, 50675,
    51246, 51856, 52430, 53063, 53638, 54286, 54894, 55559,
    56225, 56882, 57505, 58108, 58766, 59402, 59999, 60652]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover8 :
    ∀ k : ℕ, 42164 ≤ k → k ≤ 60652 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 60652 ends8 42164 (by decide +kernel)

private def ends9 : List ℕ :=
  [61319, 62002, 62719, 63432, 64143, 64860, 65623, 66345,
    67119, 67872, 68683, 69496, 70304, 71120, 72012, 72858,
    73646, 74445, 75238, 76113, 76992, 77873, 78856, 79820,
    80724, 81619, 82528, 83384, 84230, 85065, 85930, 86842]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover9 :
    ∀ k : ℕ, 60653 ≤ k → k ≤ 86842 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 86842 ends9 60653 (by decide +kernel)

private def ends10 : List ℕ :=
  [87752, 88674, 89606, 90524, 91467, 92430, 93402, 94429,
    95444, 96487, 97570, 98709, 99870, 101047, 102160, 103236,
    104402, 105586, 106755, 107940, 109092, 110213, 111399, 112572,
    113777, 115005, 116305, 117585, 118853, 120029, 121270, 122510]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover10 :
    ∀ k : ℕ, 86843 ≤ k → k ≤ 122510 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 122510 ends10 86843 (by decide +kernel)

private def ends11 : List ℕ :=
  [123820, 125140, 126526, 127932, 129377, 130773, 132103, 133435,
    134843, 136384, 137942, 139438, 140960, 142513, 144092, 145502,
    147017, 148410, 149890, 151316, 152729, 154320, 155889, 157375,
    158926, 160546, 162307, 164010, 165828, 167682, 169575, 171484]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover11 :
    ∀ k : ℕ, 122511 ≤ k → k ≤ 171484 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 171484 ends11 122511 (by decide +kernel)

private def ends12 : List ℕ :=
  [173314, 175225, 177093, 179040, 181006, 182947, 184932, 186829,
    188737, 190689, 192616, 194552, 196406, 198385, 200427, 202449,
    204399, 206332, 208335, 210390, 212446, 214663, 216775, 219089,
    221374, 223693, 226072, 228476, 230756, 233012, 235259, 237602]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover12 :
    ∀ k : ℕ, 171485 ≤ k → k ≤ 237602 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 237602 ends12 171485 (by decide +kernel)

private def ends13 : List ℕ :=
  [240044, 242494, 244912, 247375, 249950, 252609, 255193, 257830,
    260412, 263130, 265870, 268596, 271392, 274129, 276780, 279537,
    282249, 285043, 287862, 290690, 293598, 296626, 299670, 302749,
    305856, 308938, 312243, 315502, 318606, 321756, 324772, 327934]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover13 :
    ∀ k : ℕ, 237603 ≤ k → k ≤ 327934 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 327934 ends13 237603 (by decide +kernel)

private def ends14 : List ℕ :=
  [331175, 334370, 337516, 340713, 344052, 347403, 350805, 354260,
    357845, 361462, 364996, 368627, 372297, 375894, 379485, 383164,
    386962, 390726, 394399, 398097, 402019, 405916, 409924, 414055,
    418330, 422487, 426709, 430855, 434974, 439339, 443665, 448060]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover14 :
    ∀ k : ℕ, 327935 ≤ k → k ≤ 448060 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 448060 ends14 327935 (by decide +kernel)

private def ends15 : List ℕ :=
  [452593, 457052, 461616, 466180, 470815, 475539, 480177, 484706,
    489279, 493963, 498433, 502873, 507486, 512329, 517220, 522083,
    526942, 531862, 536697, 541663, 546738, 551773, 556905, 562332,
    567649, 573160, 578562, 584000, 589752, 595546, 601543, 607515]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover15 :
    ∀ k : ℕ, 448061 ≤ k → k ≤ 607515 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 607515 ends15 448061 (by decide +kernel)

private def ends16 : List ℕ :=
  [613484, 619364, 625076, 630999, 636963, 643167, 649239, 655359,
    661622, 667959, 674082, 680283, 686569, 692892, 699372, 706007,
    712557, 719049, 725700, 732453, 739350, 746329, 753499, 758710]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cover16 :
    ∀ k : ℕ, 607516 ≤ k → k ≤ 758710 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  chunkCoveredEnds_sound counts_correct 758710 ends16 607516 (by decide +kernel)

private theorem coverage_all :
    ∀ k : ℕ, 1324 ≤ k → k ≤ 758710 →
      π (3 * k) - π (2 * k) ≤ π (2 * k) - π k :=
  joinCoverage cover0 (joinCoverage cover1 (joinCoverage cover2 (joinCoverage cover3 (joinCoverage cover4 (joinCoverage cover5 (joinCoverage cover6 (joinCoverage cover7 (joinCoverage cover8 (joinCoverage cover9 (joinCoverage cover10 (joinCoverage cover11 (joinCoverage cover12 (joinCoverage cover13 (joinCoverage cover14 (joinCoverage cover15 (cover16))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem finite : OMA.R_oeis_a342070_R2.H2 := by
  have h1323 : π 1323 = 216 := chunkLookup_sound counts_correct (by decide +kernel)
  have h2646 : π (2 * 1323) = 382 :=
    chunkLookup_sound counts_correct (by decide +kernel)
  have h3969 : π (3 * 1323) = 549 :=
    chunkLookup_sound counts_correct (by decide +kernel)
  refine ⟨?_, ?_⟩
  · omega
  · intro k hlo hhi
    exact coverage_all k (by omega) (by omega)

end PrimeCountCertificate

theorem OMA.solution : OMA.R_oeis_a342070_R2.H2 :=
  PrimeCountCertificate.finite
