import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from merged Left to Solve proof
-- Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H3.
-- Source: lefttosolve2/open-math-agents main, commit 15a200a6aec853255730f276e1325bd6a72ac4db.
-- Apache-2.0; original authors and Left to Solve contributors.

namespace OddWeirdSubproblems

open Finset
open scoped BigOperators

abbrev z0 := List (ℕ × ℕ)

def z1 (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => z1 p e + p ^ (e + 1)

theorem z2 (p e : ℕ) : z1 p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [z1]
  | succ e ih => rw [z1, sum_range_succ, ih]

def z3 (fs : z0) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def z4 (fs : z0) : ℕ := (fs.map fun (p, e) => z1 p e).prod

def z5 (p e : ℕ) : ℚ := (z1 p e : ℚ) / (p : ℚ) ^ e

def z6 (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure z7 where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def z7.Fits (s : z7) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def z7.upper (s : z7) : ℚ :=
  if s.fixed then z5 s.prime s.exponent else z6 s.prime

def z8 : ℕ → z0 → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ z8 (q + 2) qs

def z9 : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => z6 p * z9 (p + 2) r

theorem z10 {p e : ℕ} (hp : 1 < p) :
    z5 p e ≤ z6 p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold z5 z6
  rw [z2]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem z11 {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    z6 q ≤ z6 p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold z6
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem z12 {s : z7} {x : ℕ × ℕ} (h : s.Fits x) :
    z5 x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [z7.upper, hf, hs] using (z10 (e := x.2) hp.one_lt)
  · simp [z7.upper, hf, hs, he hf]

theorem z13 (p e : ℕ) : 0 ≤ z5 p e := by unfold z5; positivity

theorem z14 {p : ℕ} (hp : 1 < p) : 0 ≤ z6 p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem z15 (xs : z0) :
    (xs.map fun x => z5 x.1 x.2).prod = (z4 xs : ℚ) / (z3 xs : ℚ) := by
  induction xs with
  | nil => simp [z4, z3]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [z5, z4, z3, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem z16 (xs : z0) :
    0 ≤ (xs.map fun x => z5 x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (z13 _ _) ih

theorem z17 {ss : List z7} {xs : z0}
    (h : List.Forall₂ z7.Fits ss xs) :
    (xs.map fun x => z5 x.1 x.2).prod ≤ (ss.map z7.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (z12 h₁) ih ?_ ((z13 _ _).trans (z12 h₁))
    exact z16 _

theorem z18 {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ z9 p r := by
  induction r generalizing p with
  | zero => simp [z9]
  | succ r ih => exact mul_nonneg (z14 hp) (ih (by omega))

theorem z19 {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    z9 q r ≤ z9 p r := by
  induction r generalizing p q with
  | zero => simp [z9]
  | succ r ih =>
    exact mul_le_mul (z11 hp hpq) (ih (by omega) (by omega))
      (z18 (show 1 < q + 2 by omega) r) (z14 hp)

theorem z20 {p : ℕ} {xs : z0} (hp : 1 < p) (h : z8 p xs) :
    (xs.map fun x => z5 x.1 x.2).prod ≤ z9 p xs.length := by
  induction xs generalizing p with
  | nil => simp [z9]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, z9]
    exact mul_le_mul ((z10 hq.one_lt).trans (z11 hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (z19 (show 1 < p + 2 by omega) (by omega) xs.length))
      (z16 xs) (z14 hp)

def z21 (xs : z0) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem z22 (x : ℕ × ℕ) (xs : z0) :
    z3 (x :: xs) = x.1 ^ x.2 * z3 xs := rfl

theorem z23 (xs ys : z0) : z3 (xs ++ ys) = z3 xs * z3 ys := by
  simp [z3, List.prod_append]

theorem z24 (xs ys : z0) :
    z4 (xs ++ ys) = z4 xs * z4 ys := by
  simp [z4, List.prod_append]

theorem z25 {xs : z0} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < z3 xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [z22]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem z26 {xs : z0} (hs : z21 xs) :
    z4 xs = ∑ d ∈ (z3 xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (z3 xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [z22, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change z1 x.1 x.2 * z4 xs = _
    rw [z2]

theorem z27 {xs : z0} (hs : z21 xs) :
    (z3 xs).Deficient ↔ z4 xs < 2 * z3 xs := by
  rw [z26 hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem z28 {s : z7} {ss : List z7} {xs : z0}
    (h : List.Forall₂ z7.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

structure z29 where
  slots : List z7
  next : ℕ
  remaining : ℕ

def z29.Matches (b : z29) (xs ys : z0) : Prop :=
  List.Forall₂ z7.Fits b.slots xs ∧ z8 b.next ys ∧ ys.length = b.remaining

def z29.Closed (b : z29) : Prop :=
  ∀ xs ys, b.Matches xs ys → z21 (xs ++ ys) →
    (z3 (xs ++ ys)).Weird →
    (∀ d ∈ (z3 (xs ++ ys)).properDivisors, d.Deficient) → False

def z29.upper (b : z29) : ℚ := (b.slots.map z7.upper).prod * z9 b.next b.remaining

def z7.upperNum (s : z7) : ℕ :=
  if s.fixed then z1 s.prime s.exponent else s.prime

def z7.upperDen (s : z7) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def z30 : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * z30 (p + 2) r

def z31 : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * z31 (p + 2) r

def z29.upperNum (b : z29) : ℕ := (b.slots.map z7.upperNum).prod * z30 b.next b.remaining

def z29.upperDen (b : z29) : ℕ := (b.slots.map z7.upperDen).prod * z31 b.next b.remaining

theorem z7.upper_eq (s : z7) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [z7.upper, z7.upperNum, z7.upperDen, hs, z6, Nat.cast_sub h]
  · simp [z7.upper, z7.upperNum, z7.upperDen, hs, z5]

theorem z32 {ss : List z7} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map z7.upper).prod = ((ss.map z7.upperNum).prod : ℚ) /
      ((ss.map z7.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem z33 {p : ℕ} (hp : 1 < p) (r : ℕ) :
    z9 p r = (z30 p r : ℚ) / (z31 p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [z9, z30, z31]
  | succ r ih =>
    simp only [z9, z30, z31, Nat.cast_mul, z6]
    rw [ih (by omega), div_mul_div_comm, Nat.cast_sub (show 1 ≤ p by omega)]
    simp

theorem z7.upperDen_pos (s : z7) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold z7.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem z34 {ss : List z7} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map z7.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem z35 {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < z31 p r := by
  induction r generalizing p with
  | zero => simp [z31]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem z36 {b : z29} (hnext : 1 < b.next) (hbound : b.upper ≤ 2) :
    b.Closed := by
  intro xs ys ⟨hxs, hys, hylen⟩ hvalid hw _
  have hprod :
      ((xs ++ ys).map fun x => z5 x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, z29.upper, ← hylen]
    have h := z17 hxs
    exact mul_le_mul h (z20 hnext hys) (z16 _)
      ((z16 _).trans h)
  rw [z15, z26 hvalid, ← Nat.abundancyIndex] at hprod
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hprod.trans hbound)

theorem z37 {b : z29} (hnext : 1 < b.next)
    (hbound : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys hmatch hcoord hw hprim
  have hslot (s : z7) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hfit⟩ := z28 hmatch.1 hs
    rw [hfit.2.1]
    exact hfit.1.one_lt
  have hden : 0 < b.upperDen := Nat.mul_pos (z34 hslot) (z35 hnext _)
  have h : b.upper ≤ 2 := by
    rw [z29.upper, z32 hslot, z33 hnext, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  exact z36 hnext h xs ys hmatch hcoord hw hprim

theorem z38 {xs ys : z0} (h : z21 (xs ++ ys)) :
    z21 xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

def z39 : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && z39 (b :: as)

theorem z40 {ds : List ℕ} (h : z39 ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [z39, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem z41 {ds : List ℕ} (h : z39 ds = true) : ds.Nodup :=
  (z40 h).imp Nat.ne_of_lt

theorem z42 {p : ℕ} {ys : z0} (h : z8 p ys)
    (hne : ys ≠ []) : 1 < z3 ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [z22]
    change 1 < q ^ e * z3 ys
    by_cases hnil : ys = []
    · simpa [hnil, z3] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

def z43 (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem z44 {n p a : ℕ} :
    (p, a) ∈ z43 n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [z43, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem z45 (n : ℕ) :
    (z43 n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [z43, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem z46 (n : ℕ) :
    (z43 n).length = n.primeFactors.card := by
  simp [z43, Finset.length_sort]

theorem z47 {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ z43 n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := z44.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem z48 {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ z43 n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (z44.mp hx).1)

theorem z49 (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((z43 n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [z43, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem z50 {n : ℕ} (hn : n ≠ 0) :
    ((z43 n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [z49]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem z51 {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), z43 n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [z43, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

def z52 : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * z52 (p + 2) r

theorem z53 {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    z52 p r ≤ z52 q r := by
  induction r generalizing p q with
  | zero => simp [z52]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

theorem z54 {ys : z0} {p : ℕ} (h : z8 p ys) :
    z52 p ys.length ≤ z3 ys := by
  induction ys generalizing p with
  | nil => simp [z52, z3]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [z22]
    simp only [List.length_cons, z52]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (z53 (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

theorem z55 {p q : ℕ} {xs : z0} (hp : p ≤ q) (h : z8 q xs) :
    z8 p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem z56 {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem z57 {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

def z59 (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def z60 (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def z61 : List ℕ → ℕ
  | [] => 1
  | w :: ws => z60 (z61 ws) w

theorem z62 {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (z61 ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [z61, z60, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def z63 (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((z61 ds >>> a) &&& mask) = mask)

theorem z64 {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : z63 ds a b = true) :
    z59 ds.toFinset a b := by
  intro x hlo hhi
  simp only [z63, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact z62 hnodup hb

def z65 (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && z65 a (b + w) ws

theorem z66 {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : z59 ds.toFinset a b)
    (h : z65 a b ws = true) :
    z59 (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [z65, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact z56 hnot hcover h.1

theorem z67 {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : z59 D a b) : z59 E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def z68 (n : ℕ) (ds : List ℕ) : Bool :=
  z39 ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem z69 {n : ℕ} {ds : List ℕ} (h : z68 n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [z68, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨z41 h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem z70 {n a b : ℕ} {ds ws : List ℕ}
    (hd : z68 n (ds ++ ws) = true)
    (hb : z63 ds a b = true) (hg : z65 a b ws = true) :
    z59 n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := z69 hd
  exact z67 hsub (z66 hnodup
    (z64 (List.nodup_append.mp hnodup).1 hb) hg)

theorem z71 {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

def z73 : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ z73 (G + d) ds

theorem z73.scale {G : ℕ} {ds : List ℕ} (h : z73 G ds) (v : ℕ) :
    z73 (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

theorem z74 {C T G : ℕ} {ws : List ℕ}
    (hgap : z73 G ws) (hwidth : G + 2 * C ≤ T + 1) :
    z65 C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [z65, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem z75 {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : z59 D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : z73 G ws) (hwidth : G + 2 * C ≤ T + 1) :
    z59 (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := z66 hnodup (by simpa using hcover)
    (z74 hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

theorem z76 {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

theorem z77 {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := z76 hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem z78 {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : z73 G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    z59 m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    z59 n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, z71 hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := z75 hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := z56 hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    z77 (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact z67 hsub hmore

theorem z79 {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [z76 hp hpu (a + 1), z76 hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem z80 {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : z73 G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    z59 m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      z59 n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : z59 (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      z59 (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := z79 hp hpu
    refine ⟨z78 (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : z59 (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

def z81 (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

theorem z82 {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← z71 (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

theorem z83 {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    z73 g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem z81.prefixGapBound_sort {n g : ℕ} (hg : z81 n g) :
    z73 g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply z83 (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← z82 (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

def z84 (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def z85 (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ z84 D x

theorem z85.mono {D E : Finset ℕ} {C G : ℕ} (h : z85 D C G)
    (hsub : D ⊆ E) : z85 E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem z86 {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : z59 n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : z85 n.properDivisors C G) : z81 n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ z84 D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

theorem z87 {p : ℕ} {xs : z0} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (z3 xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem z88 {n lo hi : ℕ}
    (h : z59 n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    z59 n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact z57 h hlo hhi x (by omega) hy

structure z89 where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def z89.ok (data : z89) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  z68 n (data.seed ++ data.growth) &&
    z63 data.seed data.low data.seedHigh &&
    z65 data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem z89.sound {data : z89} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    z59 n.properDivisors data.low (total - data.low) := by
  simp only [z89.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact z88 (z70 h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

theorem z90 {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

theorem z91 {fs : z0} (hv : z21 fs) :
    ∑ d ∈ (z3 fs).properDivisors, d = z4 fs - z3 fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := z3 fs)
  rw [← z26 hv] at hs
  omega

theorem z89.seed_sound {data : z89} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [z89.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := z69 hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

def z92 (u C G : ℕ) (NS : List ℕ) : Prop :=
  0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ ∑ d ∈ u.properDivisors, d ∧
    z59 u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) ∧
    z85 u.properDivisors C G ∧
    ∀ x, x < C → x ∉ NS → z84 u.properDivisors x

def z93 (seed : List ℕ) (C : ℕ) : List ℕ :=
  (List.range C).filter fun x => !(z61 seed).testBit x

def z94 (B C G : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | _, _, _, 0 => true
  | base, Tl, P, rem + 1 =>
    decide (B ≤ base * ((Tl + 1 - 2 * C) / G + 1) ^ (rem + 1)) &&
      z94 B C G (base * P) (Tl * P) (P + 2) rem

theorem z95 {u s w sw x' g A D inv : ℕ} (hg : 0 < g) (hApos : 0 < A)
    (hA : s = g * A) (hD : 2 * u = g * D) (hinv : (D * inv) % A = 1 % A)
    (heq : s * sw = 2 * u * w + g * x') :
    w % A = ((A - x' % A) * inv) % A := by
  have h1 : A * sw = D * w + x' := by
    have h : g * (A * sw) = g * (D * w + x') := by
      rw [hA, hD] at heq
      linarith
    exact Nat.eq_of_mul_eq_mul_left hg h
  have hinvm : D * inv ≡ 1 [MOD A] := hinv
  have h2 : D * w + x' ≡ 0 [MOD A] :=
    (Nat.modEq_zero_iff_dvd).2 ⟨sw, by linarith⟩
  have h3 : w + inv * x' ≡ 0 [MOD A] := by
    calc w + inv * x' = w * 1 + inv * x' := by ring
      _ ≡ w * (D * inv) + inv * x' [MOD A] := (hinvm.mul_left w).symm.add_right _
      _ = inv * (D * w + x') := by ring
      _ ≡ inv * 0 [MOD A] := h2.mul_left inv
      _ = 0 := by ring
  have hdvd : A ∣ A - x' % A + x' := by
    have hlt := Nat.mod_lt x' hApos
    have hdm := Nat.div_add_mod x' A
    refine ⟨1 + x' / A, ?_⟩
    rw [mul_add, mul_one]
    omega
  have h4 : ((A - x' % A) * inv) % A + inv * x' ≡ 0 [MOD A] := by
    calc ((A - x' % A) * inv) % A + inv * x'
        ≡ (A - x' % A) * inv + inv * x' [MOD A] :=
          (Nat.mod_modEq _ _).add_right _
      _ = inv * (A - x' % A + x') := by ring
      _ ≡ inv * 0 [MOD A] :=
          (((Nat.modEq_zero_iff_dvd).2 hdvd)).mul_left inv
      _ = 0 := by ring
  have h5 : w + inv * x' ≡ ((A - x' % A) * inv) % A + inv * x' [MOD A] :=
    h3.trans h4.symm
  have h6 : w ≡ ((A - x' % A) * inv) % A [MOD A] := Nat.ModEq.add_right_cancel' _ h5
  have h7 : w % A = (((A - x' % A) * inv) % A) % A := h6
  rw [h7, Nat.mod_mod]

theorem z96 {u s w sw x' g A D inv B : ℕ} (hg : 0 < g)
    (hA : s = g * A) (hD : 2 * u = g * D) (hinv : (D * inv) % A = 1 % A)
    (heq : s * sw = 2 * u * w + g * x')
    (hB : B ≤ u * (((A - x' % A) * inv) % A)) : B ≤ u * w := by
  rcases Nat.eq_zero_or_pos A with h0 | hpos
  · subst h0
    have h : ((0 - x' % 0) * inv) % 0 = 0 := by simp
    rw [h, mul_zero] at hB
    exact le_trans hB (Nat.zero_le _)
  · have hr := z95 hg hpos hA hD hinv heq
    rw [← hr] at hB
    exact le_trans hB (Nat.mul_le_mul_left u (Nat.mod_le w A))

theorem z97 {u s q x : ℕ} (hdef : s < 2 * u)
    (heq : s * (q + 1) = 2 * u * q + x) :
    x ≤ s ∧ (2 * u - s) ∣ (s - x) ∧ (s - x) / (2 * u - s) = q := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * u = s + d := ⟨2 * u - s, by omega⟩
  have hd' : 2 * u - s = d := by omega
  have hdpos : 0 < d := by omega
  rw [hd] at heq
  have hs : s = d * q + x := by linarith
  have hsx : s - x = d * q := by omega
  rw [hd', hsx]
  refine ⟨by omega, ⟨q, rfl⟩, Nat.mul_div_cancel_left q hdpos⟩

theorem z98 (q b : ℕ) (hq : 1 ≤ q) :
    z1 q b * (q - 1) + 1 = q ^ (b + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  induction b with
  | zero => simp [z1]
  | succ b ih =>
    rw [z1]
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ (k + 1) (b + 1)]
    linarith

theorem z99 {u s q b : ℕ} (hu : 0 < u) (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hab : 2 * (u * q ^ b) < s * z1 q b) : (2 * u - s) * q < 2 * u := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hP := z98 (k + 1) b (by omega)
  simp only [Nat.add_sub_cancel] at hP
  have hspos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at hab
    · exact h
  have h1 : (k + 1) ^ b * (2 * u * k) < (k + 1) ^ b * (s * (k + 1)) := by
    have h2 : 2 * (u * (k + 1) ^ b) * k < s * z1 (k + 1) b * k :=
      mul_lt_mul_of_pos_right hab (by omega)
    calc (k + 1) ^ b * (2 * u * k) = 2 * (u * (k + 1) ^ b) * k := by ring
      _ < s * z1 (k + 1) b * k := h2
      _ = s * (z1 (k + 1) b * k) := by ring
      _ < s * (z1 (k + 1) b * k + 1) := by
          rw [mul_add, mul_one]; omega
      _ = s * (k + 1) ^ (b + 1) := by rw [hP]
      _ = (k + 1) ^ b * (s * (k + 1)) := by ring
  have h3 := Nat.lt_of_mul_lt_mul_left h1
  by_cases h : 2 * u ≤ s
  · have h0 : 2 * u - s = 0 := by omega
    rw [h0, zero_mul]
    omega
  · obtain ⟨d, hd⟩ : ∃ d, 2 * u = s + d := ⟨2 * u - s, by omega⟩
    have hd' : 2 * u - s = d := by omega
    rw [hd']
    rw [hd] at h3 ⊢
    linarith

theorem z100 {u s q b : ℕ} (hu : 0 < u) (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hdefq : s * (q + 1) < 2 * (u * q))
    (hab : 2 * (u * q ^ b) < s * z1 q b) :
    q = s / (2 * u - s) + 1 ∧ ¬ (2 * u - s) ∣ s := by
  have hbound := z99 hu hq hb hab
  have hs : s < 2 * u := by
    by_contra h
    replace h := not_lt.mp h
    have := Nat.mul_le_mul_right (q + 1) h
    nlinarith
  obtain ⟨d, hd⟩ : ∃ d, 2 * u = s + d := ⟨2 * u - s, by omega⟩
  have hd' : 2 * u - s = d := by omega
  have hdpos : 0 < d := by omega
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [hd'] at hbound ⊢
  have e1 : 2 * (u * (k + 1)) = 2 * u * (k + 1) := by ring
  rw [e1, hd] at hdefq
  rw [hd] at hbound
  have hlo : d * k < s := by nlinarith
  have hhi : s < d * (k + 1) := by nlinarith
  constructor
  · have : s / d = k := Nat.div_eq_of_lt_le (by linarith) (by linarith)
    omega
  · rintro ⟨c, hc⟩
    have h1 : d * k < d * c := by rw [← hc]; exact hlo
    have h2 : d * c < d * (k + 1) := by rw [← hc]; exact hhi
    have h3 := Nat.lt_of_mul_lt_mul_left h1
    have h4 := Nat.lt_of_mul_lt_mul_left h2
    omega

theorem z101 {n C G : ℕ} {NS : List ℕ} (h : z92 n C G NS)
    (hA : n.Abundant) (hE : (∑ d ∈ n.divisors, d) - 2 * n ∉ NS) : n.Pseudoperfect := by
  obtain ⟨hC, hG, hCn, hCT, hcover, hlow, hsmall⟩ := h
  let T := ∑ d ∈ n.properDivisors, d
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  rw [heq, show T + n - 2 * n = T - n by omega] at hE
  have hwitness : z84 n.properDivisors (T - n) := by
    by_cases hlt : T - n < C
    · exact hsmall _ hlt hE
    · exact hcover (T - n) (by omega) (by omega)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  omega

theorem z92.lift {u C G : ℕ} {NS : List ℕ} (h : z92 u C G NS) {p : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u)
    (h1 : p * G + 2 * C ≤ (∑ d ∈ u.properDivisors, d) + 1)
    (h2 : u + 2 * C ≤ (p + 1) * (∑ d ∈ u.properDivisors, d) + 1) (e : ℕ) :
    z92 (u * p ^ e) C G NS := by
  obtain ⟨hC, hG, hCu, hCT, hcover, hlow, hsmall⟩ := h
  have hu : 0 < u := by omega
  have hlift := z80 (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
    (z86 hG hCT hcover hlow).prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
  have hl : u + 2 * C ≤ (∑ d ∈ u.properDivisors, d) + p * (∑ d ∈ u.properDivisors, d) + 1 := by
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using h2
  have hcov := hlift hcover h1 hl e
  have hpe : 0 < u * p ^ e := Nat.mul_pos hu (pow_pos hp.pos e)
  have hsub := z90 hpe (dvd_mul_right u (p ^ e))
  refine ⟨hC, hG, hCu.trans (Nat.le_mul_of_pos_right u (pow_pos hp.pos e)),
    hCT.trans (sum_le_sum_of_subset hsub), hcov, hlow.mono hsub, ?_⟩
  intro x hx hxn
  obtain ⟨t, ht, hs⟩ := hsmall x hx hxn
  exact ⟨t, ht.trans hsub, hs⟩

theorem z102 {fs : z0} (hv : z21 fs)
    {data : z89} {G : ℕ}
    (hok : data.ok (z3 fs) (z4 fs - z3 fs) = true)
    (hpos : 0 < data.low ∧ 0 < G ∧ data.low ≤ z3 fs ∧
      2 * data.low ≤ z4 fs - z3 fs)
    (hdense : z85 data.seed.toFinset data.low G) :
    z92 (z3 fs) data.low G (z93 data.seed data.low) := by
  have hps := z91 hv
  obtain ⟨hnodup, hsub⟩ := z89.seed_sound hok
  have hcov := z89.sound hps hok
  refine ⟨hpos.1, hpos.2.1, hpos.2.2.1, by rw [hps]; exact hpos.2.2.2,
    by rw [hps]; exact hcov,
    hdense.mono hsub, ?_⟩
  intro x hx hxn
  have hbit : (z61 data.seed).testBit x = true := by
    by_contra hb
    apply hxn
    simp only [z93, List.mem_filter, List.mem_range]
    exact ⟨hx, by simpa using hb⟩
  obtain ⟨t, ht, hs⟩ := z62 hnodup hbit
  exact ⟨t, ht.trans hsub, hs⟩

def z103 (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | G + 1 => z103 bits G ||| (bits >>> G)

def z104 (bits C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((z103 bits G &&& mask) = mask)

theorem z105 (bits : ℕ) (G j : ℕ) (h : (z103 bits G).testBit j = true) :
    ∃ i, i < G ∧ bits.testBit (j + i) = true := by
  induction G with
  | zero => simp [z103] at h
  | succ G ih =>
    simp only [z103, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rcases h with h | h
    · obtain ⟨i, hi, hb⟩ := ih h
      exact ⟨i, by omega, hb⟩
    · exact ⟨G, by omega, by rwa [Nat.add_comm]⟩

theorem z106 {seed : List ℕ} {C G : ℕ} (hn : seed.Nodup)
    (h : z104 (z61 seed) C G = true) : z85 seed.toFinset C G := by
  intro j hj
  simp only [z104, decide_eq_true_eq] at h
  have h1 := congrArg (fun x => Nat.testBit x j) h
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h1
  have hjm : j < C + 1 - G := by omega
  simp only [hjm, decide_true, Bool.and_true] at h1
  obtain ⟨i, hi, hb⟩ := z105 _ G j h1
  exact ⟨j + i, by omega, by omega, z62 hn hb⟩

def z107 (fs : z0) (data : z89) (G : ℕ) : Bool :=
  let u := z3 fs
  let T := z4 fs - u
  data.ok u T && decide (0 < data.low ∧ 0 < G ∧ data.low ≤ u ∧ 2 * data.low ≤ T) &&
    z104 (z61 data.seed) data.low G

theorem z108 {fs : z0} (hv : z21 fs)
    {data : z89} {G : ℕ} (h : z107 fs data G = true) :
    z92 (z3 fs) data.low G (z93 data.seed data.low) := by
  simp only [z107, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hok, hpos⟩, hd⟩ := h
  obtain ⟨hnodup, _⟩ := z89.seed_sound hok
  exact z102 hv hok hpos (z106 hnodup hd)

theorem z109 (u w : ℕ) (hu : 0 < u) (hw : 0 < w) :
    w * ∑ d ∈ u.properDivisors, d ≤ ∑ d ∈ (u * w).properDivisors, d := by
  have hinj : Set.InjOn (fun d => d * w) (u.properDivisors : Set ℕ) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right hw h
  have hsub : u.properDivisors.image (fun d => d * w) ⊆ (u * w).properDivisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    rw [Nat.mem_properDivisors] at hd ⊢
    exact ⟨Nat.mul_dvd_mul_right hd.1 w, by nlinarith [hd.2]⟩
  calc w * ∑ d ∈ u.properDivisors, d = ∑ d ∈ u.properDivisors, d * w := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun d _ => mul_comm _ _)
    _ = ∑ x ∈ u.properDivisors.image (fun d => d * w), x := (Finset.sum_image (f := fun x => x) (g := fun d => d * w) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

theorem z110 {q : ℕ} {ys : z0} (h : z8 q ys) :
    q ^ ys.length ≤ z3 ys := by
  induction ys generalizing q with
  | nil => simp [z3]
  | cons x ys ih =>
    obtain ⟨q', e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    have h1 : (q' + 2) ^ ys.length ≤ z3 ys := ih ht
    have h2 : q' ^ ys.length ≤ z3 ys :=
      le_trans (Nat.pow_le_pow_left (by omega) _) h1
    have h3 : q' ≤ q' ^ e := Nat.le_self_pow (by omega) q'
    have hn : z3 ((q', e) :: ys) = q' ^ e * z3 ys := z22 _ _
    rw [hn, List.length_cons, pow_succ]
    calc q ^ ys.length * q ≤ q' ^ ys.length * q' :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hlo _) hlo
      _ ≤ z3 ys * q' ^ e := Nat.mul_le_mul h2 h3
      _ = q' ^ e * z3 ys := mul_comm _ _

theorem z111 {B u C G P : ℕ} {NS : List ℕ}
    (hC : 0 < C) (hG : 0 < G) (hu : 0 < u)
    (hA2 : u + 2 * C ≤ (P + 1) * (∑ d ∈ u.properDivisors, d) + 1) :
    ∀ (ys : z0) (w wmin Pj : ℕ), 0 < w → wmin ≤ w → P ≤ Pj →
      z92 (u * w) C G NS → z21 ys → z8 Pj ys →
      (u * w).Coprime (z3 ys) → u * w * z3 ys < B →
      z94 B C G (u * wmin) ((∑ d ∈ u.properDivisors, d) * wmin) Pj ys.length = true →
      z92 (u * w * z3 ys) C G NS := by
  intro ys
  induction ys with
  | nil =>
    intro w wmin Pj hw hwmin hPj hinv hv htail hcop hlt hok
    simpa [z3] using hinv
  | cons x ys' ih =>
    intro w wmin Pj hw hwmin hPj hinv hv htail hcop hlt hok
    obtain ⟨q, e⟩ := x
    obtain ⟨hPjq, hq2, hqp, hqodd, he, htail'⟩ := htail
    have hn : z3 ((q, e) :: ys') = q ^ e * z3 ys' := z22 _ _
    generalize hT : (∑ d ∈ u.properDivisors, d) = T at hA2 hok
    simp only [List.length_cons, z94, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hok1, hok2⟩ := hok
    obtain ⟨D, hD⟩ : ∃ D, D = (T * wmin + 1 - 2 * C) / G := ⟨_, rfl⟩
    rw [← hD] at hok1
    have hTx : w * T ≤ ∑ d ∈ (u * w).properDivisors, d := by
      rw [← hT]; exact z109 u w hu hw
    have hTl : T * wmin ≤ w * T :=
      calc T * wmin ≤ T * w := Nat.mul_le_mul_left _ hwmin
        _ = w * T := mul_comm _ _
    have hqe : q ≤ q ^ e := Nat.le_self_pow (by omega) q
    have hpow : q ^ (ys'.length + 1) ≤ z3 ((q, e) :: ys') := by
      have h1 : q ^ ys'.length ≤ z3 ys' :=
        z110 (z55 (by omega : q ≤ q + 2) htail')
      rw [hn, pow_succ]
      calc q ^ ys'.length * q ≤ z3 ys' * q ^ e := Nat.mul_le_mul h1 hqe
        _ = q ^ e * z3 ys' := mul_comm _ _
    have hqD : q ≤ D := by
      by_contra hlt'
      have hQ : D + 1 ≤ q := Nat.lt_of_not_ge hlt'
      have hQ2 : (D + 1) ^ (ys'.length + 1) ≤ q ^ (ys'.length + 1) :=
        Nat.pow_le_pow_left hQ _
      have hb : B ≤ u * w * z3 ((q, e) :: ys') :=
        calc B ≤ u * wmin * (D + 1) ^ (ys'.length + 1) := hok1
          _ ≤ u * w * q ^ (ys'.length + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left u hwmin) hQ2
          _ ≤ _ := Nat.mul_le_mul_left _ hpow
      omega
    have hqG : q * G ≤ T * wmin + 1 - 2 * C := by
      calc q * G ≤ D * G := Nat.mul_le_mul_right _ hqD
        _ ≤ _ := by rw [hD]; exact Nat.div_mul_le_self _ _
    have hqGpos : 0 < q * G := Nat.mul_pos (by omega) hG
    have h1 : q * G + 2 * C ≤ (∑ d ∈ (u * w).properDivisors, d) + 1 := by omega
    have hP1 : P + 1 ≤ q + 1 := by omega
    have hw1 : 1 ≤ w := hw
    have hC1 : 1 ≤ C := hC
    have h3 : w * ((P + 1) * T) ≤ (q + 1) * ∑ d ∈ (u * w).properDivisors, d :=
      calc w * ((P + 1) * T) = (P + 1) * (w * T) := by ring
        _ ≤ _ := Nat.mul_le_mul hP1 hTx
    have h4 : w * (u + 2 * C) ≤ w * ((P + 1) * T + 1) := Nat.mul_le_mul_left w hA2
    have h2 : u * w + 2 * C ≤ (q + 1) * (∑ d ∈ (u * w).properDivisors, d) + 1 := by
      nlinarith [h3, h4, Nat.mul_le_mul hw1 hC1]
    have hcop' : (u * w).Coprime (q ^ e * z3 ys') := by rw [← hn]; exact hcop
    have hnd : ¬ q ∣ u * w := by
      intro hd
      have hdq : q ∣ q ^ e * z3 ys' :=
        dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
      have := Nat.dvd_gcd hd hdq
      rw [Nat.Coprime.gcd_eq_one hcop'] at this
      exact hqp.one_lt.ne' (Nat.dvd_one.mp this)
    have hlift : z92 (u * w * q ^ e) C G NS :=
      z92.lift hinv hqp hnd h1 h2 e
    have hv1 := hv.1
    have hv2 := List.pairwise_cons.mp hv.2
    have hvs : z21 ys' :=
      ⟨fun y hy => hv1 y (List.mem_cons_of_mem _ hy), hv2.2⟩
    have hcopq : (q ^ e).Coprime (z3 ys') :=
      Nat.Coprime.pow_left e (z87 hqp hvs.1
        (fun y hy => (hv2.1 y hy).ne))
    have hcop1 : (u * w).Coprime (z3 ys') :=
      Nat.Coprime.coprime_mul_left_right hcop'
    have hcop2 : (u * (w * q ^ e)).Coprime (z3 ys') := by
      rw [← mul_assoc]; exact Nat.Coprime.mul_left hcop1 hcopq
    have hlt2 : u * (w * q ^ e) * z3 ys' < B := by
      have : u * (w * q ^ e) * z3 ys' = u * w * z3 ((q, e) :: ys') := by
        rw [hn]; ring
      rw [this]; exact hlt
    have hok3 : z94 B C G (u * (wmin * Pj)) (T * (wmin * Pj)) (Pj + 2) ys'.length
        = true := by
      rw [← mul_assoc, ← mul_assoc]; exact hok2
    have hw2 : 0 < w * q ^ e := Nat.mul_pos hw (pow_pos (by omega) _)
    have hwmin2 : wmin * Pj ≤ w * q ^ e :=
      Nat.mul_le_mul hwmin (le_trans hPjq hqe)
    have res := ih (w * q ^ e) (wmin * Pj) (Pj + 2) hw2 hwmin2 (by omega)
      (by rw [← mul_assoc]; exact hlift) hvs (z55 (by omega) htail') hcop2 hlt2
      (by rw [hT]; exact hok3)
    have : u * w * z3 ((q, e) :: ys') = u * (w * q ^ e) * z3 ys' := by
      rw [hn]; ring
    rw [this]; exact res

theorem z112 {B u C G P : ℕ} {NS : List ℕ} {ys : z0}
    (hinv : z92 u C G NS) (hv : z21 ys) (htail : z8 P ys)
    (hcop : u.Coprime (z3 ys)) (hlt : u * z3 ys < B)
    (hA2 : u + 2 * C ≤ (P + 1) * (∑ d ∈ u.properDivisors, d) + 1)
    (hok : z94 B C G u (∑ d ∈ u.properDivisors, d) P ys.length = true) :
    z92 (u * z3 ys) C G NS := by
  have hC : 0 < C := hinv.1
  have hG : 0 < G := hinv.2.1
  have hu : 0 < u := lt_of_lt_of_le hC hinv.2.2.1
  have := z111 (B := B) (NS := NS) hC hG hu hA2 ys 1 1 P Nat.one_pos le_rfl
    le_rfl (by rw [mul_one]; exact hinv) hv htail (by rw [mul_one]; exact hcop)
    (by rw [mul_one]; exact hlt) (by rw [mul_one, mul_one]; exact hok)
  rwa [mul_one] at this

def z113 (B u s P : ℕ) (NS : List ℕ) : Bool :=
  NS.all fun x =>
    !(decide (x ≤ s) && decide ((2 * u - s) ∣ (s - x)) &&
      decide (P ≤ (s - x) / (2 * u - s)) && decide (u * ((s - x) / (2 * u - s)) < B))

def z114 (B u s qz : ℕ) (NS : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if B ≤ u * qz ^ b then true
    else !(decide (s * z1 qz b - 2 * (u * qz ^ b) ∈ NS)) &&
      z114 B u s qz NS fuel (b + 1)

def z115 (B u s P C G : ℕ) (NS : List ℕ) : Bool :=
  decide (s < 2 * u) &&
  decide (min ((2 * u - 1) / (2 * u - s)) ((B - 1) / u) * G + 2 * C ≤ (s - u) + 1) &&
  decide (u + 2 * C ≤ (P + 1) * (s - u) + 1) &&
  z113 B u s P NS &&
  (decide ((2 * u - s) ∣ s) || decide (s / (2 * u - s) + 1 < P) ||
    z114 B u s (s / (2 * u - s) + 1) NS 80 2)

theorem z116 {B u s qz : ℕ} {NS : List ℕ} (hq : 1 ≤ qz) :
    ∀ (fuel b0 b : ℕ), z114 B u s qz NS fuel b0 = true → b0 ≤ b → u * qz ^ b < B →
      s * z1 qz b - 2 * (u * qz ^ b) ∉ NS := by
  intro fuel
  induction fuel with
  | zero => intro b0 b h; simp [z114] at h
  | succ fuel ih =>
    intro b0 b h hb hlt
    simp only [z114] at h
    by_cases hB : B ≤ u * qz ^ b0
    · exfalso
      have : u * qz ^ b0 ≤ u * qz ^ b :=
        Nat.mul_le_mul_left u (Nat.pow_le_pow_right hq hb)
      omega
    · simp only [hB, if_false, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      obtain ⟨hn, hrest⟩ := h
      rcases Nat.eq_or_lt_of_le hb with heq | hlt'
      · subst heq; exact hn
      · exact ih (b0 + 1) b hrest hlt' hlt

theorem z117 {B u s P C G : ℕ} {NS : List ℕ}
    (hs : ∑ d ∈ u.divisors, d = s) (hinv : z92 u C G NS)
    (hok : z115 B u s P C G NS = true)
    {q b : ℕ} (hq : q.Prime) (hPq : P ≤ q) (hb : 0 < b) (hqu : ¬ q ∣ u)
    (hlt : u * q ^ b < B) (hA : (u * q ^ b).Abundant)
    (hprim : ∀ d ∈ (u * q ^ b).properDivisors, d.Deficient) : (u * q ^ b).Pseudoperfect := by
  have hu : 0 < u := by
    obtain ⟨hC, _, hCu, _⟩ := hinv
    omega
  have hq2 : 2 ≤ q := hq.two_le
  unfold z115 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  have hT := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hsig : ∑ d ∈ (u * q ^ b).divisors, d = s * z1 q b := by
    rw [z76 hq hqu b, hs, z2]
  have hsigp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ b)
  have hA' : u * q ^ b < ∑ i ∈ (u * q ^ b).properDivisors, i := hA
  have hab : 2 * (u * q ^ b) < s * z1 q b := by omega
  have hbd := z99 hu hq2 (by omega) hab
  have hdpos : 0 < 2 * u - s := by omega
  have hq1 : q ≤ (2 * u - 1) / (2 * u - s) := by
    rw [Nat.le_div_iff_mul_le hdpos]
    have h' : q * (2 * u - s) < 2 * u := by rw [mul_comm]; exact hbd
    omega
  have hq3 : q ≤ (B - 1) / u := by
    rw [Nat.le_div_iff_mul_le hu]
    have : u * q ≤ u * q ^ b := Nat.mul_le_mul_left u (Nat.le_self_pow (by omega) q)
    have h'' : q * u ≤ u * q := by rw [mul_comm]
    omega
  have hmin := Nat.mul_le_mul_right G (le_min hq1 hq3)
  have hTT : s - u = ∑ d ∈ u.properDivisors, d := by omega
  rw [hTT] at h2 h3
  have h1' : q * G + 2 * C ≤ (∑ d ∈ u.properDivisors, d) + 1 := by omega
  have h2' : u + 2 * C ≤ (q + 1) * (∑ d ∈ u.properDivisors, d) + 1 := by
    have := Nat.mul_le_mul_right (∑ d ∈ u.properDivisors, d) (show P + 1 ≤ q + 1 by omega)
    omega
  have hlift := z92.lift hinv hq hqu h1' h2' b
  refine z101 hlift hA ?_
  intro hE
  rw [hsig] at hE
  rcases Nat.eq_or_lt_of_le (show 1 ≤ b by omega) with hb1 | hb2
  · subst hb1
    simp only [pow_one] at hE hab hlt
    have hps : z1 q 1 = q + 1 := by
      simp [z2, Finset.sum_range_succ, add_comm]
    rw [hps] at hE hab
    have heq : s * (q + 1) = 2 * u * q + (s * (q + 1) - 2 * (u * q)) := by
      have : 2 * u * q = 2 * (u * q) := by ring
      omega
    obtain ⟨hxs, hdvd, hdiv⟩ := z97 (by omega) heq
    have hall := List.all_eq_true.mp h4 _ hE
    have key : (decide (s * (q + 1) - 2 * (u * q) ≤ s) &&
        decide ((2 * u - s) ∣ (s - (s * (q + 1) - 2 * (u * q)))) &&
        decide (P ≤ (s - (s * (q + 1) - 2 * (u * q))) / (2 * u - s)) &&
        decide (u * ((s - (s * (q + 1) - 2 * (u * q))) / (2 * u - s)) < B)) = true := by
      rw [hdiv]
      simp [hxs, hdvd, hPq, hlt]
    rw [key] at hall
    simp at hall
  · have hmem : u * q ∈ (u * q ^ b).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨mul_dvd_mul_left u (dvd_pow_self q (by omega)), ?_⟩
      have := Nat.pow_lt_pow_right hq.one_lt (show 1 < b by omega)
      rw [pow_one] at this
      nlinarith
    have hdef := hprim _ hmem
    have hps : z1 q 1 = q + 1 := by
      simp [z2, Finset.sum_range_succ, add_comm]
    have hs1 := z76 hq hqu 1
    rw [← z2, hps, hs] at hs1
    simp only [pow_one] at hs1
    have hsp1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q)
    have hdef' : ∑ i ∈ (u * q).properDivisors, i < u * q := hdef
    have hdefq : s * (q + 1) < 2 * (u * q) := by omega
    obtain ⟨hqeq, hnd⟩ := z100 hu hq2 (by omega) hdefq hab
    rcases h5 with (h | h) | h
    · exact hnd h
    · omega
    · rw [← hqeq] at h
      exact z116 (by omega) 80 2 b h (by omega) hlt hE

def z122 (B : ℕ) (fs : z0) (P r : ℕ) : Prop :=
  ∀ ys : z0, z8 P ys → ys.length = r → z21 (fs ++ ys) →
    z3 (fs ++ ys) < B → (z3 (fs ++ ys)).Abundant →
    (∀ d ∈ (z3 (fs ++ ys)).properDivisors, d.Deficient) →
    (z3 (fs ++ ys)).Pseudoperfect

def z123 (B : ℕ) (fs : z0) (P stop r : ℕ) : Prop :=
  ∀ (q e : ℕ) (ys : z0), q < stop → z8 P ((q, e) :: ys) →
    ((q, e) :: ys).length = r → z21 (fs ++ (q, e) :: ys) →
    z3 (fs ++ (q, e) :: ys) < B → (z3 (fs ++ (q, e) :: ys)).Abundant →
    (∀ d ∈ (z3 (fs ++ (q, e) :: ys)).properDivisors, d.Deficient) →
    (z3 (fs ++ (q, e) :: ys)).Pseudoperfect

structure z124 where
  C : ℕ
  G : ℕ
  NS : List ℕ

def z125 (u : ℕ) : Option z124 → Prop
  | none => True
  | some c => z92 u c.C c.G c.NS

noncomputable def z126 {α : Type} (v : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) v (k 0) (fun p => k (p + 1))

theorem z127 {α : Type} (v : ℕ) (k : ℕ → α) : z126 v k = k v := by
  cases v <;> rfl

def z129 (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => z60 (z129 p k) (p * 2 ^ k)

def z130 (lg acc j : ℕ) : ℕ :=
  acc ||| ((z129 (2 * j + 3) (lg - Nat.log2 (2 * j + 3)) >>> (2 * (2 * j + 3))) <<<
    (2 * (2 * j + 3)))

def z131 (lg : ℕ) : ℕ := (List.range (2 ^ (lg / 2) / 2)).foldl (z130 lg) 0

def z135 : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| z135 xs

def z136 (bits C : ℕ) (NS : List ℕ) : Bool :=
  decide ((bits ||| z135 NS) &&& (2 ^ C - 1) = 2 ^ C - 1)

def z137 (u T : ℕ) (data : z89) (G : ℕ) (NS : List ℕ) : Bool :=
  data.ok u T && decide (0 < data.low ∧ 0 < G ∧ data.low ≤ u ∧ 2 * data.low ≤ T) &&
    z104 (z61 data.seed) data.low G && z136 (z61 data.seed) data.low NS

def z144 (u s : ℕ) : ℕ := 2 * ((s / (2 * u - s) + 1) / 2) + 1

def z145 (u s q : ℕ) (c : z124) : Bool :=
  decide (q * c.G + 2 * c.C ≤ (s - u) + 1) && decide (u + 2 * c.C ≤ (q + 1) * (s - u) + 1)

noncomputable def z148 (B : ℕ)
    (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (s q tm : ℕ) (cc : Option z124) (fuel : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => false)
    (fun _ ih a u2 s2 =>
      decide (B ≤ u2 * tm) ||
        (child (fs ++ [(q, a)]) u2 s2 (q + 2) cc &&
          z126 (a + 1) fun a1 => z126 (u2 * q) fun u3 => z126 (s2 * q + s) fun s3 =>
            ih a1 u3 s3))
    fuel

noncomputable def z149 (B r1 : ℕ)
    (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (u s : ℕ) (cc : Option z124) (q : ℕ) : Bool :=
  z126 (z52 (q + 2) r1) fun tm =>
    z126 (u * q) fun u2 => z126 (s * (q + 1)) fun s2 =>
      match cc with
      | none => z148 B child fs s q tm none 70 1 u2 s2
      | some c =>
        bif z145 u s q c then z148 B child fs s q tm (some c) 70 1 u2 s2
        else z148 B child fs s q tm none 70 1 u2 s2

noncomputable def z150 (B r1 skip : ℕ)
    (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (u s : ℕ) (cc : Option z124) (stop fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => false)
    (fun _ ih q =>
      decide (stop ≤ q) ||
        (bif skip.testBit q then z126 (q + 2) ih
         else
           decide (B ≤ u * z52 q (r1 + 1)) ||
           decide (s * z30 q (r1 + 1) ≤ 2 * (u * z31 q (r1 + 1))) ||
           (z149 B r1 child fs u s cc q && z126 (q + 2) ih)))
    fuel

def z160 (B r1 : ℕ) (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool) : Prop :=
  ∀ (fs : z0) (u s P : ℕ) (cc : Option z124), z3 fs = u → z4 fs = s →
    1 < P → Odd P → (z21 fs → z125 u cc) → child fs u s P cc = true →
    z122 B fs P r1

theorem z161 (q : ℕ) : ∀ e, 1 ≤ e → q ^ e * (q + 1) ≤ z1 q e * q := by
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    have h : z1 q 1 = 1 + q := by simp [z1]
    rw [h, pow_one]
    nlinarith
  | succ e he ih =>
    have h : z1 q (e + 1) = z1 q e + q ^ (e + 1) := rfl
    rw [h, pow_succ]
    nlinarith [ih]

theorem z162 {u s q e : ℕ} (he : 1 ≤ e) (hqp : 0 < q)
    (hlt : s * z1 q e < 2 * (u * q ^ e)) : s * (q + 1) < 2 * u * q := by
  have h1 := z161 q e he
  have h2 : s * (q ^ e * (q + 1)) ≤ s * (z1 q e * q) := Nat.mul_le_mul_left _ h1
  have h3 : s * z1 q e * q < 2 * (u * q ^ e) * q := Nat.mul_lt_mul_of_pos_right hlt hqp
  have hpos : 0 < q ^ e := pow_pos hqp e
  by_contra hc
  have hc' : 2 * u * q ≤ s * (q + 1) := Nat.le_of_not_lt hc
  have h4 : 2 * u * q * q ^ e ≤ s * (q + 1) * q ^ e := Nat.mul_le_mul_right _ hc'
  nlinarith [h2, h3, h4]

theorem z163 {u s q : ℕ} (hdef : s < 2 * u) (hq : Odd q)
    (hlt : s * (q + 1) < 2 * u * q) : z144 u s ≤ q := by
  unfold z144
  obtain ⟨d, hd⟩ : ∃ d, 2 * u = s + d := ⟨2 * u - s, by omega⟩
  have hdpos : 0 < d := by omega
  rw [hd] at hlt
  have h1 : s < d * q := by nlinarith
  have h2 : s / d < q := Nat.div_lt_of_lt_mul h1
  rw [show 2 * u - s = d by omega]
  obtain ⟨m, hm⟩ := hq
  generalize s / d = k at h2 ⊢
  omega

theorem z164 {fs : z0} {q e : ℕ} {ys : z0}
    (hdef : z4 fs < 2 * z3 fs) (hq : Odd q) (hqp : 0 < q) (he : 0 < e)
    (hy : z8 (q + 2) ys) (hne : ys ≠ [])
    (hprim : z21 (fs ++ (q, e) :: ys))
    (hpr : ∀ d ∈ (z3 (fs ++ (q, e) :: ys)).properDivisors, d.Deficient) :
    z144 (z3 fs) (z4 fs) ≤ q := by
  have hsplit : fs ++ (q, e) :: ys = (fs ++ [(q, e)]) ++ ys := by simp
  rw [hsplit] at hprim hpr
  have hv : z21 (fs ++ [(q, e)]) := z38 hprim
  have hlarge := z42 hy hne
  have hpos : 0 < z3 (fs ++ [(q, e)]) := z25 hv.1
  have hmem : z3 (fs ++ [(q, e)]) ∈ (z3 ((fs ++ [(q, e)]) ++ ys)).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
    · rw [z23 (fs ++ [(q, e)]) ys]
      exact dvd_mul_right _ _
    · rw [z23 (fs ++ [(q, e)]) ys]
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hpos)
  have hd := (z27 hv).mp (hpr _ hmem)
  have h1 : z4 [(q, e)] = z1 q e := by simp [z4]
  have h2 : z3 [(q, e)] = q ^ e := by simp [z3]
  rw [z24 fs [(q, e)], z23 fs [(q, e)], h1, h2] at hd
  exact z163 hdef hq (z162 he hqp hd)

theorem z165 (u s : ℕ) : Odd (z144 u s) := ⟨(s / (2 * u - s) + 1) / 2, rfl⟩

theorem z166 {B : ℕ} {fs : z0} {P r : ℕ}
    (h : B ≤ z3 fs * z52 P r) : z122 B fs P r := by
  intro ys hfit hlen _ hlt _ _
  have h1 := z54 hfit
  rw [hlen] at h1
  rw [z23] at hlt
  exact absurd hlt (not_lt.mpr (h.trans (Nat.mul_le_mul_left _ h1)))

theorem z167 {B : ℕ} {fs : z0} {P r : ℕ} (hr : 0 < r)
    (h : 2 * z3 fs ≤ z4 fs) : z122 B fs P r := by
  intro ys hfit hlen hprim _ _ hpr
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hlen
    omega
  have hlarge := z42 hfit hne
  have hv : z21 fs := z38 hprim
  have hpos : 0 < z3 fs := z25 hv.1
  have hmem : z3 fs ∈ (z3 (fs ++ ys)).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
    · rw [z23]
      exact dvd_mul_right _ _
    · rw [z23]
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hpos)
  exact absurd ((z27 hv).mp (hpr _ hmem)) (not_lt.mpr h)

theorem z168 (fs : z0) (h : ∀ x ∈ fs, x.1.Prime) :
    List.Forall₂ z7.Fits (fs.map fun x => (⟨x.1, x.2, true⟩ : z7)) fs := by
  induction fs with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
    exact List.Forall₂.cons ⟨h x (by simp), rfl, le_rfl, fun _ => rfl⟩
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem z169 (fs : z0) :
    ((fs.map fun x => (⟨x.1, x.2, true⟩ : z7)).map z7.upperNum).prod = z4 fs := by
  induction fs with
  | nil => simp [z4]
  | cons x xs ih =>
    have h : z4 (x :: xs) = z1 x.1 x.2 * z4 xs := rfl
    rw [h, ← ih]
    simp [z7.upperNum]

theorem z170 (fs : z0) :
    ((fs.map fun x => (⟨x.1, x.2, true⟩ : z7)).map z7.upperDen).prod = z3 fs := by
  induction fs with
  | nil => simp [z3]
  | cons x xs ih =>
    have h : z3 (x :: xs) = x.1 ^ x.2 * z3 xs := rfl
    rw [h, ← ih]
    simp [z7.upperDen]

theorem z171 {B : ℕ} {fs : z0} {P r : ℕ} (hP : 1 < P)
    (h : z4 fs * z30 P r ≤ 2 * (z3 fs * z31 P r)) :
    z122 B fs P r := by
  intro ys hfit hlen hprim _ hab hpr
  have hcl := z37
    (b := ⟨fs.map fun x => (⟨x.1, x.2, true⟩ : z7), P, r⟩) (show 1 < P from hP)
    (by
      simp only [z29.upperNum, z29.upperDen, z169, z170]
      exact h)
  by_contra hnp
  exact hcl fs ys ⟨z168 fs (z38 hprim).1, hfit, hlen⟩ hprim
    ⟨hab, hnp⟩ hpr

theorem z172 {B : ℕ} {fs : z0} {P r : ℕ} (hr : 2 ≤ r)
    (hdef : z4 fs < 2 * z3 fs)
    (h : z122 B fs (max P (z144 (z3 fs) (z4 fs))) r) :
    z122 B fs P r := by
  intro ys hfit hlen hprim hlt hab hpr
  match ys, hfit, hlen, hprim, hlt, hab, hpr with
  | [], _, hlen, _, _, _, _ => simp at hlen; omega
  | [_], _, hlen, _, _, _, _ => simp at hlen; omega
  | (q, e) :: y2 :: ys2, hfit, hlen, hprim, hlt, hab, hpr =>
    obtain ⟨hpq, _, hprime, hodd, he, ht⟩ := hfit
    have hthr := z164 hdef hodd hprime.pos he ht (List.cons_ne_nil _ _) hprim hpr
    exact h ((q, e) :: y2 :: ys2) ⟨max_le hpq hthr, by omega, hprime, hodd, he, ht⟩ hlen
      hprim hlt hab hpr

theorem z173 {B : ℕ} {fs : z0} {P stop r : ℕ} (hr : 2 ≤ r)
    (hdef : z4 fs < 2 * z3 fs)
    (h : z123 B fs (max P (z144 (z3 fs) (z4 fs))) stop r) :
    z123 B fs P stop r := by
  intro q e ys hs hfit hlen hprim hlt hab hpr
  obtain ⟨hpq, h2, hprime, hodd, he, ht⟩ := hfit
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hlen
    omega
  have hthr := z164 hdef hodd hprime.pos he ht hne hprim hpr
  exact h q e ys hs ⟨max_le hpq hthr, h2, hprime, hodd, he, ht⟩ hlen hprim hlt hab hpr

theorem z174 {B : ℕ} {fs : z0} {P r : ℕ} (hr : 0 < r)
    (h : z123 B fs P B r) : z122 B fs P r := by
  intro ys hfit hlen hprim hlt hab hpr
  match ys, hfit, hlen, hprim, hlt, hab, hpr with
  | [], _, hlen, _, _, _, _ => simp at hlen; omega
  | (q, e) :: ys', hfit, hlen, hprim, hlt, hab, hpr =>
    have he : 0 < e := hfit.2.2.2.2.1
    have hfs : 0 < z3 fs := z25 (z38 hprim).1
    have hys' : 0 < z3 ys' :=
      z25 fun x hx =>
        hprim.1 x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have h1 : q ≤ q ^ e * z3 ys' :=
      le_trans (Nat.le_self_pow he.ne' q) (Nat.le_mul_of_pos_right _ hys')
    have h2 : q ^ e * z3 ys' ≤ z3 fs * (q ^ e * z3 ys') :=
      Nat.le_mul_of_pos_left _ hfs
    have hlt' : z3 fs * (q ^ e * z3 ys') < B := by
      rw [z23, z22] at hlt
      exact hlt
    exact h q e ys' ((h1.trans h2).trans_lt hlt') hfit hlen hprim hlt hab hpr

theorem z175 {B : ℕ} {fs : z0} {P stop r : ℕ}
    (h : z122 B fs P r) : z123 B fs P stop r := by
  intro q e ys _ hfit hlen hprim hlt hab hpr
  exact h ((q, e) :: ys) hfit hlen hprim hlt hab hpr

theorem z176 {B : ℕ} {fs : z0} {q stop r : ℕ} (hq : Odd q)
    (htake : q.Prime → ∀ e, 0 < e → z122 B (fs ++ [(q, e)]) (q + 2) r)
    (hrest : z123 B fs (q + 2) stop (r + 1)) :
    z123 B fs q stop (r + 1) := by
  intro q' e ys hs hfit hlen hprim hlt hab hpr
  rcases eq_or_lt_of_le hfit.1 with h | h
  · subst h
    obtain ⟨_, _, hprime, _, he, ht⟩ := hfit
    have hs' : (fs ++ [(q, e)]) ++ ys = fs ++ (q, e) :: ys := by simp
    have hlen' : ys.length = r := by simpa using hlen
    have key := htake hprime e he ys ht hlen' (by rw [hs']; exact hprim)
      (by rw [hs']; exact hlt) (by rw [hs']; exact hab) (by rw [hs']; exact hpr)
    rw [hs'] at key
    exact key
  · obtain ⟨a, ha⟩ := hq
    obtain ⟨b, hb⟩ := hfit.2.2.2.1
    have hle : q + 2 ≤ q' := by omega
    exact hrest q' e ys hs ⟨hle, hfit.2⟩ hlen hprim hlt hab hpr

theorem z177 {B : ℕ} {fs : z0} {q E P r : ℕ} (hq : 0 < q)
    (h : B ≤ z3 fs * q ^ E * z52 P r) :
    ∀ e, E ≤ e → z122 B (fs ++ [(q, e)]) P r := by
  intro e he ys hfit hlen _ hlt _ _
  have h1 := z54 hfit
  rw [hlen] at h1
  have h2 : q ^ E ≤ q ^ e := Nat.pow_le_pow_right hq he
  have h3 : z3 fs * q ^ E * z52 P r ≤ z3 fs * q ^ e * z3 ys :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h1
  have h4 : z3 [(q, e)] = q ^ e := by simp [z3]
  rw [z23, z23, h4] at hlt
  exact absurd hlt (not_lt.mpr (h.trans h3))

theorem z178 {B : ℕ} {fs : z0} {p E P stop r : ℕ} (hp : 0 < p)
    (h : B ≤ z3 fs * p ^ E * z52 P r) :
    ∀ e, E ≤ e → z123 B (fs ++ [(p, e)]) P stop r := by
  intro e he
  exact z175 (z177 hp h e he)

theorem z179 {Q : ℕ → Prop} {E : ℕ} (h0 : Q E) (h : ∀ e, E + 1 ≤ e → Q e) :
    ∀ e, E ≤ e → Q e := by
  intro e he
  rcases eq_or_lt_of_le he with rfl | hl
  · exact h0
  · exact h e hl

theorem z180 {p k i : ℕ} (h : (z129 p k).testBit i = true) : p ∣ i := by
  induction k generalizing i with
  | zero =>
    simp only [z129] at h
    have : i = 0 := by
      cases i with
      | zero => rfl
      | succ n => simp [Nat.testBit_succ] at h
    subst this
    exact dvd_zero p
  | succ k ih =>
    simp only [z129, z60, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · rw [Nat.testBit_shiftLeft] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hle, h2⟩ := h
      have h3 := ih h2
      have h4 : p ∣ p * 2 ^ k := Dvd.intro _ rfl
      have h5 : i = (i - p * 2 ^ k) + p * 2 ^ k := by omega
      rw [h5]
      exact Nat.dvd_add h3 h4

theorem z181 {lg j : ℕ} {acc : ℕ}
    (hacc : ∀ q, acc.testBit q = true → ∃ d, 2 ≤ d ∧ d ∣ q ∧ 2 * d ≤ q) :
    ∀ q, (z130 lg acc j).testBit q = true → ∃ d, 2 ≤ d ∧ d ∣ q ∧ 2 * d ≤ q := by
  intro q h
  simp only [z130, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hacc q h
  · rw [Nat.testBit_shiftLeft] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hle, h2⟩ := h
    rw [Nat.testBit_shiftRight] at h2
    have h3 := z180 h2
    refine ⟨2 * j + 3, by omega, ?_, by omega⟩
    have h5 : 2 * (2 * j + 3) + (q - 2 * (2 * j + 3)) = q := by omega
    rw [h5] at h3
    exact h3

theorem z182 (lg : ℕ) (l : List ℕ) :
    ∀ acc : ℕ, (∀ q, acc.testBit q = true → ∃ d, 2 ≤ d ∧ d ∣ q ∧ 2 * d ≤ q) →
    ∀ q, (l.foldl (z130 lg) acc).testBit q = true → ∃ d, 2 ≤ d ∧ d ∣ q ∧ 2 * d ≤ q := by
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons a t ih =>
    intro acc hacc
    exact ih _ (z181 hacc)

theorem z183 {lg q : ℕ} (h : (z131 lg).testBit q = true) : ¬ q.Prime := by
  have hinv := z182 lg (List.range (2 ^ (lg / 2) / 2)) 0
    (by intro q hq; simp at hq) q h
  obtain ⟨d, hd2, hdq, hdl⟩ := hinv
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdq with h1 | h1
  · omega
  · omega

theorem z184 (NS : List ℕ) (x : ℕ) (h : (z135 NS).testBit x = true) :
    x ∈ NS := by
  induction NS with
  | nil => simp [z135] at h
  | cons y ys ih =>
    simp only [z135, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem z185 {bits C : ℕ} {NS : List ℕ} (h : z136 bits C NS = true) :
    ∀ x, x < C → x ∉ NS → bits.testBit x = true := by
  intro x hx hxn
  simp only [z136, decide_eq_true_eq] at h
  have h1 := congrArg (fun m => Nat.testBit m x) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, hx,
    decide_true, Bool.and_true] at h1
  have hn : (z135 NS).testBit x = false := by
    by_contra hc
    exact hxn (z184 NS x (by simpa using hc))
  rw [hn, Bool.or_false] at h1
  exact h1

theorem z186 {fs : z0} (hv : z21 fs) {u T : ℕ}
    (hu : z3 fs = u) (hT : z4 fs - u = T) {data : z89} {G : ℕ}
    {NS : List ℕ} (h : z137 u T data G NS = true) : z92 u data.low G NS := by
  subst hu
  subst hT
  simp only [z137, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hok, hpos⟩, hd⟩, hns⟩ := h
  have h2 : z107 fs data G = true := by
    simp only [z107, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hok, hpos⟩, hd⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, _⟩ := z108 hv h2
  obtain ⟨hnodup, hsub⟩ := z89.seed_sound hok
  refine ⟨c1, c2, c3, c4, c5, c6, ?_⟩
  intro x hx hxn
  have hbit := z185 hns x hx hxn
  obtain ⟨t, ht, hs⟩ := z62 hnodup hbit
  exact ⟨t, ht.trans hsub, hs⟩

theorem z187 (q b : ℕ) : z3 [(q, b)] = q ^ b := by simp [z3]

theorem z188 (q b : ℕ) : z4 [(q, b)] = z1 q b := by
  simp [z4]

theorem z189 (q a : ℕ) : z1 q (a + 1) = z1 q a * q + 1 := by
  rw [z2, z2, Finset.sum_range_succ', Finset.sum_mul]
  simp [pow_succ]

theorem z190 (q : ℕ) : z1 q 1 = q + 1 := by
  show 1 + q ^ 1 = q + 1
  rw [pow_one]; omega

theorem z191 {fs : z0} {q e : ℕ} (hv : z21 (fs ++ [(q, e)])) :
    ∀ x ∈ fs, x.1 < q := by
  intro x hx
  exact (List.pairwise_append.mp hv.2).2.2 x hx (q, e) (by simp)

theorem z192 {fs : z0} {q e : ℕ} (hq : q.Prime)
    (hv : z21 (fs ++ [(q, e)])) : ¬ q ∣ z3 fs := by
  have hfs := z38 hv
  have hcop : q.Coprime (z3 fs) :=
    z87 hq hfs.1 (fun x hx => (z191 hv x hx).ne')
  intro hd
  exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop hd)

theorem z193 {B r1 : ℕ}
    {child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool}
    (hchild : z160 B r1 child) {fs : z0} {u s q : ℕ} {cc2 : Option z124}
    (hu : z3 fs = u) (hs : z4 fs = s) (hq : q.Prime) (hodd : Odd q)
    (hcc : ∀ e, z21 (fs ++ [(q, e)]) → z125 (u * q ^ e) cc2) :
    ∀ (fuel a u2 s2 : ℕ), 0 < a → u2 = u * q ^ a → s2 = s * z1 q a →
      z148 B child fs s q (z52 (q + 2) r1) cc2 fuel a u2 s2 = true →
      ∀ e, a ≤ e → z122 B (fs ++ [(q, e)]) (q + 2) r1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro a u2 s2 _ _ _ h
    change false = true at h
    exact absurd h (by decide)
  | succ fuel ih =>
    intro a u2 s2 ha hu2 hs2 h
    have h' : (decide (B ≤ u2 * z52 (q + 2) r1) ||
        (child (fs ++ [(q, a)]) u2 s2 (q + 2) cc2 &&
          z126 (a + 1) fun a1 => z126 (u2 * q) fun u3 => z126 (s2 * q + s) fun s3 =>
            z148 B child fs s q (z52 (q + 2) r1) cc2 fuel a1 u3 s3)) = true := h
    simp only [z127, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
    rcases h' with hB | ⟨hc, hrec⟩
    · apply z177 hq.pos
      rw [hu, ← hu2]
      exact hB
    · apply z179 (Q := fun e => z122 B (fs ++ [(q, e)]) (q + 2) r1)
      · have hq1 := hq.pos
        refine hchild (fs ++ [(q, a)]) u2 s2 (q + 2) cc2 ?_ ?_ (by omega)
          (hodd.add_even even_two) ?_ hc
        · rw [z23, hu, z187, hu2]
        · rw [z24, hs, z188, hs2]
        · intro hv
          rw [hu2]
          exact hcc a hv
      · intro e he
        refine ih (a + 1) (u2 * q) (s2 * q + s) (by omega) ?_ ?_ hrec e he
        · rw [hu2, pow_succ]; ring
        · rw [hs2, z189]; ring

theorem z194 {B r1 : ℕ} {child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool}
    (hchild : z160 B r1 child) {fs : z0} {u s q : ℕ} {cc : Option z124}
    (hu : z3 fs = u) (hs : z4 fs = s) (hq : q.Prime) (hodd : Odd q)
    (hcc : z21 fs → z125 u cc)
    (h : z149 B r1 child fs u s cc q = true) :
    ∀ e, 0 < e → z122 B (fs ++ [(q, e)]) (q + 2) r1 := by
  have h1 : u * q = u * q ^ 1 := by rw [pow_one]
  have h2 : s * (q + 1) = s * z1 q 1 := by rw [z190]
  have hnone : ∀ h0 : z148 B child fs s q (z52 (q + 2) r1) none 70 1 (u * q)
      (s * (q + 1)) = true, ∀ e, 0 < e → z122 B (fs ++ [(q, e)]) (q + 2) r1 := by
    intro h0
    exact z193 (cc2 := none) hchild hu hs hq hodd (fun e _ => trivial) 70 1 (u * q) (s * (q + 1))
      one_pos h1 h2 h0
  cases cc with
  | none =>
    simp only [z149, z127] at h
    exact hnone h
  | some c =>
    simp only [z149, z127] at h
    cases hl : z145 u s q c
    · rw [hl] at h
      simp only [cond_false] at h
      exact hnone h
    · rw [hl] at h
      simp only [cond_true] at h
      refine z193 hchild hu hs hq hodd ?_ 70 1 (u * q) (s * (q + 1))
        one_pos h1 h2 h
      intro e hv
      have hvfs := z38 hv
      have hinv : z92 u c.C c.G c.NS := hcc hvfs
      simp only [z145, Bool.and_eq_true, decide_eq_true_eq] at hl
      have hps : ∑ d ∈ u.properDivisors, d = s - u := by
        rw [← hu, ← hs]; exact z91 hvfs
      have hqu : ¬ q ∣ u := by rw [← hu]; exact z192 hq hv
      exact z92.lift hinv hq hqu (by rw [hps]; exact hl.1) (by rw [hps]; exact hl.2) e

theorem z195 (B r1 skip : ℕ)
    (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (u s : ℕ) (cc : Option z124) (stop n q : ℕ) :
    z150 B r1 skip child fs u s cc stop (n + 1) q =
      (decide (stop ≤ q) ||
        (bif skip.testBit q then z150 B r1 skip child fs u s cc stop n (q + 2)
         else
           decide (B ≤ u * z52 q (r1 + 1)) ||
           decide (s * z30 q (r1 + 1) ≤ 2 * (u * z31 q (r1 + 1))) ||
           (z149 B r1 child fs u s cc q &&
             z150 B r1 skip child fs u s cc stop n (q + 2)))) := by
  first
    | (simp only [z150, Nat.rec_add_one, z127]; done)
    | (unfold z150; simp only [z127]; done)
    | (unfold z150; simp only [z127])
    | rfl

theorem z196 {a b : ℕ} (ha : Odd a) (hb : Odd b) : Odd (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem z197 {B r1 skip : ℕ}
    {child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool}
    (hchild : z160 B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime)
    {fs : z0} {u s : ℕ} {cc : Option z124} {stop fuel q0 : ℕ}
    (hu : z3 fs = u) (hs : z4 fs = s) (hodd : Odd q0) (hq0 : 1 < q0)
    (hcc : z21 fs → z125 u cc)
    (h : z150 B r1 skip child fs u s cc stop fuel q0 = true) :
    z123 B fs q0 stop (r1 + 1) := by
  subst hu hs
  induction fuel generalizing q0 with
  | zero => exact absurd h (by simp [z150])
  | succ n ih =>
    rw [z195] at h
    by_cases hstop : stop ≤ q0
    · intro q e ys hq hfit hlen hpc hlt hab hprim
      obtain ⟨hpq, -⟩ := hfit
      omega
    · have hodd2 : Odd (q0 + 2) := hodd.add_even even_two
      cases hsk : skip.testBit q0
      · rw [hsk] at h
        simp only [cond_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | (h | h) | ⟨h1, h2⟩
        · exact absurd h hstop
        · exact z175 (z166 h)
        · exact z175 (z171 hq0 h)
        · exact z176 hodd
            (fun hprime => z194 hchild rfl rfl hprime hodd hcc h1)
            (ih hodd2 (by omega) h2)
      · rw [hsk] at h
        simp only [cond_true, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · exact absurd h hstop
        · exact z176 hodd (fun hp => absurd hp (hskip q0 hsk))
            (ih hodd2 (by omega) h)

theorem z198 {l : List (ℕ × ℕ)} {q e : ℕ}
    (hp : l.Pairwise (fun x y => x.1 < y.1)) (hge : ∀ x ∈ l, q ≤ x.1)
    (hm : (q, e) ∈ l) : ∃ t, l = (q, e) :: t ∧ ∀ x ∈ t, q < x.1 := by
  cases l with
  | nil => simp at hm
  | cons x t =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hm with h | h
    · subst h
      exact ⟨t, rfl, fun y hy => hp.1 y hy⟩
    · have h1 : x.1 < q := hp.1 _ h
      have h2 : q ≤ x.1 := hge x (by simp)
      omega

theorem z199 {n : ℕ} (ho : Odd n) :
    ∀ (l : List (ℕ × ℕ)) (p : ℕ), l.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ l, x ∈ z43 n) → (∀ x ∈ l, p ≤ x.1) → z8 p l
  | [], _, _, _, _ => trivial
  | (q, e) :: t, p, hp, hm, hge => by
    have hq : (q, e) ∈ z43 n := hm _ (by simp)
    have hpr := z47 hq
    have hpq : q.Prime := hpr.1
    have hod : Odd q := z48 ho hq
    rw [List.pairwise_cons] at hp
    obtain ⟨k, hk⟩ := hod
    have h2 := hpq.two_le
    refine ⟨hge (q, e) (by simp), by omega, hpq, ⟨k, hk⟩, hpr.2, ?_⟩
    refine z199 ho t (q + 2) hp.2 (fun x hx => hm x (List.mem_cons_of_mem _ hx)) ?_
    intro x hx
    have h3 : q < x.1 := hp.1 x hx
    have h4 : Odd x.1 := z48 ho (hm x (List.mem_cons_of_mem _ hx))
    obtain ⟨j, hj⟩ := h4
    omega

noncomputable def z200 {α : Type} (v : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun p _ => k p) (Nat.succ v)

noncomputable def z201 {α : Type} (l : List ℕ) (k : List ℕ → α) : α :=
  List.rec (motive := fun _ => (List ℕ → α) → α) (fun k => k [])
    (fun x _ ih k => z200 x fun x1 => ih fun r => k (x1 :: r)) l k

def z202 (m x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m x) 1) 1

noncomputable def z203 (B u d P M bound : ℕ) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => false)
    (fun _ ih x qx =>
      bif Nat.ble bound x then true
      else bif (z202 M x && (Nat.ble P qx && Nat.ble (Nat.succ (Nat.mul u qx)) B)) then false
      else z200 (Nat.add x d) fun x1 => z200 (Nat.sub qx 1) fun q1 => ih x1 q1)
    fuel

noncomputable def z204 (B u s qz M bound : ℕ) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => false)
    (fun _ ih pw sig =>
      z200 (Nat.mul u pw) fun n =>
        bif Nat.ble B n then true
        else z200 (Nat.sub (Nat.mul s sig) (Nat.mul 2 n)) fun e =>
          bif (Nat.ble (Nat.succ e) bound && z202 M e) then false
          else z200 (Nat.mul pw qz) fun pw1 => z200 (Nat.add sig pw1) fun sig1 => ih pw1 sig1)
    fuel

noncomputable def z205 (B u s P C G M bound : ℕ) : Bool :=
  z200 (Nat.mul 2 u) fun u2 =>
  bif Nat.ble u2 s then false
  else
    z200 (Nat.sub u2 s) fun d =>
    z200 (Nat.sub s u) fun T =>
    z200 (Nat.div s d) fun k =>
    z200 (Nat.sub s (Nat.mul k d)) fun rho =>
    z200 (Nat.div (Nat.sub u2 1) d) fun qa =>
    z200 (Nat.div (Nat.sub B 1) u) fun qb =>
    z200 (Nat.mul 2 C) fun c2 =>
    Nat.ble (Nat.add (Nat.mul (bif Nat.ble qa qb then qa else qb) G) c2) (Nat.succ T) &&
    (Nat.ble (Nat.add u c2) (Nat.succ (Nat.mul (Nat.succ P) T)) &&
    (z203 B u d P M bound (Nat.succ bound) rho k &&
    (Nat.beq rho 0 || (Nat.ble (Nat.add k 2) P ||
      (z200 (Nat.succ k) fun qz => z200 (Nat.mul qz qz) fun pw =>
        z204 B u s qz M bound 80 pw (Nat.succ (Nat.add qz pw)))))))

noncomputable def z206 (B u s P C G : ℕ) (NS : List ℕ) : Bool :=
  z200 (z135 NS) fun M => z205 B u s P C G M (Nat.succ (Nat.log2 M))

noncomputable def z207 (B C2 G : ℕ) (rem : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => true)
    (fun n ih base Tl P =>
      Nat.ble B (Nat.mul base
          (Nat.pow (Nat.succ (Nat.div (Nat.sub (Nat.succ Tl) C2) G)) (Nat.succ n))) &&
        (z200 (Nat.mul base P) fun b1 => z200 (Nat.mul Tl P) fun t1 => z200 (Nat.add P 2) fun p1 =>
          ih b1 t1 p1))
    rem

noncomputable def z208 (A : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ a0 _ _ => a0)
    (fun _ ih r0 r1 a0 a1 sg =>
      bif Nat.beq r1 0 then (bif Nat.beq sg 0 then a0 else Nat.sub A a0)
      else z200 (Nat.mod r0 r1) fun r2 =>
        z200 (Nat.add a0 (Nat.mul (Nat.div r0 r1) a1)) fun a2 =>
          z200 (Nat.sub 1 sg) fun sg1 => ih r1 r2 a1 a2 sg1)
    fuel

noncomputable def z209 (B u s : ℕ) (NS : List ℕ) : Bool :=
  z200 (Nat.mul 2 u) fun u2 =>
  z200 (Nat.gcd u2 s) fun g =>
  bif List.rec (motive := fun _ => Bool) true
      (fun x _ ih => bif Nat.beq (Nat.mod x g) 0 then false else ih) NS then true
  else
    z200 (Nat.div s g) fun A =>
    z200 (Nat.div u2 g) fun D =>
    z200 (z208 A 200 A (Nat.mod D A) 0 1 1) fun inv =>
      Nat.beq (Nat.mod (Nat.mul D inv) A) (Nat.mod 1 A) &&
        List.rec (motive := fun _ => Bool) true
          (fun x _ ih =>
            bif Nat.beq (Nat.mod x g) 0 then
              (Nat.ble B (Nat.mul u
                (Nat.mod (Nat.mul (Nat.sub A (Nat.mod (Nat.div x g) A)) inv) A)) && ih)
            else ih) NS

noncomputable def z210 (B u s P r C G : ℕ) (NS : List ℕ) : Bool :=
  z200 (Nat.sub s u) fun T =>
  z200 (Nat.mul 2 C) fun c2 =>
  Nat.ble (Nat.add u c2) (Nat.succ (Nat.mul (Nat.succ P) T)) &&
    (z207 B c2 G r u T P && z209 B u s NS)

noncomputable def z211 (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x

noncomputable def z212 (u : ℕ) (fin : ℕ → Bool) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) fin
    (fun d _ ih lo =>
      z211 (Nat.ble lo d) (z211 (Nat.beq (Nat.mod u d) 0)
        (z211 (Nat.ble (Nat.succ d) u) (ih (Nat.succ d))))) l

noncomputable def z213 (C T : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool)
    (fun hi => z211 (Nat.ble C hi) (z211 (Nat.ble hi T) (Nat.ble (Nat.div T 2) hi)))
    (fun w _ ih b => z211 (Nat.ble (Nat.add C w) (Nat.succ b)) (ih (Nat.add b w))) l

noncomputable def z214 : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add d ih)

noncomputable def z215 : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun w _ ih => Nat.lor ih (Nat.shiftLeft ih w))

noncomputable def z216 (u T : ℕ) (seed growth : List ℕ) (C hi G : ℕ) (NS : List ℕ) : Bool :=
  z211 (z212 u (z212 u (fun _ => true) growth) seed 0)
  (z200 (z215 seed) fun bits =>
    z200 (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ hi) C)) 1) fun mask =>
    z211 (Nat.beq (Nat.land (Nat.shiftRight bits C) mask) mask)
    (z211 (z213 C T growth hi)
    (z211 (Nat.ble 1 C) (z211 (Nat.ble 1 G) (z211 (Nat.ble C u) (z211 (Nat.ble (Nat.mul 2 C) T)
    (z211 (z104 bits C G) (z136 bits C NS))))))))

noncomputable def z217 (p : ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun y _ ih => Nat.mul p y :: ih)

noncomputable def z218 (p : ℕ) : List ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ)
    (fun ys => z217 p ys)
    (fun x xs ihx =>
      List.rec (motive := fun _ => List ℕ)
        (x :: xs)
        (fun y ys1 ihy =>
          Bool.rec (motive := fun _ => List ℕ)
            (Nat.mul p y :: ihy)
            (x :: ihx (y :: ys1))
            (Nat.ble x (Nat.mul p y))))

noncomputable def z219 (p : ℕ) (R : List ℕ) (e : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
    (fun _ acc => acc)
    (fun _ ih pw acc => ih (Nat.mul pw p) (z218 pw acc R))
    e

noncomputable def z220 (fs : z0) : List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
    (fun pe _ ih acc => ih (z219 pe.1 acc pe.2 pe.1 acc)) fs [1]

noncomputable def z221 {α : Type} (u : ℕ) (l : List ℕ) : ℕ → (List ℕ → List ℕ → α) → α :=
  List.rec (motive := fun _ => ℕ → (List ℕ → List ℕ → α) → α)
    (fun _ k => k [] [])
    (fun d t ih room k =>
      Bool.rec (motive := fun _ => α) (k [] (d :: t))
        (ih (Nat.sub room d) fun sd rest => k (d :: sd) rest)
        (z211 (Nat.ble d room) (Nat.ble (Nat.succ d) u))) l

noncomputable def z222 (u C target : ℕ) (l : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ)
    (fun _ => [])
    (fun d _ ih hi =>
      Bool.rec (motive := fun _ => List ℕ) [] (d :: ih (Nat.add hi d))
        (z211 (Nat.ble (Nat.succ hi) target)
          (z211 (Nat.ble (Nat.add C d) (Nat.succ hi)) (Nat.ble (Nat.succ d) u)))) l

noncomputable def z223 (m : ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun r => r)
    (fun j ih r =>
      ih (Bool.rec (motive := fun _ => ℕ) (Nat.add r (Nat.pow 2 j)) r
        (Nat.beq (Nat.shiftRight m (Nat.add r (Nat.pow 2 j))) 0)))
    n

noncomputable def z224 (bits W : ℕ) : ℕ :=
  z200 (Nat.sub (Nat.pow 2 (Nat.succ (Nat.div W 2))) 1) fun mask =>
  z200 (Nat.xor mask (Nat.land mask bits)) fun missing =>
  Bool.rec (motive := fun _ => ℕ) (Nat.succ (z223 missing 14 0)) 0 (Nat.beq missing 0)

noncomputable def z225 (bits C : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun G _ => G)
    (fun _ ih G fold =>
      Bool.rec (motive := fun _ => ℕ)
        (ih (Nat.succ G) (Nat.lor fold (Nat.shiftRight bits G)))
        G
        (Nat.beq (Nat.land fold (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ C) G)) 1))
          (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ C) G)) 1)))
    fuel

noncomputable def z226 (m : ℕ) (n : ℕ) : List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ)
    (fun acc => acc)
    (fun x ih acc => ih (Bool.rec (motive := fun _ => List ℕ) acc (x :: acc) (z202 m x)))
    n

noncomputable def z227 {α : Type} (K : ℕ) (fs : z0) (u T : ℕ)
    (k : List ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → α) : α :=
  z221 u (z220 fs) K fun seed rest =>
  z200 (z214 seed) fun W =>
  z200 (z215 seed) fun bits =>
  z200 (z224 bits W) fun C =>
  z200 (Nat.sub W C) fun hi =>
  k seed (z222 u C (Nat.div T 2) rest hi) C hi (z225 bits C 64 1 bits)
    (z226 (Nat.xor (Nat.sub (Nat.pow 2 C) 1) (Nat.land (Nat.sub (Nat.pow 2 C) 1) bits)) C [])

noncomputable def z228 (K : ℕ) (fs : z0) (u s : ℕ) : Option z124 :=
  z200 (Nat.sub s u) fun T =>
  z227 K fs u T fun seed growth C hi G NS =>
    bif z216 u T seed growth C hi G NS then
      z200 G fun G1 => z201 NS fun NS1 => some ⟨C, G1, NS1⟩
    else none

noncomputable def z229 (B u s P : ℕ) (c : z124) : Bool :=
  z206 B u s P c.C c.G c.NS || z210 B u s P 1 c.C c.G c.NS

noncomputable def z230 (B K : ℕ) (fs : z0) (u s P : ℕ) (cc : Option z124) : Bool :=
  Nat.ble (Nat.mul 2 u) s ||
    (Nat.ble (Nat.mul s P) (Nat.mul 2 (Nat.mul u (Nat.sub P 1))) ||
      (match cc with
       | some c => z229 B u s P c
       | none =>
         match z228 K fs u s with
         | some c => z229 B u s P c
         | none => false))

noncomputable def z231 {α : Type} (r : ℕ) : ℕ → (ℕ → ℕ → α) → α :=
  Nat.rec (motive := fun _ => ℕ → (ℕ → ℕ → α) → α)
    (fun _ k => k 1 1)
    (fun _ ih p k => ih (Nat.add p 2) fun tm td =>
      z200 (Nat.mul p tm) fun tm1 => z200 (Nat.mul (Nat.sub p 1) td) fun td1 => k tm1 td1)
    r

noncomputable def z232 (B : ℕ) (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (s q q2 tm : ℕ) (cc : Option z124) (fuel : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => false)
    (fun _ ih a u2 s2 =>
      Nat.ble B (Nat.mul u2 tm) ||
        (child (fs ++ [(q, a)]) u2 s2 q2 cc &&
          (z200 (Nat.mul u2 q) fun u3 => z200 (Nat.add (Nat.mul s2 q) s) fun s3 =>
            ih (Nat.succ a) u3 s3)))
    fuel

noncomputable def z233 (B : ℕ) (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (u s T : ℕ) (cc : Option z124) (q q2 tm : ℕ) : Bool :=
  z200 (Nat.mul u q) fun u2 => z200 (Nat.mul s (Nat.succ q)) fun s2 =>
    match cc with
    | none => z232 B child fs s q q2 tm none 70 1 u2 s2
    | some c =>
      bif Nat.ble (Nat.add (Nat.mul q c.G) (Nat.mul 2 c.C)) (Nat.succ T) &&
          Nat.ble (Nat.add u (Nat.mul 2 c.C)) (Nat.succ (Nat.mul (Nat.succ q) T)) then
        z232 B child fs s q q2 tm (some c) 70 1 u2 s2
      else z232 B child fs s q q2 tm none 70 1 u2 s2

noncomputable def z234 (B r1 skip : ℕ)
    (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (u s T : ℕ) (cc : Option z124) (stop fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => false)
    (fun _ ih q =>
      Nat.ble stop q ||
        (z200 (Nat.add q 2) fun q2 =>
          bif z202 skip q then ih q2
          else z231 r1 q2 fun tm td =>
            Nat.ble B (Nat.mul u (Nat.mul q tm)) ||
            (Nat.ble (Nat.mul s (Nat.mul q tm))
                (Nat.mul 2 (Nat.mul u (Nat.mul (Nat.sub q 1) td))) ||
            (z233 B child fs u s T cc q q2 tm && ih q2))))
    fuel

noncomputable def z235 (u2 s : ℕ) : ℕ :=
  Nat.succ (Nat.mul 2 (Nat.div (Nat.succ (Nat.div s (Nat.sub u2 s))) 2))

noncomputable def z236 (B r1 skip : ℕ)
    (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (u s T P1 : ℕ) (c : z124) : Bool :=
  z210 B u s P1 (Nat.succ r1) c.C c.G c.NS ||
    z234 B r1 skip child fs u s T (some c) B 4000000 P1

noncomputable def z237 (B K r1 skip : ℕ)
    (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (u s P : ℕ) (cc : Option z124) : Bool :=
  z200 (Nat.mul 2 u) fun u2 =>
  Nat.ble u2 s ||
    (z200 (Nat.sub s u) fun T =>
     z200 (z235 u2 s) fun t =>
     z200 (bif Nat.ble P t then t else P) fun P1 =>
      z231 (Nat.succ r1) P1 fun tm td =>
        Nat.ble B (Nat.mul u tm) ||
        (Nat.ble (Nat.mul s tm) (Nat.mul u2 td) ||
        (match cc with
         | some c => z236 B r1 skip child fs u s T P1 c
         | none =>
           match z228 K fs u s with
           | some c => z236 B r1 skip child fs u s T P1 c
           | none => z234 B r1 skip child fs u s T none B 4000000 P1)))

noncomputable def z238 (B K : ℕ) := z230 B K

noncomputable def z239 (B K skip : ℕ) := z237 B K 1 skip (z238 B K)

noncomputable def z240 (B K skip : ℕ) := z237 B K 2 skip (z239 B K skip)

noncomputable def z241 (B K skip : ℕ) := z237 B K 3 skip (z240 B K skip)

noncomputable def z242 (B K skip : ℕ) := z237 B K 4 skip (z241 B K skip)

noncomputable def z243 (B K r1 skip : ℕ)
    (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (u s q0 stop : ℕ) : Bool :=
  z200 (Nat.mul 2 u) fun u2 =>
  Nat.ble (Nat.succ s) u2 && (Nat.beq (Nat.mod q0 2) 1 && (Nat.ble 2 q0 &&
    (z200 (Nat.sub s u) fun T =>
     z200 (z235 u2 s) fun t =>
     z200 (bif Nat.ble q0 t then t else q0) fun P1 =>
      match z228 K fs u s with
      | some c => z234 B r1 skip child fs u s T (some c) stop 4000000 P1
      | none => z234 B r1 skip child fs u s T none stop 4000000 P1)))

noncomputable def z244 (B K skip r : ℕ) (fs : z0) (q0 stop : ℕ) : Bool :=
  z200 (z3 fs) fun u => z200 (z4 fs) fun s =>
    match r with
    | 2 => z243 B K 1 skip (z238 B K) fs u s q0 stop
    | 3 => z243 B K 2 skip (z239 B K skip) fs u s q0 stop
    | 4 => z243 B K 3 skip (z240 B K skip) fs u s q0 stop
    | 5 => z243 B K 4 skip (z241 B K skip) fs u s q0 stop
    | 6 => z243 B K 5 skip (z242 B K skip) fs u s q0 stop
    | _ => false

noncomputable def z245 (B K lg : ℕ) (l : List (ℕ × z0 × ℕ × ℕ)) : Bool :=
  z200 (z131 lg) fun skip =>
    List.rec (motive := fun _ => Bool) true
      (fun b _ ih => z244 B K skip b.1 b.2.1 b.2.2.1 b.2.2.2 && ih) l

def z246 (B : ℕ) : List (ℕ × z0 × ℕ × ℕ) → Prop
  | [] => True
  | b :: l => z123 B b.2.1 b.2.2.1 b.2.2.2 b.1 ∧ z246 B l

theorem z247 {α : Type} (v : ℕ) (k : ℕ → α) : z200 v k = k v := by
  cases v <;> rfl

theorem z248 {α : Type} (l : List ℕ) (k : List ℕ → α) : z201 l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    show z200 x (fun x1 => z201 xs fun r => k (x1 :: r)) = k (x :: xs)
    rw [z247]
    exact ih (fun r => k (x :: r))

theorem z249 (m x : ℕ) : z202 m x = m.testBit x := by
  unfold z202
  show Nat.beq ((m >>> x) &&& 1) 1 = (1 &&& (m >>> x) != 0)
  rw [Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m >>> x) with h | h <;> simp [h] <;> rfl

theorem z250 {NS : List ℕ} {x : ℕ} (h : x ∈ NS) :
    (z135 NS).testBit x = true := by
  induction NS with
  | nil => simp at h
  | cons y ys ih =>
    simp only [z135, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    rcases List.mem_cons.mp h with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (ih h1)

theorem z251 {m x : ℕ} (h : m.testBit x = true) :
    x < Nat.succ (Nat.log2 m) := by
  have h1 := Nat.ge_two_pow_of_testBit h
  have hpos : 0 < 2 ^ x := by positivity
  have hm : m ≠ 0 := by omega
  have h2 := (Nat.le_log2 hm).mpr h1
  show x < Nat.log2 m + 1
  omega

theorem z252 (B u d P M bd n x qx : ℕ) :
    z203 B u d P M bd (n + 1) x qx =
      (bif Nat.ble bd x then true
       else bif (z202 M x && (Nat.ble P qx && Nat.ble (Nat.succ (Nat.mul u qx)) B)) then false
       else z203 B u d P M bd n (Nat.add x d) (Nat.sub qx 1)) := by
  have h : z203 B u d P M bd (n + 1) x qx =
      (bif Nat.ble bd x then true
       else bif (z202 M x && (Nat.ble P qx && Nat.ble (Nat.succ (Nat.mul u qx)) B)) then false
       else z200 (Nat.add x d) fun x1 => z200 (Nat.sub qx 1) fun q1 =>
         z203 B u d P M bd n x1 q1) := rfl
  rw [h]
  simp only [z247]

theorem z253 (B u d P M bd : ℕ) : ∀ (fuel x qx : ℕ),
    z203 B u d P M bd fuel x qx = true → ∀ j : ℕ, x + j * d < bd →
    M.testBit (x + j * d) = true → P ≤ qx - j → u * (qx - j) < B → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro x qx h
    change false = true at h
    exact Bool.noConfusion h
  | succ n ih =>
    intro x qx h j hj hbit hP hB
    rw [z252] at h
    have hnb : Nat.ble bd x = false := by
      cases hb : Nat.ble bd x
      · rfl
      · have := Nat.le_of_ble_eq_true hb
        omega
    rw [hnb, cond_false] at h
    cases hc : (z202 M x && (Nat.ble P qx && Nat.ble (Nat.succ (Nat.mul u qx)) B))
    · rw [hc, cond_false] at h
      rcases j with _ | j
      · exfalso
        simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hbit hP hB
        have hall : (z202 M x && (Nat.ble P qx && Nat.ble (Nat.succ (Nat.mul u qx)) B)) = true := by
          simp only [Bool.and_eq_true]
          exact ⟨(z249 M x).trans hbit, Nat.ble_eq_true_of_le hP, Nat.ble_eq_true_of_le hB⟩
        rw [hc] at hall
        exact Bool.noConfusion hall
      · have e1 : x + d + j * d = x + (j + 1) * d := by ring
        have e2 : qx - 1 - j = qx - (j + 1) := by omega
        refine ih (x + d) (qx - 1) h j ?_ ?_ ?_ ?_
        · rw [e1]; exact hj
        · rw [e1]; exact hbit
        · rw [e2]; exact hP
        · rw [e2]; exact hB
    · rw [hc, cond_true] at h
      exact Bool.noConfusion h

theorem z254 {B u s P M bound d k rho : ℕ} {NS : List ℕ}
    (hd0 : 0 < d) (hd : 2 * u - s = d) (hrho : rho < d) (hsk : d * k + rho = s)
    (hNS : ∀ x ∈ NS, x < bound ∧ M.testBit x = true)
    (hH : z203 B u d P M bound (bound + 1) rho k = true) :
    z113 B u s P NS = true := by
  unfold z113
  rw [hd]
  simp only [List.all_eq_true]
  intro y hy
  cases hh : (decide (y ≤ s) && decide (d ∣ s - y) && decide (P ≤ (s - y) / d) &&
      decide (u * ((s - y) / d) < B))
  · rfl
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, he⟩ := hh
    obtain ⟨m0, hm0⟩ := hb
    have hm : (s - y) / d = m0 := by
      rw [hm0]
      exact Nat.mul_div_cancel_left m0 hd0
    rw [hm] at hc he
    have hmk : m0 ≤ k := by
      by_contra hlt
      have hge : k + 1 ≤ m0 := by omega
      have h3 := Nat.mul_le_mul_left d hge
      rw [Nat.mul_add, Nat.mul_one] at h3
      omega
    obtain ⟨t, ht⟩ : ∃ t, k = m0 + t := ⟨k - m0, by omega⟩
    have hy' : y = rho + t * d := by
      have e1 : d * k = d * m0 + d * t := by rw [ht, Nat.mul_add]
      have e2 : d * t = t * d := Nat.mul_comm d t
      omega
    obtain ⟨hylt, hbit⟩ := hNS y hy
    have hkt : k - t = m0 := by omega
    refine z253 B u d P M bound (bound + 1) rho k hH t ?_ ?_ ?_ ?_
    · rw [← hy']; exact hylt
    · rw [← hy']; exact hbit
    · rw [hkt]; exact hc
    · rw [hkt]; exact he

theorem z255 (B u s qz M bound n pw sig : ℕ) :
    z204 B u s qz M bound (n + 1) pw sig =
      (bif Nat.ble B (Nat.mul u pw) then true
       else bif (Nat.ble (Nat.succ (Nat.sub (Nat.mul s sig) (Nat.mul 2 (Nat.mul u pw)))) bound
          && z202 M (Nat.sub (Nat.mul s sig) (Nat.mul 2 (Nat.mul u pw)))) then false
       else z204 B u s qz M bound n (Nat.mul pw qz) (Nat.add sig (Nat.mul pw qz))) := by
  have h : z204 B u s qz M bound (n + 1) pw sig =
      (z200 (Nat.mul u pw) fun nn =>
        bif Nat.ble B nn then true
        else z200 (Nat.sub (Nat.mul s sig) (Nat.mul 2 nn)) fun e =>
          bif (Nat.ble (Nat.succ e) bound && z202 M e) then false
          else z200 (Nat.mul pw qz) fun pw1 => z200 (Nat.add sig pw1) fun sig1 =>
            z204 B u s qz M bound n pw1 sig1) := rfl
  rw [h]
  simp only [z247]

theorem z256 {B u s qz M bound : ℕ} {NS : List ℕ}
    (hNS : ∀ x ∈ NS, x < bound ∧ M.testBit x = true) :
    ∀ (fuel b : ℕ), z204 B u s qz M bound fuel (qz ^ b) (z1 qz b) = true →
      z114 B u s qz NS fuel b = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro b h
    change false = true at h
    exact Bool.noConfusion h
  | succ n ih =>
    intro b h
    rw [z255] at h
    simp only [z114]
    by_cases hB : B ≤ u * qz ^ b
    · rw [if_pos hB]
    · rw [if_neg hB]
      have hnb : Nat.ble B (Nat.mul u (qz ^ b)) = false := by
        cases hb : Nat.ble B (Nat.mul u (qz ^ b))
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hb) hB
      rw [hnb, cond_false] at h
      cases hc : (Nat.ble (Nat.succ (Nat.sub (Nat.mul s (z1 qz b))
          (Nat.mul 2 (Nat.mul u (qz ^ b))))) bound
          && z202 M (Nat.sub (Nat.mul s (z1 qz b)) (Nat.mul 2 (Nat.mul u (qz ^ b)))))
      · rw [hc, cond_false] at h
        have h2 : z114 B u s qz NS n (b + 1) = true := by
          apply ih (b + 1)
          have e1 : qz ^ (b + 1) = qz ^ b * qz := pow_succ qz b
          have e2 : z1 qz (b + 1) = z1 qz b + qz ^ b * qz := by
            rw [← e1]
            first | rfl | simp [z1]
          rw [e1, e2]
          exact h
        have hn : ¬ (s * z1 qz b - 2 * (u * qz ^ b)) ∈ NS := by
          intro hm
          obtain ⟨hlt, hbit⟩ := hNS _ hm
          have hall : (Nat.ble (Nat.succ (Nat.sub (Nat.mul s (z1 qz b))
              (Nat.mul 2 (Nat.mul u (qz ^ b))))) bound
              && z202 M (Nat.sub (Nat.mul s (z1 qz b))
                (Nat.mul 2 (Nat.mul u (qz ^ b))))) = true := by
            simp only [Bool.and_eq_true]
            exact ⟨Nat.ble_eq_true_of_le hlt, (z249 M _).trans hbit⟩
          rw [hc] at hall
          exact Bool.noConfusion hall
        simp [hn, h2]
      · rw [hc, cond_true] at h
        exact Bool.noConfusion h

theorem z257 (a b : ℕ) : (bif Nat.ble a b then a else b) = min a b := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, cond_true, min_eq_left h]
  · have hb : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) h
    rw [hb, cond_false, min_eq_right (by omega)]

theorem z258 (q : ℕ) : z1 q 2 = q + q * q + 1 := by
  simp [z1]
  try ring

theorem z259 (B u s P C G M bound d k rho : ℕ) (hd : d = 2 * u - s) (hk : k = s / d)
    (hrho : rho = s - k * d) :
    z205 B u s P C G M bound =
      (bif Nat.ble (2 * u) s then false else
        (Nat.ble ((bif Nat.ble ((2 * u - 1) / d) ((B - 1) / u) then (2 * u - 1) / d
            else (B - 1) / u) * G + 2 * C) (s - u + 1) &&
        (Nat.ble (u + 2 * C) ((P + 1) * (s - u) + 1) &&
        (z203 B u d P M bound (bound + 1) rho k &&
        (Nat.beq rho 0 || (Nat.ble (k + 2) P ||
          z204 B u s (k + 1) M bound 80 ((k + 1) * (k + 1))
            ((k + 1) + (k + 1) * (k + 1) + 1))))))) := by
  subst hd
  subst hk
  subst hrho
  unfold z205
  simp only [z247]
  rfl

theorem z260 {B u s P C G M bound : ℕ} {NS : List ℕ}
    (hNS : ∀ x ∈ NS, x < bound ∧ M.testBit x = true)
    (h : z205 B u s P C G M bound = true) : z115 B u s P C G NS = true := by
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * u - s := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = s / d := ⟨_, rfl⟩
  obtain ⟨rho, hrho⟩ : ∃ rho, rho = s - k * d := ⟨_, rfl⟩
  rw [z259 B u s P C G M bound d k rho hd hk hrho] at h
  by_cases hs : 2 * u ≤ s
  · rw [Nat.ble_eq_true_of_le hs, cond_true] at h
    exact Bool.noConfusion h
  · have hs' : Nat.ble (2 * u) s = false := by
      cases hb : Nat.ble (2 * u) s
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hs
    rw [hs', cond_false] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hA, hB, hH, hD⟩ := h
    have hd0 : 0 < d := by omega
    have h1 : d * k + s % d = s := by
      rw [hk]
      exact Nat.div_add_mod s d
    have hr : rho = s % d := by
      have := Nat.mul_comm d k
      omega
    have hrd : rho < d := by
      rw [hr]
      exact Nat.mod_lt s hd0
    have hsk : d * k + rho = s := by omega
    have hHo := z254 hd0 hd.symm hrd hsk hNS hH
    have hA' : min ((2 * u - 1) / d) ((B - 1) / u) * G + 2 * C ≤ s - u + 1 := by
      rw [← z257]
      exact Nat.le_of_ble_eq_true hA
    have hB' : u + 2 * C ≤ (P + 1) * (s - u) + 1 := Nat.le_of_ble_eq_true hB
    unfold z115
    rw [← hd, ← hk]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨by omega, hA'⟩, hB'⟩, hHo⟩, ?_⟩
    rcases hD with h0 | h2 | h3
    · left
      left
      have h00 : rho = 0 := Nat.eq_of_beq_eq_true h0
      exact Nat.dvd_of_mod_eq_zero (by omega)
    · left
      right
      have := Nat.le_of_ble_eq_true h2
      omega
    · right
      have e1 : (k + 1) ^ 2 = (k + 1) * (k + 1) := Nat.pow_two _
      have hz : z114 B u s (k + 1) NS 80 2 = true :=
        z256 hNS 80 2 (by rw [e1, z258]; exact h3)
      exact hz

theorem z261 {B u s P C G : ℕ} {NS : List ℕ} (h : z206 B u s P C G NS = true) :
    z115 B u s P C G NS = true := by
  simp only [z206, z247] at h
  exact z260 (M := z135 NS) (bound := Nat.succ (Nat.log2 (z135 NS)))
    (fun x hx => ⟨z251 (z250 hx),
      z250 hx⟩) h

theorem z262 (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]
  simp

theorem z263 (g : ℕ) : ∀ (NS : List ℕ),
    List.rec (motive := fun _ => Bool) true
      (fun x _ ih => bif Nat.beq (Nat.mod x g) 0 then false else ih) NS = true ↔
    ∀ x ∈ NS, x % g ≠ 0 := by
  intro NS
  induction NS with
  | nil => exact ⟨fun _ x hx => by simp at hx, fun _ => rfl⟩
  | cons y t ih =>
    show (bif Nat.beq (Nat.mod y g) 0 then false else _) = true ↔ _
    by_cases hy : y % g = 0
    · have hb : Nat.beq (Nat.mod y g) 0 = true := by
        rw [Nat.beq_eq]; exact hy
      rw [hb]
      simp only [cond_true, Bool.false_eq_true, false_iff]
      intro hall
      exact hall y (by simp) hy
    · have hb : Nat.beq (Nat.mod y g) 0 = false :=
        Bool.eq_false_iff.2 (fun h => hy (by rw [Nat.beq_eq] at h; exact h))
      rw [hb]
      simp only [cond_false]
      refine ih.trans ?_
      constructor
      · intro h x hx
        rcases List.mem_cons.1 hx with hxy | hxt
        · rw [hxy]; exact hy
        · exact h x hxt
      · intro h x hx
        exact h x (List.mem_cons_of_mem _ hx)

theorem z264 (B u g A inv : ℕ) : ∀ (NS : List ℕ),
    List.rec (motive := fun _ => Bool) true
      (fun x _ ih => bif Nat.beq (Nat.mod x g) 0 then
        (Nat.ble B (Nat.mul u (Nat.mod (Nat.mul (Nat.sub A (Nat.mod (Nat.div x g) A)) inv) A))
          && ih) else ih) NS = true →
    ∀ x ∈ NS, x % g = 0 → B ≤ u * (((A - (x / g) % A) * inv) % A) := by
  intro NS
  induction NS with
  | nil => intro _ x hx; simp at hx
  | cons y t ih =>
    intro h x hx hxg
    change (bif Nat.beq (Nat.mod y g) 0 then
      (Nat.ble B (Nat.mul u (Nat.mod (Nat.mul (Nat.sub A (Nat.mod (Nat.div y g) A)) inv) A))
        && _) else _) = true at h
    rcases List.mem_cons.1 hx with hxy | hxt
    · rw [hxy] at hxg ⊢
      have hb : Nat.beq (Nat.mod y g) 0 = true := by
        rw [Nat.beq_eq]; exact hxg
      rw [hb] at h
      simp only [cond_true, Bool.and_eq_true, Nat.ble_eq] at h
      exact h.1
    · by_cases hy : y % g = 0
      · have hb : Nat.beq (Nat.mod y g) 0 = true := by
          rw [Nat.beq_eq]; exact hy
        rw [hb] at h
        simp only [cond_true, Bool.and_eq_true, Nat.ble_eq] at h
        exact ih h.2 x hxt hxg
      · have hb : Nat.beq (Nat.mod y g) 0 = false :=
          Bool.eq_false_iff.2 (fun h => hy (by rw [Nat.beq_eq] at h; exact h))
        rw [hb] at h
        simp only [cond_false] at h
        exact ih h x hxt hxg

theorem z265 (B u g A D inv : ℕ) (NS : List ℕ)
    (h : (bif List.rec (motive := fun _ => Bool) true
        (fun x _ ih => bif Nat.beq (Nat.mod x g) 0 then false else ih) NS then true
      else Nat.beq (Nat.mod (Nat.mul D inv) A) (Nat.mod 1 A) &&
        List.rec (motive := fun _ => Bool) true
          (fun x _ ih => bif Nat.beq (Nat.mod x g) 0 then
            (Nat.ble B (Nat.mul u
              (Nat.mod (Nat.mul (Nat.sub A (Nat.mod (Nat.div x g) A)) inv) A)) && ih)
            else ih) NS) = true) :
    (∀ x ∈ NS, x % g ≠ 0) ∨
      ((D * inv) % A = 1 % A ∧
        ∀ x ∈ NS, x % g = 0 → B ≤ u * (((A - (x / g) % A) * inv) % A)) := by
  have key : ∀ (a b : Bool), (bif a then true else b) = true → a = true ∨ b = true := by
    decide
  rcases key _ _ h with h1 | h2
  · left
    exact (z263 g NS).1 h1
  · right
    simp only [Bool.and_eq_true] at h2
    obtain ⟨h3, h4⟩ := h2
    exact ⟨Nat.eq_of_beq_eq_true h3, z264 B u g A inv NS h4⟩

theorem z266 (B u s : ℕ) (NS : List ℕ) (h : z209 B u s NS = true) :
    (∀ x ∈ NS, ¬ Nat.gcd (2 * u) s ∣ x) ∨
    ∃ inv : ℕ, (2 * u / Nat.gcd (2 * u) s * inv) % (s / Nat.gcd (2 * u) s)
        = 1 % (s / Nat.gcd (2 * u) s) ∧
      ∀ x ∈ NS, Nat.gcd (2 * u) s ∣ x →
        B ≤ u * (((s / Nat.gcd (2 * u) s - (x / Nat.gcd (2 * u) s) % (s / Nat.gcd (2 * u) s))
          * inv) % (s / Nat.gcd (2 * u) s)) := by
  unfold z209 at h
  simp only [z247] at h
  rcases z265 B u _ _ _ _ NS h with h1 | ⟨h2, h3⟩
  · left
    intro x hx hd
    exact h1 x hx (Nat.mod_eq_zero_of_dvd hd)
  · right
    exact ⟨_, h2, fun x hx hd => h3 x hx (Nat.mod_eq_zero_of_dvd hd)⟩

theorem z267 (B C G : ℕ) : ∀ (r base Tl P : ℕ),
    z207 B (2 * C) G r base Tl P = z94 B C G base Tl P r := by
  intro r
  induction r with
  | zero => intro base Tl P; rfl
  | succ n ih =>
    intro base Tl P
    show (Nat.ble B (Nat.mul base
          (Nat.pow (Nat.succ (Nat.div (Nat.sub (Nat.succ Tl) (2 * C)) G)) (Nat.succ n))) &&
        (z200 (Nat.mul base P) fun b1 => z200 (Nat.mul Tl P) fun t1 => z200 (Nat.add P 2) fun p1 =>
          z207 B (2 * C) G n b1 t1 p1)) = z94 B C G base Tl P (n + 1)
    simp only [z247, ih, z262, z94] <;> rfl

theorem z268 (B u s P r C G : ℕ) (NS : List ℕ) :
    z210 B u s P r C G NS = (decide (u + 2 * C ≤ (P + 1) * (s - u) + 1) &&
      (z94 B C G u (s - u) P r && z209 B u s NS)) := by
  unfold z210
  simp only [z247]
  change (Nat.ble (u + 2 * C) ((P + 1) * (s - u) + 1) &&
    (z207 B (2 * C) G r u (s - u) P && z209 B u s NS)) = _
  rw [z267, z262]

theorem z269 {B u s P C G : ℕ} {NS : List ℕ} {ys : z0}
    (hs : ∑ d ∈ u.divisors, d = s) (hinv : z92 u C G NS)
    (hok : z210 B u s P ys.length C G NS = true)
    (hv : z21 ys) (htail : z8 P ys) (hcop : u.Coprime (z3 ys))
    (hlt : u * z3 ys < B) (hA : (u * z3 ys).Abundant) :
    (u * z3 ys).Pseudoperfect := by
  have hu : 0 < u := lt_of_lt_of_le hinv.1 hinv.2.2.1
  have hT : ∑ d ∈ u.properDivisors, d = s - u := by
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    omega
  have hspos : 0 < s := by
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    omega
  rw [z268] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hA2, hlift, hholes⟩ := hok
  rw [← hT] at hA2 hlift
  have hc := z266 B u s NS hholes
  have hinvn := z112 hinv hv htail hcop hlt hA2 hlift
  apply z101 hinvn hA
  intro hE
  have hsig : ∑ d ∈ (u * z3 ys).divisors, d
      = s * ∑ d ∈ (z3 ys).divisors, d := by
    rw [Nat.Coprime.sum_divisors_mul hcop, hs]
  rw [hsig] at hE
  have hlt2 : 2 * (u * z3 ys) < s * ∑ d ∈ (z3 ys).divisors, d := by
    have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * z3 ys)
    unfold Nat.Abundant at hA
    rw [hsig] at h1
    omega
  generalize hw : z3 ys = w at *
  generalize hsw : ∑ d ∈ w.divisors, d = sw at *
  generalize hEd : s * sw - 2 * (u * w) = E at *
  have heq : s * sw = 2 * u * w + E := by
    rw [mul_assoc, ← hEd]
    exact (Nat.add_sub_of_le hlt2.le).symm
  have hg1 : Nat.gcd (2 * u) s ∣ 2 * u * w :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) w
  have hg2 : Nat.gcd (2 * u) s ∣ s * sw :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) sw
  rw [heq] at hg2
  have hgE : Nat.gcd (2 * u) s ∣ E := (Nat.dvd_add_right hg1).mp hg2
  have hgpos : 0 < Nat.gcd (2 * u) s := Nat.gcd_pos_of_pos_right _ hspos
  rcases hc with h | ⟨inv, hinvc, hall⟩
  · exact absurd hgE (h E hE)
  · have hB := hall E hE hgE
    have hsA : s = Nat.gcd (2 * u) s * (s / Nat.gcd (2 * u) s) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hDA : 2 * u = Nat.gcd (2 * u) s * (2 * u / Nat.gcd (2 * u) s) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have heq' : s * sw = 2 * u * w + Nat.gcd (2 * u) s * (E / Nat.gcd (2 * u) s) := by
      rw [Nat.mul_div_cancel' hgE]
      exact heq
    have := z96 hgpos hsA hDA hinvc heq' hB
    omega

theorem z270 {B r : ℕ} {fs : z0} {q0 stop : ℕ}
    {l : List (ℕ × z0 × ℕ × ℕ)} (h : z246 B ((r, fs, q0, stop) :: l)) :
    z123 B fs q0 stop r := by
  unfold z246 at h
  exact h.1

theorem z271 {B : ℕ} {b : ℕ × z0 × ℕ × ℕ}
    {l : List (ℕ × z0 × ℕ × ℕ)} (h : z246 B (b :: l)) :
    z246 B l := by
  unfold z246 at h
  exact h.2

theorem z272 (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem z273 (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; exact Nat.beq_refl _⟩

theorem z274 (x y : Bool) : z211 x y = (x && y) := by
  cases x <;> rfl

theorem z275 (l : List ℕ) : z215 l = z61 l := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    show Nat.lor (z215 ws) (Nat.shiftLeft (z215 ws) w) = z60 (z61 ws) w
    rw [ih]
    rfl

theorem z276 (u : ℕ) (fin : ℕ → Bool) (d lo : ℕ) (l : List ℕ) :
    z212 u fin (d :: l) lo =
      z211 (Nat.ble lo d) (z211 (Nat.beq (Nat.mod u d) 0)
        (z211 (Nat.ble (Nat.succ d) u) (z212 u fin l (Nat.succ d)))) :=
  rfl

theorem z277 (u : ℕ) (fin : ℕ → Bool) : ∀ (l1 l2 : List ℕ) (lo : ℕ),
    z212 u (z212 u fin l2) l1 lo = z212 u fin (l1 ++ l2) lo := by
  intro l1
  induction l1 with
  | nil => intro l2 lo; rfl
  | cons d l1 ih =>
    intro l2 lo
    have e : (d :: l1) ++ l2 = d :: (l1 ++ l2) := rfl
    rw [e, z276, z276, ih]

theorem z278 {u : ℕ} : ∀ (l : List ℕ) (lo : ℕ),
    z212 u (fun _ => true) l lo = true →
    z39 l = true ∧ ∀ d ∈ l, lo ≤ d ∧ d ∣ u ∧ d < u := by
  intro l
  induction l with
  | nil =>
    intro lo _
    exact ⟨rfl, fun d hd => by simp at hd⟩
  | cons d l ih =>
    intro lo h
    rw [z276] at h
    simp only [z274, Bool.and_eq_true, z272, z273] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨hts, hall⟩ := ih (Nat.succ d) h4
    refine ⟨?_, ?_⟩
    · cases l with
      | nil => rfl
      | cons e t =>
        have he := (hall e (by simp)).1
        simp only [z39, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, hts⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h1, Nat.dvd_of_mod_eq_zero h2, by omega⟩
      · have := hall x hx
        exact ⟨by omega, this.2⟩

theorem z279 (C T w b : ℕ) (l : List ℕ) :
    z213 C T (w :: l) b =
      z211 (Nat.ble (Nat.add C w) (Nat.succ b)) (z213 C T l (Nat.add b w)) :=
  rfl

theorem z280 (C T hi : ℕ) :
    z213 C T [] hi =
      z211 (Nat.ble C hi) (z211 (Nat.ble hi T) (Nat.ble (Nat.div T 2) hi)) :=
  rfl

theorem z281 : ∀ (C T : ℕ) (l : List ℕ) (b : ℕ), z213 C T l b = true →
    z65 C b l = true ∧ C ≤ b + l.sum ∧ b + l.sum ≤ T ∧ T / 2 ≤ b + l.sum := by
  intro C T l
  induction l with
  | nil =>
    intro b h
    rw [z280] at h
    simp only [z274, Bool.and_eq_true, z272] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨rfl, by simpa using h1, by simpa using h2,
      by simp only [List.sum_nil, Nat.add_zero]; exact h3⟩
  | cons w l ih =>
    intro b h
    rw [z279] at h
    simp only [z274, Bool.and_eq_true, z272] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨g1, g2, g3, g4⟩ := ih (b + w) h2
    have hs : (w :: l).sum = w + l.sum := List.sum_cons
    have hg : z65 C b (w :: l) = (decide (C + w ≤ b + 1) && z65 C (b + w) l) :=
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hg, g1]; simpa using h1
    · rw [hs]; omega
    · rw [hs]; omega
    · rw [hs]; omega

theorem z282 {u T : ℕ} {seed growth : List ℕ} {C hi G : ℕ} {NS : List ℕ}
    (h : z216 u T seed growth C hi G NS = true) :
    z137 u T ⟨seed, growth, C, hi⟩ G NS = true := by
  unfold z216 at h
  simp only [z274, z247, z275, Bool.and_eq_true, z272,
    z273] at h
  obtain ⟨hd, hbit, hg, h1, h2, h3, h4, hdense, hns⟩ := h
  rw [z277] at hd
  obtain ⟨hts, hall⟩ := z278 _ _ hd
  obtain ⟨g1, g2, g3, g4⟩ := z281 C T growth hi hg
  have hdl : z68 u (seed ++ growth) = true := by
    simp only [z68, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨hts, fun d hd => ⟨(hall d hd).2.1, (hall d hd).2.2⟩⟩
  have hbi : z63 seed C hi = true := by
    simp only [z63, decide_eq_true_eq]
    exact hbit
  simp only [z137, z89.ok, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨hdl, hbi⟩, g1⟩, ⟨g2, g3, g4⟩⟩, ⟨h1, h2, h3, h4⟩⟩, hdense⟩, hns⟩

theorem z283 {α : Type} (u : ℕ) (l : List ℕ) :
    ∀ (room : ℕ) (k : List ℕ → List ℕ → α), ∃ sd rest, z221 u l room k = k sd rest := by
  induction l with
  | nil => intro room k; exact ⟨[], [], rfl⟩
  | cons d t ih =>
    intro room k
    have e : z221 u (d :: t) room k =
        Bool.rec (motive := fun _ => α) (k [] (d :: t))
          (z221 u t (Nat.sub room d) fun sd rest => k (d :: sd) rest)
          (z211 (Nat.ble d room) (Nat.ble (Nat.succ d) u)) := rfl
    rw [e]
    cases hc : z211 (Nat.ble d room) (Nat.ble (Nat.succ d) u)
    · exact ⟨[], d :: t, rfl⟩
    · obtain ⟨sd, rest, h⟩ := ih (Nat.sub room d) (fun sd rest => k (d :: sd) rest)
      exact ⟨d :: sd, rest, h⟩

theorem z284 {α : Type} (K : ℕ) (fs : z0) (u T : ℕ)
    (k : List ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    ∃ seed growth C hi G NS, z227 K fs u T k = k seed growth C hi G NS := by
  unfold z227
  obtain ⟨sd, rest, h⟩ := z283 u (z220 fs) K
    (fun seed rest =>
      z200 (z214 seed) fun W =>
      z200 (z215 seed) fun bits =>
      z200 (z224 bits W) fun C =>
      z200 (Nat.sub W C) fun hi =>
      k seed (z222 u C (Nat.div T 2) rest hi) C hi (z225 bits C 64 1 bits)
        (z226 (Nat.xor (Nat.sub (Nat.pow 2 C) 1) (Nat.land (Nat.sub (Nat.pow 2 C) 1) bits))
          C []))
  rw [h]
  simp only [z247]
  exact ⟨_, _, _, _, _, _, rfl⟩

theorem z285 {K : ℕ} {fs : z0} {u s : ℕ} {c : z124}
    (hv : z21 fs) (hu : z3 fs = u) (hs : z4 fs = s)
    (h : z228 K fs u s = some c) : z92 u c.C c.G c.NS := by
  unfold z228 at h
  rw [z247] at h
  obtain ⟨seed, growth, C, hi, G, NS, hb⟩ := z284 K fs u (s - u)
    (fun (seed growth : List ℕ) (C hi G : ℕ) (NS : List ℕ) =>
      bif z216 u (s - u) seed growth C hi G NS then
        z200 G fun G1 => z201 NS fun NS1 => (some ⟨C, G1, NS1⟩ : Option z124)
      else none)
  have h' : z227 K fs u (s - u)
      (fun (seed growth : List ℕ) (C hi G : ℕ) (NS : List ℕ) =>
        bif z216 u (s - u) seed growth C hi G NS then
          z200 G fun G1 => z201 NS fun NS1 => (some ⟨C, G1, NS1⟩ : Option z124)
        else none) = some c := h
  rw [hb] at h'
  cases hc : z216 u (s - u) seed growth C hi G NS
  · rw [hc] at h'
    simp only [cond_false] at h'
    cases h'
  · rw [hc] at h'
    simp only [cond_true, z247, z248] at h'
    have hc' := Option.some.inj h'
    subst hc'
    exact z186 hv hu (by rw [hs]) (data := ⟨seed, growth, C, hi⟩)
      (z282 hc)

theorem z286 (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]
  simp only [Nat.ble_eq, decide_eq_true_eq]

@[simp] theorem fleaf_tmin_succ (q r : ℕ) :
    z52 q (r + 1) = q * z52 (q + 2) r := rfl

@[simp] theorem fleaf_tden_succ (q r : ℕ) :
    z31 q (r + 1) = (q - 1) * z31 (q + 2) r := rfl

theorem z287 (q r : ℕ) :
    z30 q (r + 1) = q * z30 (q + 2) r := rfl

theorem z288 (p r : ℕ) : z30 p r = z52 p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    rw [z287, fleaf_tmin_succ, ih]

theorem z289 {α : Type} : ∀ (r p : ℕ) (k : ℕ → ℕ → α),
    z231 r p k = k (z52 p r) (z31 p r) := by
  intro r
  induction r with
  | zero => intro p k; rfl
  | succ r ih =>
    intro p k
    have e : z231 (r + 1) p k = z231 r (p + 2)
        (fun tm td => z200 (p * tm) fun tm1 => z200 ((p - 1) * td) fun td1 => k tm1 td1) := rfl
    rw [e, ih]
    simp only [z247, fleaf_tmin_succ, fleaf_tden_succ]

theorem z290 (u s : ℕ) : z235 (2 * u) s = z144 u s := Eq.trans rfl rfl

theorem z291 {B u s P : ℕ} {c : z124} {fs : z0}
    (hu : z3 fs = u) (hs : z4 fs = s) (hP : 1 < P)
    (hinv : z21 fs → z92 u c.C c.G c.NS)
    (h : z229 B u s P c = true) : z122 B fs P 1 := by
  intro ys hfit hlen hv hlt hA hprim
  rcases ys with _ | ⟨⟨q, b⟩, _ | ⟨y2, ys⟩⟩
  · simp at hlen
  · obtain ⟨hPq, hq2, hq, hodd, hb, -⟩ := hfit
    have hfs := z38 hv
    have hqu : ¬ q ∣ u := by rw [← hu]; exact z192 hq hv
    have hnum : z3 (fs ++ [(q, b)]) = u * z3 [(q, b)] := by
      rw [z23, hu]
    have hnum1 : z3 (fs ++ [(q, b)]) = u * q ^ b := by
      rw [hnum, z187]
    have hsum : ∑ d ∈ u.divisors, d = s := by
      rw [← hu, ← z26 hfs]; exact hs
    simp only [z229, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [hnum1] at hlt hA hprim ⊢
      exact z117 hsum (hinv hfs) (z261 h) hq hPq hb hqu hlt hA hprim
    · rw [hnum] at hlt hA hprim ⊢
      have hcop : u.Coprime (z3 [(q, b)]) := by
        rw [z187]
        exact Nat.Coprime.pow_right b ((Nat.Prime.coprime_iff_not_dvd hq).2 hqu).symm
      have hv1 : z21 [(q, b)] := ⟨by simp [hq], by simp⟩
      exact z269 (ys := [(q, b)]) hsum (hinv hfs) h hv1
        ⟨hPq, hq2, hq, hodd, hb, trivial⟩ hcop hlt hA
  · simp at hlen

theorem z292 (B K : ℕ) : z160 B 1 (z230 B K) := by
  intro fs u s P cc hu hs hP hodd hcc h
  have e1 : z30 P 1 = P := by
    rw [z287]; simp [z30]
  have e2 : z31 P 1 = P - 1 := by
    rw [fleaf_tden_succ]; simp [z31]
  unfold z230 at h
  simp only [Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with h | h | h
  · exact z167 (by norm_num) (by rw [hu, hs]; exact h)
  · refine z171 hP ?_
    rw [hu, hs, e1, e2]
    exact h
  · cases cc with
    | some c =>
      have h' : z229 B u s P c = true := h
      exact z291 hu hs hP (fun hv => hcc hv) h'
    | none =>
      have h' : (match z228 K fs u s with
          | some c => z229 B u s P c
          | none => false) = true := h
      rcases hm : z228 K fs u s with _ | c
      · rw [hm] at h'
        simp at h'
      · rw [hm] at h'
        exact z291 hu hs hP (fun hv => z285 hv hu hs hm) h'

theorem z293 (B : ℕ) (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (s q tm : ℕ) (cc : Option z124) : ∀ (fuel a u2 s2 : ℕ),
    z232 B child fs s q (q + 2) tm cc fuel a u2 s2 =
      z148 B child fs s q tm cc fuel a u2 s2 := by
  intro fuel
  induction fuel with
  | zero => intro a u2 s2; rfl
  | succ fuel ih =>
    intro a u2 s2
    have e1 : z232 B child fs s q (q + 2) tm cc (fuel + 1) a u2 s2 =
        (Nat.ble B (u2 * tm) ||
          (child (fs ++ [(q, a)]) u2 s2 (q + 2) cc &&
            (z200 (u2 * q) fun u3 => z200 (s2 * q + s) fun s3 =>
              z232 B child fs s q (q + 2) tm cc fuel (a + 1) u3 s3))) := rfl
    have e2 : z148 B child fs s q tm cc (fuel + 1) a u2 s2 =
        (decide (B ≤ u2 * tm) ||
          (child (fs ++ [(q, a)]) u2 s2 (q + 2) cc &&
            z126 (a + 1) fun a1 => z126 (u2 * q) fun u3 => z126 (s2 * q + s) fun s3 =>
              z148 B child fs s q tm cc fuel a1 u3 s3)) := rfl
    rw [e1, e2]
    simp only [z247, z127, ih, z286]

theorem z294 (B r1 : ℕ) (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (u s : ℕ) (cc : Option z124) (q : ℕ) :
    z233 B child fs u s (s - u) cc q (q + 2) (z52 (q + 2) r1) =
      z149 B r1 child fs u s cc q := by
  cases cc with
  | none =>
    simp only [z233, z149, z247, z127, z293]
    rfl
  | some c =>
    simp only [z233, z149, z247, z127, z145, z286, z293]
    rfl

theorem z295 (B r1 skip : ℕ)
    (child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool)
    (fs : z0) (u s : ℕ) (cc : Option z124) (stop : ℕ) : ∀ (fuel q : ℕ),
    z234 B r1 skip child fs u s (s - u) cc stop fuel q =
      z150 B r1 skip child fs u s cc stop fuel q := by
  intro fuel
  induction fuel with
  | zero => intro q; rfl
  | succ fuel ih =>
    intro q
    rw [z195]
    have e1 : z234 B r1 skip child fs u s (s - u) cc stop (fuel + 1) q =
        (Nat.ble stop q ||
          (z200 (q + 2) fun q2 =>
            bif z202 skip q then z234 B r1 skip child fs u s (s - u) cc stop fuel q2
            else z231 r1 q2 fun tm td =>
              Nat.ble B (u * (q * tm)) ||
              (Nat.ble (s * (q * tm)) (2 * (u * ((q - 1) * td))) ||
              (z233 B child fs u s (s - u) cc q q2 tm &&
                z234 B r1 skip child fs u s (s - u) cc stop fuel q2)))) := rfl
    rw [e1]
    simp only [z247, z289, z249, ih, z294, z286, z288,
      fleaf_tmin_succ, fleaf_tden_succ, Bool.or_assoc]
    rfl

theorem z296 (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem z297 (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem z298 (P t : ℕ) : cond (decide (P ≤ t)) t P = max P t := by
  by_cases hh : P ≤ t <;> simp [Nat.max_def, hh]

theorem z299 {B r1 skip : ℕ}
    {child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool}
    (hchild : z160 B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime)
    {fs : z0} {u s : ℕ} {cc : Option z124} {stop fuel q0 : ℕ}
    (hu : z3 fs = u) (hs : z4 fs = s) (hodd : Odd q0) (hq0 : 1 < q0)
    (hcc : z21 fs → z125 u cc)
    (h : z234 B r1 skip child fs u s (s - u) cc stop fuel q0 = true) :
    z123 B fs q0 stop (r1 + 1) := by
  apply z197 hchild hskip hu hs hodd hq0 hcc
  rw [← z295 B r1 skip child fs u s cc stop fuel q0]
  exact h

theorem z300 {B r1 skip : ℕ}
    {child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool}
    (hchild : z160 B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime)
    {fs : z0} {u s P1 : ℕ} {c : z124}
    (hu : z3 fs = u) (hs : z4 fs = s) (hP1 : 1 < P1) (hodd : Odd P1)
    (hcc : z21 fs → z92 u c.C c.G c.NS)
    (h : z236 B r1 skip child fs u s (s - u) P1 c = true) :
    z122 B fs P1 (r1 + 1) := by
  unfold z236 at h
  simp only [Bool.or_eq_true] at h
  rcases h with hx | hb
  · intro ys hfit hlen hpc hlt hab hprim
    have hv := z38 hpc
    have hinv : z92 u c.C c.G c.NS := hcc hv
    have hys : z21 ys :=
      ⟨fun x hx => hpc.1 x (List.mem_append_right _ hx),
        (List.pairwise_append.mp hpc.2).2.1⟩
    have hcop : u.Coprime (z3 ys) := by
      have key : ∀ x ∈ fs, (x.1 ^ x.2).Coprime (z3 ys) := by
        intro x hx
        apply Nat.Coprime.pow_left
        apply z87 (hv.1 x hx) hys.1
        intro y hy heq
        have := (List.pairwise_append.mp hpc.2).2.2 x hx y hy
        omega
      rw [← hu]
      show (List.prod (fs.map fun x : ℕ × ℕ => x.1 ^ x.2)).Coprime _
      apply Nat.coprime_list_prod_left_iff.mpr
      intro w hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact key x hx
    have hsum : ∑ d ∈ u.divisors, d = s := by
      rw [← hu, ← hs]
      exact (z26 hv).symm
    have hok : z210 B u s P1 ys.length c.C c.G c.NS = true := by
      rw [hlen]
      exact hx
    have hlt' : u * z3 ys < B := by
      rw [z23, hu] at hlt
      exact hlt
    have hab' : (u * z3 ys).Abundant := by
      rw [z23, hu] at hab
      exact hab
    have := z269 hsum hinv hok hys hfit hcop hlt' hab'
    rw [z23, hu]
    exact this
  · exact z174 (Nat.succ_pos _)
      (z299 (cc := some c) hchild hskip hu hs hodd hP1 hcc hb)

theorem z301 {B K r1 skip : ℕ}
    {child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool} (hr1 : 0 < r1)
    (hchild : z160 B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime) :
    z160 B (r1 + 1) (z237 B K r1 skip child) := by
  intro fs u s P cc hu hs hP hPodd hcc h
  subst hu hs
  unfold z237 at h
  simp only [z247, z289, z290, z296, z298, Nat.mul_eq,
    Nat.sub_eq, Nat.succ_eq_add_one, Bool.or_eq_true, decide_eq_true_eq] at h
  by_cases hnd : 2 * z3 fs ≤ z4 fs
  · exact z167 (Nat.succ_pos _) hnd
  · have hdef : z4 fs < 2 * z3 fs := by omega
    have hodd1 : Odd (max P (z144 (z3 fs) (z4 fs))) :=
      z196 hPodd (z165 _ _)
    have hgt1 : 1 < max P (z144 (z3 fs) (z4 fs)) :=
      lt_of_lt_of_le hP (le_max_left _ _)
    have key : z122 B fs (max P (z144 (z3 fs) (z4 fs))) (r1 + 1) := by
      generalize max P (z144 (z3 fs) (z4 fs)) = P1 at h hodd1 hgt1 ⊢
      rcases h with h | h | h | h
      · exact absurd h hnd
      · exact z166 h
      · refine z171 hgt1 ?_
        rw [z288, ← Nat.mul_assoc]
        exact h
      · cases cc with
        | some c =>
          have h' : z236 B r1 skip child fs (z3 fs) (z4 fs)
              (z4 fs - z3 fs) P1 c = true := h
          exact z300 hchild hskip rfl rfl hgt1 hodd1 hcc h'
        | none =>
          cases hm : z228 K fs (z3 fs) (z4 fs) with
          | none =>
            rw [hm] at h
            have h' : z234 B r1 skip child fs (z3 fs) (z4 fs)
                (z4 fs - z3 fs) none B 4000000 P1 = true := h
            exact z174 (Nat.succ_pos _)
              (z299 (cc := none) hchild hskip rfl rfl hodd1 hgt1
                (fun _ => True.intro) h')
          | some c =>
            rw [hm] at h
            have h' : z236 B r1 skip child fs (z3 fs) (z4 fs)
                (z4 fs - z3 fs) P1 c = true := h
            exact z300 hchild hskip rfl rfl hgt1 hodd1
              (fun hv => z285 hv rfl rfl hm) h'
    exact z172 (by omega) hdef key

theorem z302 {B K r1 skip : ℕ}
    {child : z0 → ℕ → ℕ → ℕ → Option z124 → Bool} (hr1 : 0 < r1)
    (hchild : z160 B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime)
    {fs : z0} {u s q0 stop : ℕ} (hu : z3 fs = u) (hs : z4 fs = s)
    (h : z243 B K r1 skip child fs u s q0 stop = true) :
    z123 B fs q0 stop (r1 + 1) := by
  subst hu hs
  unfold z243 at h
  simp only [z247, z290, z296, z297, z298, Nat.mul_eq,
    Nat.sub_eq, Nat.succ_eq_add_one, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hdef, hq, hq1, h⟩ := h
  have hq' : q0 % 2 = 1 := hq
  have hq1' : 1 < q0 := by omega
  have hodd1 : Odd (max q0 (z144 (z3 fs) (z4 fs))) :=
    z196 (Nat.odd_iff.mpr hq') (z165 _ _)
  have hgt1 : 1 < max q0 (z144 (z3 fs) (z4 fs)) :=
    lt_of_lt_of_le hq1' (le_max_left _ _)
  apply z173 (by omega) (by omega : z4 fs < 2 * z3 fs)
  cases hm : z228 K fs (z3 fs) (z4 fs) with
  | none =>
    rw [hm] at h
    have h' : z234 B r1 skip child fs (z3 fs) (z4 fs)
        (z4 fs - z3 fs) none stop 4000000
        (max q0 (z144 (z3 fs) (z4 fs))) = true := h
    exact z299 (cc := none) hchild hskip rfl rfl hodd1 hgt1
      (fun _ => True.intro) h'
  | some c =>
    rw [hm] at h
    have h' : z234 B r1 skip child fs (z3 fs) (z4 fs)
        (z4 fs - z3 fs) (some c) stop 4000000
        (max q0 (z144 (z3 fs) (z4 fs))) = true := h
    exact z299 (cc := some c) hchild hskip rfl rfl hodd1 hgt1
      (fun hv => z285 hv rfl rfl hm) h'

theorem z303 {B K lg r : ℕ} {fs : z0} {q0 stop : ℕ}
    (h : z244 B K (z131 lg) r fs q0 stop = true) : z123 B fs q0 stop r := by
  unfold z244 at h
  simp only [z247] at h
  generalize hsk : z131 lg = skip at h
  have hskip : ∀ q, skip.testBit q = true → ¬ q.Prime := by
    rw [← hsk]
    exact fun q hq => z183 hq
  have c1 : z160 B 1 (z238 B K) := z292 B K
  have c2 : z160 B 2 (z239 B K skip) := z301 (by norm_num) c1 hskip
  have c3 : z160 B 3 (z240 B K skip) := z301 (by norm_num) c2 hskip
  have c4 : z160 B 4 (z241 B K skip) := z301 (by norm_num) c3 hskip
  have c5 : z160 B 5 (z242 B K skip) := z301 (by norm_num) c4 hskip
  rcases r with _ | _ | _ | _ | _ | _ | _ | r
  · cases h
  · cases h
  · exact z302 (r1 := 1) (by norm_num) c1 hskip rfl rfl h
  · exact z302 (r1 := 2) (by norm_num) c2 hskip rfl rfl h
  · exact z302 (r1 := 3) (by norm_num) c3 hskip rfl rfl h
  · exact z302 (r1 := 4) (by norm_num) c4 hskip rfl rfl h
  · exact z302 (r1 := 5) (by norm_num) c5 hskip rfl rfl h
  · cases h

theorem z304 (B K lg : ℕ) (l : List (ℕ × z0 × ℕ × ℕ))
    (h : List.rec (motive := fun _ => Bool) true
      (fun b _ ih => z244 B K (z131 lg) b.1 b.2.1 b.2.2.1 b.2.2.2 && ih) l = true) :
    z246 B l := by
  induction l with
  | nil => exact True.intro
  | cons b l ih =>
    have h' : (z244 B K (z131 lg) b.1 b.2.1 b.2.2.1 b.2.2.2 &&
        List.rec (motive := fun _ => Bool) true
          (fun b _ ih => z244 B K (z131 lg) b.1 b.2.1 b.2.2.1 b.2.2.2 && ih) l)
        = true := h
    rw [Bool.and_eq_true] at h'
    exact ⟨z303 h'.1, ih h'.2⟩

theorem z305 {B K lg : ℕ} {l : List (ℕ × z0 × ℕ × ℕ)}
    (h : z245 B K lg l = true) : z246 B l := by
  unfold z245 at h
  rw [z247] at h
  exact z304 B K lg l h

end OddWeirdSubproblems

open OddWeirdSubproblems
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem z306 : z246 (10 ^ 21)
    [(4, [(3, 1), (5, 1)], 13, 15)] :=
  z305 (K := 8192) (lg := 16) (by decide +kernel)

open OddWeirdSubproblems

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem z307 : z246 (10 ^ 21) [(4, [(3, 1), (5, 2)], 13, 15)] :=
  z305 (K := 8192) (lg := 16) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem z308 : z246 (10 ^ 21) [(4, [(3, 1), (5, 3)], 13, 15)] :=
  z305 (K := 8192) (lg := 16) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem z309 : z246 (10 ^ 21) [(4, [(3, 1), (5, 4)], 13, 15)] :=
  z305 (K := 8192) (lg := 16) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem z310 : z246 (10 ^ 21) [(4, [(3, 1), (5, 5)], 13, 15)] :=
  z305 (K := 8192) (lg := 16) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem z311 : z246 (10 ^ 21) [(4, [(3, 1), (5, 6)], 13, 15)] :=
  z305 (K := 8192) (lg := 16) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem z312 : z246 (10 ^ 21) [(4, [(3, 1), (5, 7)], 13, 15)] :=
  z305 (K := 8192) (lg := 16) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem z313 : z246 (10 ^ 21) [(4, [(3, 1), (5, 8)], 13, 15)] :=
  z305 (K := 8192) (lg := 16) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem z314 : z246 (10 ^ 21) [(4, [(3, 1), (5, 9)], 13, 15)] :=
  z305 (K := 8192) (lg := 16) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem z315 : z246 (10 ^ 21) [(4, [(3, 1), (5, 10)], 13, 15)] :=
  z305 (K := 8192) (lg := 16) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem z316 : z246 (10 ^ 21) [(4, [(3, 1), (5, 11)], 13, 15)] :=
  z305 (K := 8192) (lg := 16) (by decide +kernel)

open OddWeirdSubproblems
set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem z317 : z246 (10 ^ 21)
    [(4, [(3, 1), (5, 12)], 13, 15),
     (4, [(3, 1), (5, 13)], 13, 15),
     (4, [(3, 1), (5, 14)], 13, 15),
     (4, [(3, 1), (5, 15)], 13, 15),
     (4, [(3, 1), (5, 16)], 13, 15),
     (4, [(3, 1), (5, 17)], 13, 15),
     (4, [(3, 1), (5, 18)], 13, 15),
     (4, [(3, 1), (5, 19)], 13, 15),
     (4, [(3, 1), (5, 20)], 13, 15),
     (4, [(3, 1), (5, 21)], 13, 15),
     (4, [(3, 1), (5, 22)], 13, 15)] :=
  z305 (K := 8192) (lg := 16) (by decide +kernel)

namespace OddWeirdSubproblems

theorem z318 {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (h3 : n.factorization 3 = 1) (h5 : 5 ∣ n)
    (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : 13 ∣ n) :
    ∃ L3 : z0, z43 n =
      (3, 1) :: (5, n.factorization 5) :: (13, n.factorization 13) :: L3 ∧
      z8 13 ((13, n.factorization 13) :: L3) := by
  have hn0 := ha.pos.ne'
  have h3d : 3 ∣ n := by
    simpa using (Nat.prime_three.pow_dvd_iff_le_factorization (k := 1) hn0).mpr h3.ge
  obtain ⟨L1, hL1, hge5⟩ := z51 ho h3d
  have hpw := z45 n
  rw [hL1, List.pairwise_cons] at hpw
  have hmem5 : (5, n.factorization 5) ∈ L1 := by
    have h := z44.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩, rfl⟩
    rw [hL1] at h
    rcases List.mem_cons.mp h with h | h
    · simp at h
    · exact h
  obtain ⟨L2, hL2, hgt5⟩ := z198 hpw.2 hge5 hmem5
  have hmemL2 : ∀ x ∈ L2, x ∈ z43 n := by
    intro x hx
    rw [hL1, hL2]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have hge13 : ∀ x ∈ L2, 13 ≤ x.1 := by
    intro x hx
    have hxmem := hmemL2 x hx
    have hprime := (z47 hxmem).1
    have hodd := z48 ho hxmem
    have hgt := hgt5 x hx
    have hdvd : x.1 ∣ n := Nat.dvd_of_mem_primeFactors (z44.mp hxmem).1
    have hn7 : x.1 ≠ 7 := fun h => h7 (h ▸ hdvd)
    have hn11 : x.1 ≠ 11 := fun h => h11 (h ▸ hdvd)
    have hn9 : x.1 ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hprime)
    obtain ⟨a, heq⟩ := hodd
    omega
  have hpw2 : L2.Pairwise (fun x y => x.1 < y.1) := by
    rw [hL2, List.pairwise_cons] at hpw
    exact hpw.2.2
  have hmem13 : (13, n.factorization 13) ∈ L2 := by
    have h := z44.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, h13, hn0⟩, rfl⟩
    rw [hL1, hL2] at h
    rcases List.mem_cons.mp h with h | h
    · simp at h
    · rcases List.mem_cons.mp h with h | h
      · simp at h
      · exact h
  obtain ⟨L3, hL3, _⟩ := z198 hpw2 hge13 hmem13
  refine ⟨L3, by rw [hL1, hL2, hL3, h3], ?_⟩
  rw [← hL3]
  exact z199 ho L2 13 hpw2 hmemL2 hge13

theorem z319
    (hfamily : ∀ a, 1 ≤ a → z123 (10 ^ 21) [(3, 1), (5, a)] 13 15 4)
    {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 6)
    (h3 : n.factorization 3 = 1) (h5 : 5 ∣ n)
    (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : 13 ∣ n) : n.Pseudoperfect := by
  obtain ⟨L, hshape, hfit⟩ := z318 ho ha h3 h5 h7 h11 h13
  have hnum : z3 (z43 n) = n := z50 ha.pos.ne'
  have hvalid : z21 (z43 n) :=
    ⟨fun x hx => (z47 hx).1, z45 n⟩
  have hlen : ((13, n.factorization 13) :: L).length = 4 := by
    have h := z46 n
    rw [hc, hshape] at h
    simp only [List.length_cons] at h ⊢
    omega
  have h5pos : 0 < n.factorization 5 :=
    (by decide : Nat.Prime 5).factorization_pos_of_dvd ha.pos.ne' h5
  have hcat : [(3, 1), (5, n.factorization 5)] ++ (13, n.factorization 13) :: L =
      z43 n := by rw [hshape]; rfl
  have h := hfamily (n.factorization 5) h5pos 13 (n.factorization 13) L
    (by decide) hfit hlen (by rw [hcat]; exact hvalid)
    (by rw [hcat, hnum]; exact hn) (by rw [hcat, hnum]; exact ha)
    (by rw [hcat, hnum]; exact hprim)
  rwa [hcat, hnum] at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem z320 : ∀ a, 1 ≤ a → z123 (10 ^ 21) [(3, 1), (5, a)] 13 15 4 := by
  intro a ha
  by_cases hsmall : a < 23
  · interval_cases a
    · exact z270 z306
    · exact z270 z307
    · exact z270 z308
    · exact z270 z309
    · exact z270 z310
    · exact z270 z311
    · exact z270 z312
    · exact z270 z313
    · exact z270 z314
    · exact z270 z315
    · exact z270 z316
    · exact z270 z317
    · exact z270 (z271 z317)
    · exact z270 (z271 (z271 z317))
    · exact z270 (z271 (z271 (z271 z317)))
    · exact z270 (z271 (z271 (z271 (z271 z317))))
    · exact z270 (z271 (z271 (z271 (z271 (z271 z317)))))
    · exact z270 (z271 (z271 (z271 (z271 (z271 (z271 z317))))))
    · exact z270 (z271 (z271 (z271 (z271 (z271 (z271 (z271 z317)))))))
    · exact z270 (z271 (z271 (z271 (z271 (z271 (z271 (z271 (z271 z317))))))))
    · exact z270 (z271 (z271 (z271 (z271 (z271 (z271 (z271 (z271 (z271 z317)))))))))
    · exact z270 (z271 (z271 (z271 (z271 (z271 (z271 (z271 (z271 (z271 (z271 z317))))))))))
  · exact z178 (fs := [(3, 1)]) (p := 5) (E := 23)
      (by decide) (by decide +kernel) a (by omega)

end OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1.H3 := by
  intro n hn ho ha hprim hc h3 h5 h7 h11 h13 _
  exact OddWeirdSubproblems.z319 OddWeirdSubproblems.z320 hn ho ha hprim hc h3 h5 h7 h11 h13
