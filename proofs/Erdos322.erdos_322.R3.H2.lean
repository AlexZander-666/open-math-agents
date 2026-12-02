import OMAReductions.R_Erdos322_erdos_322_R3

/-! Counting equal-sum arrays by their common sum. -/

open Erdos322

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos322_erdos_322_R3.H2 := by
  intro k m N hk
  classical
  let A := (Finset.univ : Finset (Fin (m+1) → Fin k → Fin (2*N+1))).filter
    (fun a ↦ (∀ j i, 0 < (a j i : ℕ)) ∧
      (∑ i, (a 0 i : ℕ)^k) ∈ Finset.Ioc N (2*N) ∧
      ∀ j, (∑ i, (a j i : ℕ)^k) = ∑ i, (a 0 i : ℕ)^k)
  let s : (Fin (m+1) → Fin k → Fin (2*N+1)) → ℕ :=
    fun a ↦ ∑ i, (a 0 i : ℕ)^k
  have hmap : (A : Set (Fin (m+1) → Fin k → Fin (2*N+1))).MapsTo
      s (Finset.Ioc N (2*N)) := by
    intro a ha
    exact (Finset.mem_filter.mp ha).2.2.1
  change A.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_le_sum
  intro n hn
  let R := (Finset.univ : Finset (Fin k → Fin (n+1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ)^k = n)
  have hrows (a : ↥(A.filter (fun a ↦ s a = n))) :
      (∀ j i, 0 < (a.1 j i : ℕ)) ∧ ∀ j, (∑ i, (a.1 j i : ℕ)^k) = n := by
    have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2
    refine ⟨ha.1, fun j ↦ ?_⟩
    exact (ha.2.2 j).trans (Finset.mem_filter.mp a.2).2
  have hbound (a : ↥(A.filter (fun a ↦ s a = n))) (j : Fin (m+1)) (i : Fin k) :
      (a.1 j i : ℕ) < n+1 := by
    apply Nat.lt_succ_of_le
    calc
      (a.1 j i : ℕ) ≤ (a.1 j i : ℕ)^k :=
        Nat.le_self_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hk)) _
      _ ≤ ∑ t, (a.1 j t : ℕ)^k :=
        Finset.single_le_sum (f := fun t ↦ (a.1 j t : ℕ)^k)
          (fun t ht ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = n := (hrows a).2 j
  let f : ↥(A.filter (fun a ↦ s a = n)) → (Fin (m+1) → ↥R) :=
    fun a j ↦ ⟨fun i ↦ ⟨(a.1 j i : ℕ), hbound a j i⟩, by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      exact ⟨(hrows a).1 j, (hrows a).2 j⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext j i
    apply Fin.ext
    have hc := congrArg (fun x : Fin (m+1) → ↥R ↦ ((x j).1 i : ℕ)) hab
    exact hc
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_pi_const, R, representationCount] using hcard
