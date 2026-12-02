import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1

/-! Uses neighbor_rank_sum_eq from the merged reduction
Erdos19.erdos_19.variants.large_n.R1.H2.R1 by @mucoucah, licensed under Apache-2.0. -/

open Finset
open OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1.H2 := by
  classical
  intro n K hsize hpairs S hSK hdeg A hAS htwo
  let N := (S.erase A).filter fun B ↦ (A ∩ B).Nonempty
  have hsub : N ⊆ (K.erase A).filter (fun B ↦ (A ∩ B).Nonempty) :=
    filter_subset_filter _ (erase_subset_erase A hSK)
  have hbudget : ∑ B ∈ N, (B.card - 1) ≤ 2 * (n - 2) := calc
    _ ≤ _ := sum_le_sum_of_subset hsub
    _ = _ := by rw [neighbor_rank_sum_eq hpairs (hSK hAS), htwo]
  have hweight : ∑ _B ∈ N, 2 ≤
      ∑ B ∈ N, ((B.card - 1) + if B.card = 2 then 1 else 0) := by
    apply sum_le_sum
    intro B hB
    have hb := hsize B (hSK (mem_erase.mp (mem_filter.mp hB).1).2)
    split <;> omega
  rw [sum_add_distrib, sum_boole] at hweight
  simp only [sum_const, smul_eq_mul, Nat.cast_id] at hweight
  have hN : n ≤ N.card := hdeg A hAS
  have hn : A.card ≤ n := by simpa using card_le_univ A
  change 2 ≤ ((S.erase A).filter _).card
  rw [← filter_filter]
  change 2 ≤ (N.filter (fun B ↦ B.card = 2)).card
  omega
