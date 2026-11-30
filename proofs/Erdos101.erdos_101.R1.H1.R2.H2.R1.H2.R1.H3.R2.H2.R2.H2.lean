import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2_H2_R2

/-
Adapted from the merged proof in lefttosolve2/open-math-agents:
https://github.com/lefttosolve2/open-math-agents/blob/201378334292b0c2fad74a7d78169e696841fbd3/proofs/Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2.H3.R2.H2.lean
Credit: @parker-spec, original proof commit 20876d5b24f50a4344048cb71d77d0b153d7fcf8.
The target module is specialized and the line-uniqueness helper uses the Mathlib theorem.
SPDX-License-Identifier: Apache-2.0
-/

/-!
# Proof of Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R1.H3.R2.H2.R2.H2

Vertex-line incidence double counting and point degree cap for four-point lines:
`∑ p ∈ S, deg(p) = 4 * |A|` and `∀ p ∈ S, 3 * deg(p) ≤ |S| - 1`.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

private lemma line_eq_of_mem_pair {a b p q : ℝ²} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2_H2_R2.H2 := by
  intro S A hA
  have hcard4 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hcoe : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
        (↑L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x; simp [Set.mem_inter_iff, and_comm]
    have hnc := (hA L hL).2
    rw [← hcoe, Set.ncard_coe_finset] at hnc
    exact hnc
  constructor
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ L ∈ A, ∑ p ∈ S, (if p ∈ L then 1 else 0)
        = ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card := by
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.card_filter]
      _ = ∑ _L ∈ A, 4 := Finset.sum_congr rfl hcard4
      _ = 4 * A.card := by simp [Nat.mul_comm]
  · intro p hp
    let Ap := A.filter (fun L => p ∈ L)
    have hsub : Ap.biUnion (fun L => (S.filter (fun q => q ∈ L)).erase p) ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hqL
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqS).1⟩
    have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => (S.filter (fun q => q ∈ L)).erase p) := by
      intro L₁ hL₁ L₂ hL₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      apply hne
      obtain ⟨hqp, hq₁f⟩ := Finset.mem_erase.mp hq₁
      obtain ⟨_, hq₂f⟩ := Finset.mem_erase.mp hq₂
      obtain ⟨hL₁A, hpL₁⟩ := Finset.mem_filter.mp hL₁
      obtain ⟨hL₂A, hpL₂⟩ := Finset.mem_filter.mp hL₂
      rcases (hA L₁ hL₁A).1 with ⟨a₁, _, b₁, _, _, rfl⟩
      rcases (hA L₂ hL₂A).1 with ⟨a₂, _, b₂, _, _, rfl⟩
      have h1 := line_eq_of_mem_pair hqp.symm hpL₁ (Finset.mem_filter.mp hq₁f).2
      have h2 := line_eq_of_mem_pair hqp.symm hpL₂ (Finset.mem_filter.mp hq₂f).2
      rw [← h1, ← h2]
    have hbi : (Ap.biUnion (fun L => (S.filter (fun q => q ∈ L)).erase p)).card = 3 * Ap.card := by
      rw [Finset.card_biUnion hdisj]
      calc ∑ L ∈ Ap, ((S.filter (fun q => q ∈ L)).erase p).card
          = ∑ _L ∈ Ap, 3 := Finset.sum_congr rfl fun L hL => by
            obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
            have hp_in : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
            rw [Finset.card_erase_of_mem hp_in, hcard4 L hLA]
        _ = 3 * Ap.card := by simp [Nat.mul_comm]
    have hle := Finset.card_le_card hsub
    rw [hbi, Finset.card_erase_of_mem hp] at hle
    exact hle
