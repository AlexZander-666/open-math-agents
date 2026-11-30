import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R1

/-!
Shorter proof of the already merged rainbow-secant bound.
Source: proofs/Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H4.R1.H2.lean
https://github.com/lefttosolve2/open-math-agents/blob/201378334292b0c2fad74a7d78169e696841fbd3/proofs/Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H4.R1.H2.lean
Original source license: Apache-2.0.
The proof uses surjectivity of the secant map and Mathlib affine-span uniqueness.
-/

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R1.H2 := by
  classical
  intro V X Y G hdisj hG
  apply Finset.card_le_card_of_surjOn (fun z : ℝ² × ℝ² => line[ℝ, z.1, z.2])
  intro L hL
  obtain ⟨hfour, ⟨x, hx, hxL⟩, ⟨y, hy, hyL⟩⟩ := hG L hL
  have hxy : x ≠ y := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj hx hy
  obtain ⟨a, _, b, _, _, rfl⟩ := hfour.1
  have e := affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hxy
  exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, e.symm ▸ hL⟩, e⟩
