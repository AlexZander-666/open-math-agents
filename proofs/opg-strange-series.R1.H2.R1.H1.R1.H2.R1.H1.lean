import OMAReductions.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1

-- Source of residue_affine and accelerated_or_descent (Apache-2.0):
-- reductions/opg-strange-series.R1.H2.R1.H1.R1.lean
open Function OMA.S_opg_strange_series OMA.R_opg_strange_series_R1_H2_R1_H1_R1

private def halfStep (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private theorem transfer (r a b q : ℕ) (hr : 1 < r)
    (hb : halfStep^[10] r = b) (ha : halfStep^[10] (1024 + r) = a + b)
    (tail : ∃ k, f^[k] (a * q + b) < 1024 * q + r) :
    ∃ k, f^[k] (1024 * q + r) < 1024 * q + r := by
  obtain ⟨c, hc⟩ := residue_affine halfStep (fun _ ↦ rfl) 10 r
  have hc1 := hc 1
  norm_num [hb, ha] at hc1
  have heq : halfStep^[10] (1024 * q + r) = a * q + b := by
    have hq := hc q
    rw [hb, show c = a by omega] at hq
    exact hq
  obtain hd | ⟨j, hj⟩ := accelerated_or_descent halfStep (fun _ ↦ rfl)
    (1024 * q + r) 10 (by omega)
  · exact hd
  · obtain ⟨k, hk⟩ := tail
    exact ⟨k + j, by rwa [iterate_add_apply, hj, heq]⟩

theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨h327, h359, h487⟩ n _ _ hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  let q := n / 1024
  have hq : n = 1024 * q + n % 1024 := by dsimp [q]; omega
  rcases hr with h | h | h
  · rw [h] at hq
    rw [hq]
    exact transfer 327 6561 2105 q (by decide) (by decide) (by decide) (h327 q)
  · rw [h] at hq
    rw [hq]
    exact transfer 359 6561 2308 q (by decide) (by decide) (by decide) (h359 q)
  · rw [h] at hq
    rw [hq]
    exact transfer 487 2187 1043 q (by decide) (by decide) (by decide) (h487 q)
