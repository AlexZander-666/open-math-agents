import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2

/-!
SPDX-License-Identifier: Apache-2.0

Partition the canonical representatives into five blocks and choose a largest block.
The remainder map is injective on that block and supplies the required window.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2.H2 := by
  classical
  intro N hN A
  let : NeZero (4 * N + 1) := ⟨by omega⟩
  let f : ZMod (4 * N + 1) → ℕ := fun a => a.val / N
  have hf : ∀ a ∈ A, f a ∈ Finset.range 5 := by
    intro a _
    apply Finset.mem_range.mpr
    change a.val / N < 5
    apply (Nat.div_lt_iff_lt_mul hN).mpr
    have := ZMod.val_lt a
    omega
  let C (i : ℕ) := A.filter (fun a => f a = i)
  obtain ⟨i, _, hmax⟩ :=
    (Finset.range 5).exists_max_image (fun i => (C i).card) (by decide)
  have hc : A.card ≤ 5 * (C i).card := by
    simpa only [Finset.card_range, Nat.mul_comm] using
      Finset.card_le_mul_card_image_of_maps_to hf (C i).card hmax
  let B := (C i).image (fun a => a.val % N)
  have hcard : B.card = (C i).card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb hab
    apply ZMod.val_injective
    have ha' : a.val / N = i := (Finset.mem_filter.mp ha).2
    have hb' : b.val / N = i := (Finset.mem_filter.mp hb).2
    have ha'' := Nat.mod_add_div a.val N
    have hb'' := Nat.mod_add_div b.val N
    rw [ha'] at ha''
    rw [hb'] at hb''
    exact ha''.symm.trans ((congrArg (fun t : ℕ => t + N * i) hab).trans hb'')
  refine ⟨((i * N : ℕ) : ZMod (4 * N + 1)), B, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  · simpa only [hcard] using hc
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    have hi : a.val / N = i := (Finset.mem_filter.mp ha).2
    have he : i * N + a.val % N = a.val := by
      simpa [hi, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div a.val N
    rw [← Nat.cast_add, he, ZMod.natCast_zmod_val]
    exact (Finset.mem_filter.mp ha).1
