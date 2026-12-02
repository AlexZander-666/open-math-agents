import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1

/-! The first summand is at least eight and the second is positive. -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1.H1 := by
  intro a b p q ha hb _ _ _ _ hp _ _ _ _ _
  have h : 8 ≤ a ^ p := calc
    2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    _ ≤ a ^ p := Nat.pow_le_pow_left ha p
  have hpos : 0 < b ^ q := pow_pos (by omega) _
  omega
