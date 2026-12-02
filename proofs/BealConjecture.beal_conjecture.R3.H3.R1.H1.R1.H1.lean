import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib.NumberTheory.FLT.Three

/-! Multiplying by the cube of the linear-factor root gives a Fermat equation of degree three. -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H1 := by
  intro a b s t ha hb _ _ hs ht heq
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    omega
  apply fermatLastTheoremThree a b (t * s) ha.ne' hb.ne' (Nat.mul_ne_zero (by omega) hs0)
  have hd := (show Odd 3 by decide).nat_add_dvd_pow_add_pow a b
  calc
    a ^ 3 + b ^ 3 = ((a ^ 3 + b ^ 3) / (a + b)) * (a + b) := (Nat.div_mul_cancel hd).symm
    _ = (t * s) ^ 3 := by rw [heq, hs, mul_pow]
