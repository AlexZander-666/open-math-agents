import OMAReductions.R_oeis_a400984_R1

/-!
Source: open-math-agents main, reductions/oeis-a400984.R1.lean.
Original proof by RicoMinovo, licensed under Apache-2.0.
Reuse the already proved finite trajectory check.
-/

theorem OMA.solution : OMA.R_oeis_a400984_R1.H2 := by
  exact OMA.R_oeis_a400984_R1.h2_true
