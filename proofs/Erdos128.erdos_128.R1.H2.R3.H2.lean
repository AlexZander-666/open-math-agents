import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3

/-!
Proof by the upstream two_mul_induce lemma.
Source: lefttosolve2/open-math-agents, reductions/Erdos128.erdos_128.R1.lean.
Credit: @ashnewmanjones. License: Apache-2.0.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3.H2 := by
  intro V _ _ G _ S
  exact OMA.R_Erdos128_erdos_128_R1.two_mul_induce G S
