import OMAReductions.R_OeisA55487_conjecture_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA55487_conjecture_R1_H1_R1_H2_R1.H1 :=
  fun split n hn hcom ↦
    match split n hn hcom with
    | ⟨a, _, hd, _, hp, hq⟩ =>
      ⟨2 * a, n.factorial / (2 * a), (Nat.mul_div_cancel' hd).symm, hp, hq⟩
