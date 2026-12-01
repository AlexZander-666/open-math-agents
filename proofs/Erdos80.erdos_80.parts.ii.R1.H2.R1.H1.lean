import OMAReductions.R_Erdos80_erdos_80_parts_ii_R1_H2_R1

-- Step Erdos80.erdos_80.parts.ii.R1.H2.R1.H1.
-- Credit: @AlexZander-666
-- Original proof. License: Apache-2.0.

open Erdos80 Filter SimpleGraph Asymptotics

theorem OMA.solution : OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1.H1 := by
  classical
  intro h c hc hc'
  obtain ⟨M, _, hN⟩ := h c hc hc'
  refine Asymptotics.isBigO_iff.2 ⟨(M : ℝ) * Real.log 2, ?_⟩
  filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnonempty :
      {m : ℕ | ∃ G : SimpleGraph (Fin n), Admissible c G ∧ bookNumber G = m}.Nonempty := by
    obtain ⟨G, d, hG⟩ := hn.1
    have hd : d = (fun a b => Classical.propDecidable (G.Adj a b)) :=
      Subsingleton.elim _ _
    cases hd
    exact ⟨bookNumber G, G, hG, rfl⟩
  obtain ⟨G, hG, hmin⟩ := csInf_mem hnonempty
  have hmin' : bookNumber G = f c n := hmin
  have hpow := hn.2 G hG
  rw [hmin'] at hpow
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hreal : (n : ℝ) < (2 : ℝ) ^ (M * f c n) := by exact_mod_cast hpow
  have hlog := (Real.log_lt_log hn0 hreal).le
  rw [Real.log_pow, Nat.cast_mul] at hlog
  simpa only [Real.norm_of_nonneg (Real.log_natCast_nonneg n),
    Real.norm_natCast, mul_assoc, mul_comm, mul_left_comm] using hlog
