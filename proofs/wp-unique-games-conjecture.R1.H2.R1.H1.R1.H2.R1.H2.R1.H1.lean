import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro amplify
  dsimp only
  intro ε δ hε _ hδ _
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hε hδ)
  have hsmall : 1 / ((m : ℝ) + 3) ≤ min ε δ :=
    (one_div_le_one_div_of_le (by positivity : 0 < (m : ℝ) + 1) (by linarith)).trans hm.le
  obtain ⟨r, hr⟩ := amplify m
  refine ⟨1 / ((r : ℚ) + 1), by positivity, ?_⟩
  intro q s _ hs c
  have hq : q = 2 ^ s := by simpa [ZMod.card] using Fintype.card_congr c
  subst q
  obtain ⟨k, g, hg, hgap⟩ := hr s hs c
  refine ⟨k, g, hg, fun z ↦ ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨a, ha⟩ := (hgap z).1 (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add,
      Rat.cast_natCast] using h)
    exact ⟨a, (sub_le_sub_left (hsmall.trans (min_le_right _ _)) 1).trans ha⟩
  · exact fun h a ↦ ((hgap z).2 h a).trans (hsmall.trans (min_le_left _ _))
