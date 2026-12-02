import OMAReductions.R_erdos_132_R1_H2_R2

/-!
Finite endpoint and circle-fiber estimates for line-covered point sets.

Reduction source: erdos-132.R1.H2.R2, open-math-agents main,
Apache-2.0. The proof uses the largest L realized distances.
-/

open Finset
open scoped Classical BigOperators

private abbrev RLPoint := EuclideanSpace ℝ (Fin 2)

private lemma rlTop {α : Type*} [LinearOrder α]
    (n : ℕ) (s : Finset α) (hn : n ≤ s.card) :
    ∃ t : Finset α, t ⊆ s ∧ t.card = n ∧
      ∀ x ∈ s, x ∉ t → ∀ y ∈ t, x < y := by
  classical
  induction n generalizing s with
  | zero =>
      exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ n ih =>
      have hs : s.Nonempty := Finset.card_pos.mp (by omega)
      let a := s.max' hs
      have ha : a ∈ s := s.max'_mem hs
      have hn' : n ≤ (s.erase a).card := by
        rw [Finset.card_erase_of_mem ha]
        omega
      obtain ⟨t, ht, htc, hord⟩ := ih (s.erase a) hn'
      have hat : a ∉ t := by
        intro h
        exact (Finset.mem_erase.mp (ht h)).1 rfl
      refine ⟨insert a t, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · simpa [h] using ha
        · exact (Finset.mem_erase.mp (ht h)).2
      · rw [Finset.card_insert_of_notMem hat, htc]
      · intro x hx hxout y hy
        have hxa : x ≠ a := by
          intro he
          exact hxout (Finset.mem_insert.mpr (Or.inl he))
        have hxt : x ∉ t := by
          intro he
          exact hxout (Finset.mem_insert.mpr (Or.inr he))
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact lt_of_le_of_ne (s.le_max' x hx) hxa
        · exact hord x
            (Finset.mem_erase.mpr ⟨hxa, hx⟩) hxt y hy

private lemma rlParam (s : Finset RLPoint)
    (hc : Collinear ℝ (s : Set RLPoint)) :
    ∃ a v : RLPoint, ∃ f : RLPoint → ℝ,
      ∀ x ∈ s, x = f x • v + a := by
  classical
  obtain ⟨a, v, hv⟩ :=
    (collinear_iff_exists_forall_eq_smul_vadd
      (k := ℝ) (V := RLPoint) (s : Set RLPoint)).mp hc
  have hex : ∀ x : RLPoint, ∃ r : ℝ,
      x ∈ s → x = r • v + a := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨r, hr⟩ := hv x hx
      change x = r • v + a at hr
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose f hf using hex
  exact ⟨a, v, f, hf⟩

private lemma rlParamInj
    {s : Finset RLPoint} {a v : RLPoint}
    {f : RLPoint → ℝ}
    (hf : ∀ x ∈ s, x = f x • v + a) :
    Set.InjOn f (s : Set RLPoint) := by
  intro x hx z hz he
  calc
    x = f x • v + a := hf x hx
    _ = f z • v + a := by rw [he]
    _ = z := (hf z hz).symm

private lemma rlZeroCard
    {s : Finset RLPoint} {a v : RLPoint}
    {f : RLPoint → ℝ}
    (hf : ∀ x ∈ s, x = f x • v + a)
    (hv : v = 0) :
    s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx z hz
  have hx' : x = a := by simpa [hv] using hf x hx
  have hz' : z = a := by simpa [hv] using hf z hz
  exact hx'.trans hz'.symm

private lemma rlSquare (a v y : RLPoint) (r : ℝ) :
    dist (r • v + a) y ^ 2 =
      ‖v‖ ^ 2 * r ^ 2 +
      (2 * inner ℝ v (a - y)) * r +
      ‖a - y‖ ^ 2 := by
  rw [dist_eq_norm, add_sub_assoc, norm_add_sq_real,
    norm_smul, Real.norm_eq_abs, real_inner_smul_left,
    mul_pow, sq_abs]
  ring

private lemma rlRight
    {a v y : RLPoint} {t r s : ℝ}
    (hv : v ≠ 0)
    (ht : 0 ≤ 2 * ‖v‖ ^ 2 * t +
      2 * inner ℝ v (a - y))
    (htr : t ≤ r) (hrs : r < s) :
    dist (r • v + a) y < dist (s • v + a) y := by
  have hvp : 0 < ‖v‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hv) 2
  have hm := mul_nonneg
    (show 0 ≤ 2 * ‖v‖ ^ 2 by positivity)
    (sub_nonneg.mpr htr)
  have hr : 0 ≤ 2 * ‖v‖ ^ 2 * r +
      2 * inner ℝ v (a - y) := by
    nlinarith only [ht, hm]
  have hp : 0 < ‖v‖ ^ 2 * (s - r) ^ 2 :=
    mul_pos hvp (pow_pos (sub_pos.mpr hrs) 2)
  have hq := mul_nonneg
    (sub_nonneg.mpr hrs.le) hr
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  rw [rlSquare, rlSquare]
  nlinarith only [hp, hq]

private lemma rlLeft
    {a v y : RLPoint} {t r s : ℝ}
    (hv : v ≠ 0)
    (ht : 2 * ‖v‖ ^ 2 * t +
      2 * inner ℝ v (a - y) ≤ 0)
    (hst : s ≤ t) (hrs : r < s) :
    dist (s • v + a) y < dist (r • v + a) y := by
  have hvp : 0 < ‖v‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hv) 2
  have hm := mul_nonneg
    (show 0 ≤ 2 * ‖v‖ ^ 2 by positivity)
    (sub_nonneg.mpr hst)
  have hs : 2 * ‖v‖ ^ 2 * s +
      2 * inner ℝ v (a - y) ≤ 0 := by
    nlinarith only [ht, hm]
  have hp : 0 < ‖v‖ ^ 2 * (s - r) ^ 2 :=
    mul_pos hvp (pow_pos (sub_pos.mpr hrs) 2)
  have hq := mul_nonneg
    (sub_nonneg.mpr hrs.le) (neg_nonneg.mpr hs)
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  rw [rlSquare, rlSquare]
  nlinarith only [hp, hq]

private lemma rlCircleCard
    (s : Finset RLPoint)
    (hc : Collinear ℝ (s : Set RLPoint))
    (y : RLPoint) (d : ℝ) :
    (s.filter (fun x => dist x y = d)).card ≤ 2 := by
  classical
  obtain ⟨a, v, f, hf⟩ := rlParam s hc
  by_cases hv : v = 0
  · have h := rlZeroCard hf hv
    have h' := Finset.card_filter_le s (fun x => dist x y = d)
    omega
  have hinj := rlParamInj hf
  let W := s.filter (fun x => dist x y = d)
  let p : RLPoint → Prop := fun x =>
    0 ≤ 2 * ‖v‖ ^ 2 * f x + 2 * inner ℝ v (a - y)
  let U := W.filter p
  let V := W.filter (fun x => ¬ p x)
  have hU : U.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx z hz
    have hx' : x ∈ W ∧ p x := Finset.mem_filter.mp hx
    have hz' : z ∈ W ∧ p z := Finset.mem_filter.mp hz
    have hxs : x ∈ s ∧ dist x y = d :=
      Finset.mem_filter.mp hx'.1
    have hzs : z ∈ s ∧ dist z y = d :=
      Finset.mem_filter.mp hz'.1
    apply hinj hxs.1 hzs.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := rlRight (a := a) (y := y)
        (t := f x) hv hx'.2 le_rfl hlt
      rw [← hf x hxs.1, ← hf z hzs.1,
        hxs.2, hzs.2] at h
      exact (lt_irrefl d) h
    · have h := rlRight (a := a) (y := y)
        (t := f z) hv hz'.2 le_rfl hlt
      rw [← hf z hzs.1, ← hf x hxs.1,
        hzs.2, hxs.2] at h
      exact (lt_irrefl d) h
  have hV : V.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx z hz
    have hx' : x ∈ W ∧ ¬ p x := Finset.mem_filter.mp hx
    have hz' : z ∈ W ∧ ¬ p z := Finset.mem_filter.mp hz
    have hxs : x ∈ s ∧ dist x y = d :=
      Finset.mem_filter.mp hx'.1
    have hzs : z ∈ s ∧ dist z y = d :=
      Finset.mem_filter.mp hz'.1
    have hxp : 2 * ‖v‖ ^ 2 * f x +
        2 * inner ℝ v (a - y) ≤ 0 := by
      exact le_of_lt (lt_of_not_ge hx'.2)
    have hzp : 2 * ‖v‖ ^ 2 * f z +
        2 * inner ℝ v (a - y) ≤ 0 := by
      exact le_of_lt (lt_of_not_ge hz'.2)
    apply hinj hxs.1 hzs.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := rlLeft (a := a) (y := y)
        (t := f z) hv hzp le_rfl hlt
      rw [← hf z hzs.1, ← hf x hxs.1,
        hzs.2, hxs.2] at h
      exact (lt_irrefl d) h
    · have h := rlLeft (a := a) (y := y)
        (t := f x) hv hxp le_rfl hlt
      rw [← hf x hxs.1, ← hf z hzs.1,
        hxs.2, hzs.2] at h
      exact (lt_irrefl d) h
  have hsum : U.card + V.card = W.card :=
    Finset.card_filter_add_card_filter_not (s := W) p
  change W.card ≤ 2
  omega

set_option maxHeartbeats 3000000 in
private lemma rlActiveCard
    (A s : Finset RLPoint) (T : Finset ℝ) (L : ℕ)
    (hs : s ⊆ A)
    (hc : Collinear ℝ (s : Set RLPoint))
    (hL : 0 < L) (hTc : T.card = L)
    (htop : ∀ x ∈ A.offDiag.image (fun p => dist p.1 p.2),
      x ∉ T → ∀ y ∈ T, x < y) :
    (s.filter (fun x => ∃ y ∈ A, dist x y ∈ T)).card
      ≤ 2 * L := by
  classical
  let E := s.filter (fun x => ∃ y ∈ A, dist x y ∈ T)
  change E.card ≤ 2 * L
  have hEs : E.card ≤ s.card := Finset.card_filter_le _ _
  by_cases hsmall : s.card ≤ L
  · omega
  obtain ⟨a, v, f, hf⟩ := rlParam s hc
  by_cases hv : v = 0
  · have h := rlZeroCard hf hv
    omega
  have hinj := rlParamInj hf
  have hwidth : L ≤ (s.image f).card := by
    rw [Finset.card_image_of_injOn hinj]
    omega
  obtain ⟨hi, hhi, hhic, hhigh⟩ :=
    rlTop L (s.image f) hwidth
  have hlowExists :
      ∃ lo : Finset ℝ, lo ⊆ s.image f ∧ lo.card = L ∧
        ∀ x ∈ s.image f, x ∉ lo → ∀ y ∈ lo, y < x :=
    rlTop (α := ℝᵒᵈ) L (s.image f) hwidth
  obtain ⟨lo, hlo, hloc, hlow⟩ := hlowExists
  have hmaps : Set.MapsTo f (E : Set RLPoint)
      (↑(hi ∪ lo) : Set ℝ) := by
    intro x hx
    have hx' : x ∈ s ∧ ∃ y ∈ A, dist x y ∈ T :=
      Finset.mem_filter.mp hx
    obtain ⟨hxs, y, hy, hd⟩ := hx'
    have hfx : f x ∈ s.image f :=
      Finset.mem_image.mpr ⟨x, hxs, rfl⟩
    change f x ∈ hi ∪ lo
    by_contra hn
    have hnhi : f x ∉ hi := by
      intro h
      exact hn (Finset.mem_union_left _ h)
    have hnlo : f x ∉ lo := by
      intro h
      exact hn (Finset.mem_union_right _ h)
    have hfarHi (r : ℝ) (hr : r ∈ hi) :
        f x < r :=
      hhigh (f x) hfx hnhi r hr
    have hfarLo (r : ℝ) (hr : r ∈ lo) :
        r < f x :=
      hlow (f x) hfx hnlo r hr
    let g : ℝ → ℝ := fun r => dist (r • v + a) y
    have hg : g (f x) = dist x y := by
      dsimp [g]
      rw [← hf x hxs]
    have hpack (U : Finset ℝ)
        (hUs : U ⊆ s.image f)
        (hUc : U.card = L)
        (hbig : ∀ r ∈ U, dist x y < g r)
        (hginj : Set.InjOn g (U : Set ℝ)) : False := by
      have hmap : Set.MapsTo g (U : Set ℝ)
          (↑(T.erase (dist x y)) : Set ℝ) := by
        intro r hr
        have hr' : r ∈ U := hr
        obtain ⟨z, hz, hzr⟩ :=
          Finset.mem_image.mp (hUs hr')
        have he : g r = dist z y := by
          dsimp [g]
          rw [← hzr, ← hf z hz]
        have hpos : 0 < g r :=
          lt_of_le_of_lt dist_nonneg (hbig r hr')
        have hne : z ≠ y := by
          intro hzy
          rw [he, hzy, dist_self] at hpos
          exact (lt_irrefl (0 : ℝ)) hpos
        have hreal :
            g r ∈ A.offDiag.image (fun p => dist p.1 p.2) := by
          rw [he]
          exact Finset.mem_image.mpr
            ⟨(z, y), Finset.mem_offDiag.mpr
              ⟨hs hz, hy, hne⟩, rfl⟩
        change g r ∈ T.erase (dist x y)
        refine Finset.mem_erase.mpr
          ⟨ne_of_gt (hbig r hr'), ?_⟩
        by_contra hnot
        exact (not_lt_of_ge (hbig r hr').le)
          (htop (g r) hreal hnot (dist x y) hd)
      have hcount := Finset.card_le_card_of_injOn
        g hmap hginj
      rw [hUc, Finset.card_erase_of_mem hd, hTc] at hcount
      omega
    by_cases hsign : 0 ≤ 2 * ‖v‖ ^ 2 * f x +
        2 * inner ℝ v (a - y)
    · apply hpack hi hhi hhic
      · intro r hr
        calc
          dist x y = g (f x) := hg.symm
          _ < g r := rlRight (a := a) (y := y)
            (t := f x) hv hsign le_rfl (hfarHi r hr)
      · intro r hr q hq he
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h := rlRight (a := a) (y := y)
            (t := f x) hv hsign (hfarHi r hr).le hlt
          exact (ne_of_lt h) he
        · have h := rlRight (a := a) (y := y)
            (t := f x) hv hsign (hfarHi q hq).le hlt
          exact (ne_of_lt h) he.symm
    · have hsign' : 2 * ‖v‖ ^ 2 * f x +
          2 * inner ℝ v (a - y) ≤ 0 :=
        le_of_lt (lt_of_not_ge hsign)
      apply hpack lo hlo hloc
      · intro r hr
        calc
          dist x y = g (f x) := hg.symm
          _ < g r := rlLeft (a := a) (y := y)
            (t := f x) hv hsign' le_rfl (hfarLo r hr)
      · intro r hr q hq he
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h := rlLeft (a := a) (y := y)
            (t := f x) hv hsign' (hfarLo q hq).le hlt
          exact (ne_of_lt h) he.symm
        · have h := rlLeft (a := a) (y := y)
            (t := f x) hv hsign' (hfarLo r hr).le hlt
          exact (ne_of_lt h) he
  have hEinj : Set.InjOn f (E : Set RLPoint) := by
    intro x hx z hz he
    exact hinj (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hz).1 he
  calc
    E.card ≤ (hi ∪ lo).card :=
      Finset.card_le_card_of_injOn f hmaps hEinj
    _ ≤ hi.card + lo.card := Finset.card_union_le _ _
    _ = 2 * L := by omega

private lemma rlUnionBound
    {α β : Type*} [DecidableEq β]
    (s : Finset α) (F : α → Finset β) (M : ℕ)
    (hF : ∀ x ∈ s, (F x).card ≤ M) :
    (s.biUnion F).card ≤ s.card * M := by
  calc
    (s.biUnion F).card ≤ ∑ x ∈ s, (F x).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ s, M := Finset.sum_le_sum hF
    _ = s.card * M := by simp

private lemma rlImageUnionBound
    {α β γ : Type*} [DecidableEq γ]
    (s : Finset α) (F : α → Finset β)
    (G : α → β → γ) (M : ℕ)
    (hF : ∀ x ∈ s, (F x).card ≤ M) :
    (s.biUnion (fun x => (F x).image (G x))).card
      ≤ s.card * M := by
  apply rlUnionBound
  intro x hx
  exact Finset.card_image_le.trans (hF x hx)

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_erdos_132_R1_H2_R2.H1 := by
  classical
  unfold OMA.R_erdos_132_R1_H2_R2.H1
  intro A B C hBA hC hcov hcol L hL
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  obtain ⟨T, hTD, hTc, htop⟩ := rlTop L D hL
  refine ⟨T, hTD, hTc, ?_⟩
  by_cases hzero : L = 0
  · have he : T = ∅ :=
      Finset.card_eq_zero.mp (hTc.trans hzero)
    simp [he]
  have hLp : 0 < L := Nat.pos_of_ne_zero hzero
  let S : Finset RLPoint → Finset RLPoint :=
    fun l => B ∩ l
  have hSsub (l : Finset RLPoint) : S l ⊆ A := by
    intro x hx
    exact hBA (Finset.mem_inter.mp hx).1
  have hScol (l : Finset RLPoint) (hl : l ∈ C) :
      Collinear ℝ (S l : Set RLPoint) := by
    obtain ⟨a, v, hv⟩ :=
      (collinear_iff_exists_forall_eq_smul_vadd
        (k := ℝ) (V := RLPoint) (l : Set RLPoint)).mp
        (hcol l hl)
    apply (collinear_iff_exists_forall_eq_smul_vadd
      (k := ℝ) (V := RLPoint) (S l : Set RLPoint)).mpr
    refine ⟨a, v, ?_⟩
    intro x hx
    have hx' : x ∈ B ∩ l := hx
    have hxl : x ∈ l := (Finset.mem_inter.mp hx').2
    exact hv x hxl
  have hcoverB (x : RLPoint) (hx : x ∈ B) :
      ∃ l ∈ C, x ∈ S l := by
    obtain ⟨l, hl, hxl⟩ :=
      Finset.mem_biUnion.mp (hcov hx)
    exact ⟨l, hl, Finset.mem_inter.mpr ⟨hx, hxl⟩⟩
  let E := B.filter (fun x => ∃ y ∈ A, dist x y ∈ T)
  have hEsub : E ⊆ C.biUnion (fun l =>
      (S l).filter (fun x => ∃ y ∈ A, dist x y ∈ T)) := by
    intro x hx
    have hx' : x ∈ B ∧ ∃ y ∈ A, dist x y ∈ T :=
      Finset.mem_filter.mp hx
    obtain ⟨l, hl, hxl⟩ := hcoverB x hx'.1
    exact Finset.mem_biUnion.mpr
      ⟨l, hl, Finset.mem_filter.mpr ⟨hxl, hx'.2⟩⟩
  have hEcard : E.card ≤ C.card * (2 * L) := by
    apply (Finset.card_le_card hEsub).trans
    apply rlUnionBound
    intro l hl
    exact rlActiveCard A (S l) T L
      (hSsub l) (hScol l hl) hLp hTc htop
  intro d hd
  let F : RLPoint → Finset RLPoint :=
    fun y => B.filter (fun x => dist x y = d)
  have hF (y : RLPoint) : (F y).card ≤ C.card * 2 := by
    have hsub : F y ⊆ C.biUnion
        (fun l => (S l).filter (fun x => dist x y = d)) := by
      intro x hx
      have hx' : x ∈ B ∧ dist x y = d :=
        Finset.mem_filter.mp hx
      obtain ⟨l, hl, hxl⟩ := hcoverB x hx'.1
      exact Finset.mem_biUnion.mpr
        ⟨l, hl, Finset.mem_filter.mpr ⟨hxl, hx'.2⟩⟩
    apply (Finset.card_le_card hsub).trans
    apply rlUnionBound
    intro l hl
    exact rlCircleCard (S l) (hScol l hl) y d
  let O := A \ B
  let U1 := E.biUnion
    (fun x => (F x).image (fun y => (x, y)))
  let U2 := O.biUnion
    (fun y => (F y).image (fun x => (x, y)))
  let U3 := O.biUnion
    (fun x => (F x).image (fun y => (x, y)))
  let U4 := O.offDiag.filter (fun p => dist p.1 p.2 = d)
  have hU1 : U1.card ≤ 4 * L * C.card ^ 2 := by
    calc
      U1.card ≤ E.card * (C.card * 2) :=
        rlImageUnionBound E F
          (fun x y => (x, y)) (C.card * 2)
          (fun x _ => hF x)
      _ ≤ (C.card * (2 * L)) * (C.card * 2) :=
        Nat.mul_le_mul_right _ hEcard
      _ = 4 * L * C.card ^ 2 := by ring
  have hU2 : U2.card ≤ O.card * (C.card * 2) :=
    rlImageUnionBound O F
      (fun y x => (x, y)) (C.card * 2)
      (fun y _ => hF y)
  have hU3 : U3.card ≤ O.card * (C.card * 2) :=
    rlImageUnionBound O F
      (fun x y => (x, y)) (C.card * 2)
      (fun x _ => hF x)
  have hcover :
      A.offDiag.filter (fun p => dist p.1 p.2 = d)
        ⊆ ((U1 ∪ U2) ∪ U3) ∪ U4 := by
    intro p hp
    rcases p with ⟨x, y⟩
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨hx, hy, hxy⟩ :=
      Finset.mem_offDiag.mp hp'.1
    have hdist : dist x y = d := hp'.2
    have hdist' : dist y x = d := by
      rw [dist_comm, hdist]
    by_cases hxb : x ∈ B
    · by_cases hyb : y ∈ B
      · have hxe : x ∈ E := by
          apply Finset.mem_filter.mpr
          refine ⟨hxb, y, hy, ?_⟩
          rwa [hdist]
        have hyf : y ∈ F x :=
          Finset.mem_filter.mpr ⟨hyb, hdist'⟩
        have hu : (x, y) ∈ U1 := by
          apply Finset.mem_biUnion.mpr
          exact ⟨x, hxe,
            Finset.mem_image.mpr ⟨y, hyf, rfl⟩⟩
        exact Finset.mem_union_left _
          (Finset.mem_union_left _
            (Finset.mem_union_left _ hu))
      · have hyo : y ∈ O :=
          Finset.mem_sdiff.mpr ⟨hy, hyb⟩
        have hxf : x ∈ F y :=
          Finset.mem_filter.mpr ⟨hxb, hdist⟩
        have hu : (x, y) ∈ U2 := by
          apply Finset.mem_biUnion.mpr
          exact ⟨y, hyo,
            Finset.mem_image.mpr ⟨x, hxf, rfl⟩⟩
        exact Finset.mem_union_left _
          (Finset.mem_union_left _
            (Finset.mem_union_right _ hu))
    · have hxo : x ∈ O :=
        Finset.mem_sdiff.mpr ⟨hx, hxb⟩
      by_cases hyb : y ∈ B
      · have hyf : y ∈ F x :=
          Finset.mem_filter.mpr ⟨hyb, hdist'⟩
        have hu : (x, y) ∈ U3 := by
          apply Finset.mem_biUnion.mpr
          exact ⟨x, hxo,
            Finset.mem_image.mpr ⟨y, hyf, rfl⟩⟩
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ hu)
      · have hyo : y ∈ O :=
          Finset.mem_sdiff.mpr ⟨hy, hyb⟩
        have hu : (x, y) ∈ U4 :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_offDiag.mpr ⟨hxo, hyo, hxy⟩,
              hdist⟩
        exact Finset.mem_union_right _ hu
  calc
    (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card
        ≤ (((U1 ∪ U2) ∪ U3) ∪ U4).card :=
      Finset.card_le_card hcover
    _ ≤ U1.card + U2.card + U3.card + U4.card := by
      have h12 := Finset.card_union_le U1 U2
      have h123 := Finset.card_union_le (U1 ∪ U2) U3
      have h1234 :=
        Finset.card_union_le ((U1 ∪ U2) ∪ U3) U4
      omega
    _ ≤ 4 * L * C.card ^ 2 +
        O.card * (C.card * 2) +
        O.card * (C.card * 2) + U4.card :=
      Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add hU1 hU2) hU3) _
    _ = 4 * L * C.card ^ 2 +
        4 * C.card * (A \ B).card +
        ((A \ B).offDiag.filter
          (fun p => dist p.1 p.2 = d)).card := by
      change 4 * L * C.card ^ 2 +
        O.card * (C.card * 2) +
        O.card * (C.card * 2) + U4.card =
        4 * L * C.card ^ 2 +
        4 * C.card * O.card + U4.card
      ring
