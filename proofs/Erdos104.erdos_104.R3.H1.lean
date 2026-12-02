import OMAReductions.R_Erdos104_erdos_104_R3

/-!
Non-antipodal minimum-degree core extraction for Erdos problem 104.
The proof uses a diameter-pair bound and a maximal finite-set potential.
-/

open EuclideanGeometry Filter Asymptotics
open scoped Classical BigOperators

namespace OMA.R_Erdos104_erdos_104_R3

private def coreGood (P : Finset ℝ²) (c : ℝ²) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ d ∈ P,
    a ≠ b ∧ b ≠ d ∧ a ≠ d ∧
    dist a c = 1 ∧ dist b c = 1 ∧ dist d c = 1 ∧
    dist a b < 2 ∧ dist b d < 2 ∧ dist a d < 2

private theorem coreGood_mono
    {P Q : Finset ℝ²} {c : ℝ²}
    (hPQ : P ⊆ Q) (h : coreGood P c) :
    coreGood Q c := by
  unfold coreGood at h ⊢
  obtain ⟨a, ha, b, hb, d, hd,
    hab, hbd, had, ha1, hb1, hd1,
    hab2, hbd2, had2⟩ := h
  exact ⟨a, hPQ ha, b, hPQ hb, d, hPQ hd,
    hab, hbd, had, ha1, hb1, hd1,
    hab2, hbd2, had2⟩

private theorem core_two_centers
    (S : Finset ℝ²) (r : ℝ)
    {p q : ℝ²} (hpq : p ≠ q) :
    (S.filter (fun c =>
      dist p c = r ∧ dist q c = r)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc,
    hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  have hdim : Module.finrank ℝ ℝ² = 2 := by
    simp
  have hh :=
    EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (V := ℝ²) (P := ℝ²) hdim hpq hab
      ((dist_comm a p).trans ha'.1)
      ((dist_comm b p).trans hb'.1)
      ((dist_comm c p).trans hc'.1)
      ((dist_comm a q).trans ha'.2)
      ((dist_comm b q).trans hb'.2)
      ((dist_comm c q).trans hc'.2)
  rcases hh with hh | hh
  · exact hac hh.symm
  · exact hbc hh.symm

private theorem core_dist_sq (a b : ℝ²) :
    dist a b ^ 2 =
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private theorem core_diameter_coords
    {a b c : ℝ²}
    (hab : dist a b = 2)
    (hac : dist a c = 1)
    (hbc : dist b c = 1) :
    2 * c 0 = a 0 + b 0 ∧
    2 * c 1 = a 1 + b 1 := by
  have h1 := core_dist_sq a b
  have h2 := core_dist_sq a c
  have h3 := core_dist_sq b c
  rw [hab] at h1
  rw [hac] at h2
  rw [hbc] at h3
  have hz :
      (2 * c 0 - a 0 - b 0) ^ 2 +
      (2 * c 1 - a 1 - b 1) ^ 2 = 0 := by
    nlinarith only [h1, h2, h3]
  have hx : 2 * c 0 - a 0 - b 0 = 0 := by
    by_contra hn
    have hp := sq_pos_of_ne_zero hn
    nlinarith only [
      hz, hp, sq_nonneg (2 * c 1 - a 1 - b 1)]
  have hy : 2 * c 1 - a 1 - b 1 = 0 := by
    by_contra hn
    have hp := sq_pos_of_ne_zero hn
    nlinarith only [
      hz, hp, sq_nonneg (2 * c 0 - a 0 - b 0)]
  exact ⟨by linarith only [hx], by linarith only [hy]⟩

private theorem core_unique_diameter_center
    {a b c d : ℝ²}
    (hab : dist a b = 2)
    (hac : dist a c = 1)
    (hbc : dist b c = 1)
    (had : dist a d = 1)
    (hbd : dist b d = 1) :
    c = d := by
  have hc := core_diameter_coords hab hac hbc
  have hd := core_diameter_coords hab had hbd
  ext i
  fin_cases i
  · change c 0 = d 0
    linarith only [hc.1, hd.1]
  · change c 1 = d 1
    linarith only [hc.2, hd.2]

private theorem core_pair_cover
    (P C : Finset ℝ²)
    (T : ℝ² → Finset ℝ²)
    (k : ℕ)
    (hcover : ∀ c ∈ C,
      ∃ p ∈ P, ∃ q ∈ T p,
        dist p c = 1 ∧ dist q c = 1)
    (hpair : ∀ p ∈ P, ∀ q ∈ T p,
      (C.filter (fun c =>
        dist p c = 1 ∧ dist q c = 1)).card ≤ k) :
    C.card ≤ ∑ p ∈ P, k * (T p).card := by
  classical
  let F : ℝ² → ℝ² → Finset ℝ² :=
    fun p q => C.filter
      (fun c => dist p c = 1 ∧ dist q c = 1)
  let G : ℝ² → Finset ℝ² :=
    fun p => (T p).biUnion (F p)
  have hsub : C ⊆ P.biUnion G := by
    intro c hc
    obtain ⟨p, hp, q, hq, hpc, hqc⟩ :=
      hcover c hc
    have hcF : c ∈ F p q :=
      Finset.mem_filter.mpr ⟨hc, hpc, hqc⟩
    have hcG : c ∈ G p :=
      Finset.mem_biUnion.mpr ⟨q, hq, hcF⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, hcG⟩
  calc
    C.card ≤ (P.biUnion G).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, (G p).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, k * (T p).card := by
      apply Finset.sum_le_sum
      intro p hp
      calc
        (G p).card ≤ ∑ q ∈ T p, (F p q).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ q ∈ T p, k := by
          apply Finset.sum_le_sum
          intro q hq
          exact hpair p hp q hq
        _ = k * (T p).card := by
          simp [Nat.mul_comm]

set_option maxHeartbeats 1500000 in
private theorem core_diameter_bound
    (P : Finset ℝ²) :
    (∑ p ∈ P,
      ((P.filter (fun q => dist q p = 2)).card : ℝ)) ^ 2
      ≤ 3 * (P.card : ℝ) ^ 3 := by
  classical
  let b : ℝ² → ℝ² → ℝ :=
    fun p q => if dist q p = 2 then 1 else 0
  let d : ℝ² → ℝ :=
    fun p => ∑ q ∈ P, b p q
  have hd (p : ℝ²) :
      d p = ((P.filter (fun q =>
        dist q p = 2)).card : ℝ) := by
    exact Finset.sum_boole _ _
  have hbc (q r : ℝ²) :
      (∑ p ∈ P, b p q * b p r) =
        ((P.filter (fun p =>
          dist q p = 2 ∧ dist r p = 2)).card : ℝ) := by
    calc
      (∑ p ∈ P, b p q * b p r) =
          ∑ p ∈ P,
            (if dist q p = 2 ∧ dist r p = 2
              then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hq : dist q p = 2 <;>
          by_cases hr : dist r p = 2 <;>
          simp [b, hq, hr]
      _ = _ := Finset.sum_boole _ _
  have hs :
      (∑ p ∈ P, d p ^ 2) =
        ∑ q ∈ P, ∑ r ∈ P, ∑ p ∈ P,
          b p q * b p r := by
    calc
      (∑ p ∈ P, d p ^ 2) =
          ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P,
            b p q * b p r := by
        apply Finset.sum_congr rfl
        intro p hp
        dsimp [d]
        rw [pow_two, Finset.sum_mul_sum]
      _ = ∑ q ∈ P, ∑ p ∈ P, ∑ r ∈ P,
          b p q * b p r := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q hq
        exact Finset.sum_comm
  have hr (q : ℝ²) (hq : q ∈ P) :
      (∑ r ∈ P, ∑ p ∈ P, b p q * b p r) ≤
        3 * (P.card : ℝ) := by
    calc
      (∑ r ∈ P, ∑ p ∈ P, b p q * b p r) ≤
          ∑ r ∈ P,
            (2 + if r = q then (P.card : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro r hr
        rw [hbc]
        by_cases h : r = q
        · rw [if_pos h]
          have hn :
              (P.filter (fun p =>
                dist q p = 2 ∧ dist r p = 2)).card
                ≤ P.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have hn' :
              ((P.filter (fun p =>
                dist q p = 2 ∧ dist r p = 2)).card : ℝ)
                ≤ (P.card : ℝ) := by
            exact_mod_cast hn
          linarith only [hn']
        · rw [if_neg h, add_zero]
          have hqr : q ≠ r := by
            intro heq
            exact h heq.symm
          exact_mod_cast
            (core_two_centers P 2 hqr)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [hq, nsmul_eq_mul] <;> ring
  have hsq :
      (∑ p ∈ P, d p ^ 2) ≤
        3 * (P.card : ℝ) ^ 2 := by
    rw [hs]
    calc
      (∑ q ∈ P, ∑ r ∈ P, ∑ p ∈ P,
          b p q * b p r) ≤
          ∑ q ∈ P, 3 * (P.card : ℝ) :=
        Finset.sum_le_sum hr
      _ = _ := by
        simp [nsmul_eq_mul, pow_two] <;> ring
  have hh :
      (∑ p ∈ P, d p) ^ 2 ≤
        (P.card : ℝ) * (∑ p ∈ P, d p ^ 2) := by
    simpa using
      Finset.sum_mul_sq_le_sq_mul_sq P
        (fun _ : ℝ² => (1 : ℝ)) d
  calc
    (∑ p ∈ P,
        ((P.filter (fun q =>
          dist q p = 2)).card : ℝ)) ^ 2 =
        (∑ p ∈ P, d p) ^ 2 := by
      simp_rw [hd]
    _ ≤ (P.card : ℝ) * (∑ p ∈ P, d p ^ 2) := hh
    _ ≤ (P.card : ℝ) *
        (3 * (P.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem core_centers
    (P : Finset ℝ²)
    (hpos : 0 < Erdos104.unitCircleCount P) :
    ∃ C : Finset ℝ²,
      C.card = Erdos104.unitCircleCount P ∧
      ∀ c ∈ C,
        3 ≤ (P.filter (fun p => dist p c = 1)).card := by
  classical
  let S : Set (Sphere ℝ²) :=
    {s | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}
  have hS : 0 < S.ncard := hpos
  have hf : S.Finite := Set.finite_of_ncard_pos hS
  let T : Finset (Sphere ℝ²) := hf.toFinset
  have hmem (s : Sphere ℝ²) (hs : s ∈ T) :
      s.radius = 1 ∧
        3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard :=
    hf.mem_toFinset.mp hs
  refine ⟨T.image Sphere.center, ?_, ?_⟩
  · have hinj :
        Set.InjOn (Sphere.center : Sphere ℝ² → ℝ²)
          (T : Set (Sphere ℝ²)) := by
      intro s hs t ht h
      have hs' : s ∈ T := hs
      have ht' : t ∈ T := ht
      apply Sphere.ext
      · exact h
      · exact (hmem s hs').1.trans (hmem t ht').1.symm
    rw [Finset.card_image_of_injOn hinj]
    exact (Set.ncard_eq_toFinset_card S hf).symm
  · intro c hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hs1, hs2⟩ := hmem s hs
    have hset :
        {p ∈ (P : Set ℝ²) | p ∈ s} =
          ((P.filter (fun p =>
            dist p s.center = 1) : Finset ℝ²) : Set ℝ²) := by
      ext p
      simp [EuclideanGeometry.mem_sphere, hs1]
    rw [hset, Set.ncard_coe_finset] at hs2
    exact hs2

private theorem core_bad_pair
    (P : Finset ℝ²) {c : ℝ²}
    (hr : 3 ≤ (P.filter (fun p => dist p c = 1)).card)
    (hg : ¬ coreGood P c) :
    ∃ p ∈ P, ∃ q ∈ P,
      dist q p = 2 ∧
      dist p c = 1 ∧ dist q c = 1 := by
  classical
  have hr' :
      2 < (P.filter (fun p => dist p c = 1)).card := by
    omega
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ :=
    Finset.two_lt_card.mp hr'
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hd' := Finset.mem_filter.mp hd
  have hbound (x y : ℝ²)
      (hx : dist x c = 1) (hy : dist y c = 1) :
      dist x y ≤ 2 := by
    calc
      dist x y ≤ dist x c + dist c y :=
        dist_triangle x c y
      _ = 2 := by rw [hx, dist_comm c y, hy]; norm_num
  by_cases hab' : dist a b < 2
  · by_cases hbd' : dist b d < 2
    · by_cases had' : dist a d < 2
      · exfalso
        apply hg
        exact ⟨a, ha'.1, b, hb'.1, d, hd'.1,
          hab, hbd, had, ha'.2, hb'.2, hd'.2,
          hab', hbd', had'⟩
      · exact ⟨d, hd'.1, a, ha'.1,
          le_antisymm (hbound a d ha'.2 hd'.2)
            (le_of_not_gt had'),
          hd'.2, ha'.2⟩
    · exact ⟨d, hd'.1, b, hb'.1,
        le_antisymm (hbound b d hb'.2 hd'.2)
          (le_of_not_gt hbd'),
        hd'.2, hb'.2⟩
  · exact ⟨b, hb'.1, a, ha'.1,
      le_antisymm (hbound a b ha'.2 hb'.2)
        (le_of_not_gt hab'),
      hb'.2, ha'.2⟩

private theorem core_circle_upper
    (Q C : Finset ℝ²)
    (hgood : ∀ c ∈ C, coreGood Q c) :
    C.card ≤ 2 * Q.card ^ 2 := by
  classical
  calc
    C.card ≤ ∑ p ∈ Q, 2 * (Q.erase p).card := by
      apply core_pair_cover Q C (fun p => Q.erase p) 2
      · intro c hc
        obtain ⟨a, ha, b, hb, d, hd,
          hab, hbd, had, ha1, hb1, hd1,
          hab2, hbd2, had2⟩ := hgood c hc
        exact ⟨a, ha, b,
          Finset.mem_erase.mpr ⟨hab.symm, hb⟩,
          ha1, hb1⟩
      · intro p hp q hq
        exact core_two_centers C 1
          (Finset.mem_erase.mp hq).1.symm
    _ ≤ ∑ p ∈ Q, 2 * Q.card := by
      apply Finset.sum_le_sum
      intro p hp
      exact Nat.mul_le_mul_left 2
        (Finset.card_le_card (Finset.erase_subset _ _))
    _ = _ := by
      simp [pow_two, Nat.mul_left_comm]

set_option maxHeartbeats 2000000 in
private theorem core_extract : H1 := by
  classical
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (12 / ε ^ 2)
  refine ⟨ε / 8, by positivity, N, ?_⟩
  intro P hPN hDense
  let n : ℝ := (P.card : ℝ)
  change ε * n ^ 2 <
    (Erdos104.unitCircleCount P : ℝ) at hDense
  have hnN : (N : ℝ) ≤ n := by
    change (N : ℝ) ≤ (P.card : ℝ)
    exact_mod_cast hPN
  have hn : 0 < n :=
    lt_of_le_of_lt
      (by positivity : 0 ≤ 12 / ε ^ 2)
      (hN.trans_le hnN)
  have hlarge : 12 < ε ^ 2 * n := by
    have hh :=
      (div_lt_iff₀ (sq_pos_of_pos hε)).mp
        (hN.trans_le hnN)
    nlinarith only [hh]
  have hpos : 0 < Erdos104.unitCircleCount P := by
    have hh : 0 < (Erdos104.unitCircleCount P : ℝ) :=
      lt_of_le_of_lt
        (by positivity : 0 ≤ ε * n ^ 2) hDense
    exact_mod_cast hh
  obtain ⟨C, hC, hRich⟩ := core_centers P hpos
  let E : ℝ :=
    ∑ p ∈ P,
      ((P.filter (fun q => dist q p = 2)).card : ℝ)
  have hE2 : E ^ 2 ≤ 3 * n ^ 3 :=
    core_diameter_bound P
  have hE0 : 0 ≤ E := by
    dsimp [E]
    exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hsmall : E < ε / 2 * n ^ 2 := by
    have hh := mul_lt_mul_of_pos_right hlarge
      (show 0 < n ^ 3 / 4 by positivity)
    have hsq :
        3 * n ^ 3 < (ε / 2 * n ^ 2) ^ 2 := by
      nlinarith only [hh]
    by_contra! h
    have hm := mul_le_mul h h
      (show 0 ≤ ε / 2 * n ^ 2 by positivity) hE0
    nlinarith only [hE2, hsq, hm]
  let R : Finset ℝ² → Finset ℝ² :=
    fun Q => C.filter (coreGood Q)
  let B : Finset ℝ² :=
    C.filter (fun c => ¬ coreGood P c)
  have hBnat :
      B.card ≤
        ∑ p ∈ P, (P.filter
          (fun q => dist q p = 2)).card := by
    have hh :
        B.card ≤ ∑ p ∈ P,
          1 * (P.filter
            (fun q => dist q p = 2)).card := by
      apply core_pair_cover P B
        (fun p => P.filter (fun q => dist q p = 2)) 1
      · intro c hc
        have hc' : c ∈ C.filter
            (fun c => ¬ coreGood P c) := hc
        obtain ⟨hcC, hbad⟩ := Finset.mem_filter.mp hc'
        obtain ⟨p, hp, q, hq, hpq, hpc, hqc⟩ :=
          core_bad_pair P (hRich c hcC) hbad
        exact ⟨p, hp, q,
          Finset.mem_filter.mpr ⟨hq, hpq⟩,
          hpc, hqc⟩
      · intro p hp q hq
        have hpq : dist p q = 2 :=
          (dist_comm p q).trans (Finset.mem_filter.mp hq).2
        apply Finset.card_le_one.mpr
        intro c hc d hd
        have hc' := (Finset.mem_filter.mp hc).2
        have hd' := (Finset.mem_filter.mp hd).2
        exact core_unique_diameter_center hpq
          hc'.1 hc'.2 hd'.1 hd'.2
    simpa only [one_mul] using hh
  have hB : (B.card : ℝ) ≤ E := by
    dsimp [E]
    exact_mod_cast hBnat
  have hRPsub : R P ⊆ C := by
    intro c hc
    exact (Finset.mem_filter.mp
      (show c ∈ C.filter (coreGood P) from hc)).1
  have hBdiff : B = C \ R P := by
    ext c
    change
      c ∈ C.filter (fun c => ¬ coreGood P c) ↔
        c ∈ C \ C.filter (coreGood P)
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hpartN : (R P).card + B.card = C.card := by
    rw [hBdiff, Nat.add_comm]
    exact Finset.card_sdiff_add_card_eq_card hRPsub
  have hpart :
      ((R P).card : ℝ) + (B.card : ℝ) =
        (C.card : ℝ) := by
    exact_mod_cast hpartN
  have hcCast :
      (C.card : ℝ) = (Erdos104.unitCircleCount P : ℝ) := by
    exact_mod_cast hC
  have hgoodP :
      ε / 2 * n ^ 2 < ((R P).card : ℝ) := by
    nlinarith only [hB, hsmall, hpart, hcCast, hDense]
  let k : ℝ := ε / 4 * n
  let w : Finset ℝ² → ℝ :=
    fun Q => ((R Q).card : ℝ) - k * (Q.card : ℝ)
  have hself : P ∈ P.powerset :=
    Finset.mem_powerset.mpr (fun _ h => h)
  obtain ⟨Q, hQ, hmax⟩ :=
    Finset.exists_max_image P.powerset w ⟨P, hself⟩
  have hQsub : Q ⊆ P := Finset.mem_powerset.mp hQ
  have hQle : (Q.card : ℝ) ≤ n := by
    change (Q.card : ℝ) ≤ (P.card : ℝ)
    exact_mod_cast Finset.card_le_card hQsub
  have hQ0 : 0 ≤ (Q.card : ℝ) := by positivity
  have hk0 : 0 ≤ k := by
    dsimp [k]
    positivity
  have hwP : ε / 4 * n ^ 2 < w P := by
    change ε / 4 * n ^ 2 <
      ((R P).card : ℝ) - (ε / 4 * n) * n
    nlinarith only [hgoodP]
  have hwQ := hwP.trans_le (hmax P hself)
  have hCQ : ε / 4 * n ^ 2 < ((R Q).card : ℝ) := by
    change ε / 4 * n ^ 2 <
      ((R Q).card : ℝ) - k * (Q.card : ℝ) at hwQ
    have hh := mul_nonneg hk0 hQ0
    linarith only [hwQ, hh]
  have htri : ∀ c ∈ R Q, coreGood Q c := by
    intro c hc
    exact (Finset.mem_filter.mp
      (show c ∈ C.filter (coreGood Q) from hc)).2
  have hu :
      ((R Q).card : ℝ) ≤ 2 * (Q.card : ℝ) ^ 2 := by
    exact_mod_cast core_circle_upper Q (R Q) htri
  have hprod :
      (Q.card : ℝ) ^ 2 ≤ n * (Q.card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hQle hQ0
    nlinarith only [hh]
  have hsize : ε / 8 * n ≤ (Q.card : ℝ) := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h hn
    nlinarith only [hCQ, hu, hprod, hh]
  have hqSq : (Q.card : ℝ) ^ 2 ≤ n ^ 2 := by
    have hh := mul_le_mul hQle hQle hQ0 hn.le
    nlinarith only [hh]
  have hden :
      ε / 8 * (Q.card : ℝ) ^ 2 <
        ((R Q).card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hqSq
      (show 0 ≤ ε / 8 by positivity)
    have hnn : 0 ≤ ε / 8 * n ^ 2 := by positivity
    nlinarith only [hCQ, hh, hnn]
  refine ⟨Q, R Q, hQsub, hsize, hden, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    exact core_two_centers (R Q) 1 hpq
  · intro p hp
    have hErase : Q.erase p ⊆ Q :=
      Finset.erase_subset _ _
    have hRsub : R (Q.erase p) ⊆ R Q := by
      intro c hc
      have hh := Finset.mem_filter.mp
        (show c ∈ C.filter (coreGood (Q.erase p)) from hc)
      exact Finset.mem_filter.mpr
        ⟨hh.1, coreGood_mono hErase hh.2⟩
    have hloss :
        R Q \ R (Q.erase p) ⊆
          (R Q).filter (fun c => dist p c = 1) := by
      intro c hc
      obtain ⟨hcQ, hcn⟩ := Finset.mem_sdiff.mp hc
      refine Finset.mem_filter.mpr ⟨hcQ, ?_⟩
      by_contra hpc
      apply hcn
      have hh := Finset.mem_filter.mp
        (show c ∈ C.filter (coreGood Q) from hcQ)
      obtain ⟨a, ha, b, hb, d, hd,
        hab, hbd, had, ha1, hb1, hd1,
        hab2, hbd2, had2⟩ := hh.2
      have hm : ∀ x ∈ Q, dist x c = 1 →
          x ∈ Q.erase p := by
        intro x hx hx1
        refine Finset.mem_erase.mpr ⟨?_, hx⟩
        intro h
        apply hpc
        simpa only [h] using hx1
      have hg : coreGood (Q.erase p) c :=
        ⟨a, hm a ha ha1, b, hm b hb hb1,
          d, hm d hd hd1, hab, hbd, had,
          ha1, hb1, hd1, hab2, hbd2, had2⟩
      exact Finset.mem_filter.mpr ⟨hh.1, hg⟩
    have hl :
        ((R Q \ R (Q.erase p)).card : ℝ) ≤
          (((R Q).filter (fun c =>
            dist p c = 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hloss
    have he :
        ((R Q \ R (Q.erase p)).card : ℝ) +
          ((R (Q.erase p)).card : ℝ) =
            ((R Q).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hRsub
    have heP :
        ((Q.erase p).card : ℝ) + 1 =
          (Q.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hp
    have hM := hmax (Q.erase p)
      (Finset.mem_powerset.mpr (hErase.trans hQsub))
    change
      ((R (Q.erase p)).card : ℝ) -
        k * ((Q.erase p).card : ℝ) ≤
      ((R Q).card : ℝ) - k * (Q.card : ℝ) at hM
    have heK := congrArg (fun x : ℝ => k * x) heP
    have hd :
        k ≤ (((R Q).filter (fun c =>
          dist p c = 1)).card : ℝ) := by
      nlinarith only [hl, he, hM, heK]
    have hkq : ε / 8 * (Q.card : ℝ) ≤ k := by
      have hh := mul_le_mul_of_nonneg_left hQle
        (show 0 ≤ ε / 8 by positivity)
      change ε / 8 * (Q.card : ℝ) ≤ ε / 4 * n
      have hnn : 0 ≤ ε / 8 * n := by positivity
      nlinarith only [hh, hnn]
    exact hkq.trans hd
  · exact htri

end OMA.R_Erdos104_erdos_104_R3

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R3.H1 := by
  exact OMA.R_Erdos104_erdos_104_R3.core_extract
