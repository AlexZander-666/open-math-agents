import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

/-!
Nonexistence of a projective plane of order six.

The incidence identity and square elimination method
are adapted from the main branch of
lefttosolve2/open-math-agents,
proofs/Erdos723.erdos_723.variants.bruck_ryser.lean,
licensed under Apache-2.0.

This specialization uses eleven blocks of four coordinates
and a direct arithmetic descent modulo three.
-/

open Configuration
open scoped BigOperators

private theorem noIntegerSix (a : ℕ) :
    ∀ b c : ℤ, 0 < a →
      (a : ℤ) ^ 2 + b ^ 2 = 6 * c ^ 2 → False := by
  refine Nat.strong_induction_on
    (p := fun n => ∀ b c : ℤ, 0 < n →
      (n : ℤ) ^ 2 + b ^ 2 = 6 * c ^ 2 → False) a ?_
  intro n ih b c hn heq
  have residues :
      ∀ x y : ZMod 3,
        x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
    decide
  have hz :
      (n : ZMod 3) ^ 2 + (b : ZMod 3) ^ 2 = 0 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod 3)) heq
    push_cast at hh
    simpa [show (6 : ZMod 3) = 0 by decide] using hh
  obtain ⟨hna, hnb⟩ := residues _ _ hz
  obtain ⟨m, hm⟩ :=
    (ZMod.natCast_eq_zero_iff n 3).mp hna
  obtain ⟨b', hb'⟩ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hnb
  have hd :
      3 * ((m : ℤ) ^ 2 + b' ^ 2) = 2 * c ^ 2 := by
    rw [hm, hb'] at heq
    push_cast at heq
    nlinarith only [heq]
  have hcmod :
      (2 : ZMod 3) * (c : ZMod 3) ^ 2 = 0 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod 3)) hd
    push_cast at hh
    simpa [show (3 : ZMod 3) = 0 by decide] using hh.symm
  have residueC :
      ∀ x : ZMod 3, 2 * x ^ 2 = 0 → x = 0 := by
    decide
  obtain ⟨c', hc'⟩ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp
      (residueC _ hcmod)
  have hcc : c = (3 : ℤ) * c' := by
    simpa using hc'
  have hrec :
      (m : ℤ) ^ 2 + b' ^ 2 = 6 * c' ^ 2 := by
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    calc
      3 * ((m : ℤ) ^ 2 + b' ^ 2) = 2 * c ^ 2 := hd
      _ = 3 * (6 * c' ^ 2) := by
        rw [hcc]
        ring
  exact ih m (by omega) b' c' (by omega) hrec

private theorem noRationalSix (s t : ℚ)
    (h : 1 + s ^ 2 = 6 * t ^ 2) : False := by
  have hsden : (s.den : ℚ) ≠ 0 := by
    exact_mod_cast Rat.den_nz s
  have htden : (t.den : ℚ) ≠ 0 := by
    exact_mod_cast Rat.den_nz t
  have hs : s * (s.den : ℚ) = (s.num : ℚ) :=
    (eq_div_iff hsden).mp (Rat.num_div_den s).symm
  have ht : t * (t.den : ℚ) = (t.num : ℚ) :=
    (eq_div_iff htden).mp (Rat.num_div_den t).symm
  let a : ℕ := s.den * t.den
  let b : ℤ := s.num * (t.den : ℤ)
  let c : ℤ := t.num * (s.den : ℤ)
  have ha : 0 < a :=
    Nat.mul_pos
      (Nat.pos_of_ne_zero (Rat.den_nz s))
      (Nat.pos_of_ne_zero (Rat.den_nz t))
  have hsa : s * (a : ℚ) = (b : ℚ) := by
    dsimp [a, b]
    push_cast
    rw [← mul_assoc, hs]
  have hta : t * (a : ℚ) = (c : ℚ) := by
    dsimp [a, c]
    push_cast
    rw [mul_comm (s.den : ℚ) (t.den : ℚ), ← mul_assoc, ht]
  have hq :
      (a : ℚ) ^ 2 + (b : ℚ) ^ 2 = 6 * (c : ℚ) ^ 2 := by
    calc
      _ = (1 + s ^ 2) * (a : ℚ) ^ 2 := by
        rw [← hsa]
        ring
      _ = _ := by
        rw [h, ← hta]
        ring
  have hi :
      (a : ℤ) ^ 2 + b ^ 2 = 6 * c ^ 2 := by
    exact_mod_cast hq
  exact noIntegerSix a b c ha hi

open scoped Classical in
private theorem incidenceNorm
    {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (x : P → ℚ) :
    (∑ l : L, (∑ p : P, if p ∈ l then x p else 0) ^ 2) =
      (pp.order : ℚ) * (∑ p : P, x p ^ 2) +
        (∑ p : P, x p) ^ 2 := by
  letI : ProjectivePlane P L := pp
  have hcount (p q : P) :
      (∑ l : L, if p ∈ l ∧ q ∈ l then (1 : ℚ) else 0) =
        if p = q then (pp.order : ℚ) + 1 else 1 := by
    by_cases hpq : p = q
    · subst q
      simp only [and_self, ↓reduceIte, Finset.sum_boole]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      change (lineCount L p : ℚ) = _
      rw [ProjectivePlane.lineCount_eq L p,
        Nat.cast_add, Nat.cast_one]
    · obtain ⟨l₀, hl₀, hu⟩ :=
        HasLines.existsUnique_line P L p q hpq
      have he (l : L) : (p ∈ l ∧ q ∈ l) ↔ l = l₀ :=
        ⟨hu l, fun h => h ▸ hl₀⟩
      simp [he, hpq]
  have hsplit (p q : P) :
      (if p = q then (pp.order : ℚ) + 1 else 1) *
          (x p * x q) =
        (if p = q then (pp.order : ℚ) * x p * x q else 0) +
          x p * x q := by
    split_ifs <;> ring
  have hdiag (p : P) :
      (∑ q : P,
        if p = q then (pp.order : ℚ) * x p * x q else 0) =
          (pp.order : ℚ) * x p * x p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [Ne.symm hqp]
    · simp
  calc
    _ = ∑ l : L, ∑ p : P, ∑ q : P,
        if p ∈ l ∧ q ∈ l then x p * x q else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      by_cases hp : p ∈ l <;>
        by_cases hq : q ∈ l <;>
          simp [hp, hq]
    _ = ∑ p : P, ∑ l : L, ∑ q : P,
        if p ∈ l ∧ q ∈ l then x p * x q else 0 := by
      exact Finset.sum_comm
    _ = ∑ p : P, ∑ q : P, ∑ l : L,
        if p ∈ l ∧ q ∈ l then x p * x q else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_comm
    _ = ∑ p : P, ∑ q : P,
        (∑ l : L, if p ∈ l ∧ q ∈ l then (1 : ℚ) else 0) *
          (x p * x q) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : p ∈ l ∧ q ∈ l <;> simp [h]
    _ = (∑ p : P, (pp.order : ℚ) * x p * x p) +
          ∑ p : P, ∑ q : P, x p * x q := by
      simp_rw [hcount, hsplit, Finset.sum_add_distrib, hdiag]
    _ = _ := by
      rw [pow_two (∑ p : P, x p), Finset.sum_mul_sum,
        Finset.mul_sum]
      simp [pow_two, mul_assoc]

private def blockScale :
    (Fin 11 × Fin 4 → ℚ) →ₗ[ℚ] (Fin 11 × Fin 4 → ℚ) where
  toFun x p :=
    let v := fun j : Fin 4 => x (p.1, j)
    ![(v 0 - v 1 - 2 * v 2) / 6,
      (v 1 + v 0 + 2 * v 3) / 6,
      (v 2 + 2 * v 0 - v 3) / 6,
      (v 3 + v 2 - 2 * v 1) / 6] p.2
  map_add' x y := by
    funext p
    rcases p with ⟨i, j⟩
    fin_cases j <;> simp [Pi.add_apply] <;> ring
  map_smul' t x := by
    funext p
    rcases p with ⟨i, j⟩
    fin_cases j <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

private theorem blockScaleNorm
    (x : Fin 11 × Fin 4 → ℚ) :
    6 * (∑ i, (blockScale x i) ^ 2) =
      ∑ i, x i ^ 2 := by
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [blockScale, Fin.sum_univ_succ] <;> ring

private theorem scaleCoordinates
    {ι : Type} [Fintype ι] (h : Fintype.card ι = 44) :
    ∃ B : (ι → ℚ) →ₗ[ℚ] (ι → ℚ),
      ∀ z, 6 * (∑ i, (B z i) ^ 2) = ∑ i, z i ^ 2 := by
  classical
  let e : Fin 11 × Fin 4 ≃ ι :=
    Fintype.equivOfCardEq (by norm_num [h])
  let E := LinearEquiv.funCongrLeft ℚ ℚ e
  let B : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    E.symm.toLinearMap.comp
      (blockScale.comp E.toLinearMap)
  refine ⟨B, fun z => ?_⟩
  have he (v : ι → ℚ) :
      (∑ i, (E v i) ^ 2) = ∑ i, v i ^ 2 :=
    e.sum_comp (fun i => (v i) ^ 2)
  have hBE : E (B z) = blockScale (E z) := by
    change E (E.symm (blockScale (E z))) = _
    exact E.apply_symm_apply _
  rw [← he (B z), hBE, blockScaleNorm, he]

private theorem matchCoordinateSquares
    {ι : Type} [Fintype ι]
    (f : (Option ι → ℚ) →ₗ[ℚ] (ι → ℚ)) :
    ∃ z : Option ι → ℚ, z none = 1 ∧
      ∀ i, (f z i) ^ 2 = (z (some i)) ^ 2 := by
  classical
  have aux :
      ∀ s : Finset ι,
        ∀ g : (Option ι → ℚ) →ₗ[ℚ] (ι → ℚ),
          ∃ z : Option ι → ℚ, z none = 1 ∧
            ∀ i ∈ s, (g z i) ^ 2 = (z (some i)) ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g
      exact ⟨fun _ => 1, rfl, by simp⟩
    | @insert i s hi ih =>
      intro g
      let u : Option ι → ℚ := Pi.single (some i) 1
      let l : (Option ι → ℚ) →ₗ[ℚ] ℚ :=
        (LinearMap.proj i).comp g
      obtain ⟨e, he, hd⟩ :
          ∃ e : ℚ, e ^ 2 = 1 ∧ e - l u ≠ 0 := by
        by_cases hu : l u = 1
        · exact ⟨-1, by norm_num, by rw [hu]; norm_num⟩
        · exact ⟨1, by norm_num, sub_ne_zero.mpr (Ne.symm hu)⟩
      let k :=
        (e - l u)⁻¹ • (l - e • LinearMap.proj (some i))
      let C :=
        LinearMap.id (R := ℚ) (M := Option ι → ℚ) +
          k.smulRight u
      have hfix (x : Option ι → ℚ) (j : Option ι)
          (hj : j ≠ some i) : C x j = x j := by
        simp [C, u, Pi.single_eq_of_ne hj]
      have hpivot (x : Option ι → ℚ) :
          l (C x) = e * C x (some i) := by
        change l (x + k x • u) =
          e * (x (some i) + k x * u (some i))
        rw [map_add, map_smul,
          show u (some i) = 1 from Pi.single_eq_same ..]
        simp only [smul_eq_mul, mul_one, k,
          LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.proj_apply]
        field_simp [hd] <;> ring
      obtain ⟨x, hx, hs⟩ := ih (g.comp C)
      refine ⟨C x, (hfix x none (by simp)).trans hx, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · change (l (C x)) ^ 2 = _
        rw [hpivot, mul_pow, he, one_mul]
      · rw [hfix x _ (by simpa using ne_of_mem_of_not_mem hj hi)]
        exact hs j hj
  obtain ⟨z, hz, hf⟩ := aux Finset.univ f
  exact ⟨z, hz, fun i => hf i (Finset.mem_univ i)⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H2 := by
  intro P L mem fp fl pp hpp
  classical
  letI : ProjectivePlane P L := pp
  have hp : Fintype.card P = 43 := by
    have hh := ProjectivePlane.card_points P L
    change Fintype.card P = pp.order ^ 2 + pp.order + 1 at hh
    simpa [hpp] using hh
  have hl : Fintype.card L = 43 := by
    have hh := ProjectivePlane.card_lines P L
    change Fintype.card L = pp.order ^ 2 + pp.order + 1 at hh
    simpa [hpp] using hh
  let e : L ≃ P := Fintype.equivOfCardEq (hl.trans hp.symm)
  have h44 : Fintype.card (Option L) = 44 := by
    norm_num [hl]
  obtain ⟨B, hB⟩ := scaleCoordinates h44
  let R : (Option L → ℚ) →ₗ[ℚ] (P → ℚ) :=
    { toFun := fun z p => z (some (e.symm p))
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro t x
        rfl }
  let A : (P → ℚ) →ₗ[ℚ] (L → ℚ) :=
    { toFun := fun x l =>
        ∑ p : P, if p ∈ l then x p else 0
      map_add' := by
        intro x y
        funext l
        change
          (∑ p : P, if p ∈ l then x p + y p else 0) =
            (∑ p : P, if p ∈ l then x p else 0) +
              (∑ p : P, if p ∈ l then y p else 0)
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> simp
      map_smul' := by
        intro t x
        funext l
        change
          (∑ p : P, if p ∈ l then t * x p else 0) =
            t * (∑ p : P, if p ∈ l then x p else 0)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> simp }
  let f := A.comp (R.comp B)
  obtain ⟨z, hz, hmatch⟩ := matchCoordinateSquares f
  let w := B z
  let x := R w
  have hnorm :
      6 * (w none ^ 2 +
        ∑ l : L, (w (some l)) ^ 2) =
          z none ^ 2 + ∑ l : L, (z (some l)) ^ 2 := by
    simpa only [Fintype.sum_option] using hB z
  have hperm :
      (∑ p : P, (x p) ^ 2) =
        ∑ l : L, (w (some l)) ^ 2 :=
    e.symm.sum_comp (fun l : L => (w (some l)) ^ 2)
  have hinc :
      (∑ l : L, (f z l) ^ 2) =
        6 * (∑ p : P, (x p) ^ 2) +
          (∑ p : P, x p) ^ 2 := by
    change
      (∑ l : L, (∑ p : P, if p ∈ l then x p else 0) ^ 2) =
        6 * (∑ p : P, (x p) ^ 2) +
          (∑ p : P, x p) ^ 2
    simpa only [hpp, Nat.cast_ofNat] using incidenceNorm pp x
  have hmatchSum :
      (∑ l : L, (f z l) ^ 2) =
        ∑ l : L, (z (some l)) ^ 2 :=
    Finset.sum_congr rfl (fun l _ => hmatch l)
  rw [hmatchSum, hperm] at hinc
  rw [hz] at hnorm
  have hcontr :
      1 + (∑ p : P, x p) ^ 2 = 6 * (w none) ^ 2 := by
    nlinarith only [hnorm, hinc]
  exact noRationalSix _ _ hcontr
