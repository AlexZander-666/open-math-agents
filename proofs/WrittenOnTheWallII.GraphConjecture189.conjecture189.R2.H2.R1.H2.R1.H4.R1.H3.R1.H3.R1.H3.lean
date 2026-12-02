import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

-- SPDX-License-Identifier: Apache-2.0
-- Auxiliary infrastructure adapted from merged main of lefttosolve2/open-math-agents.
-- Commit eee65ee31e8696f51b0508c0f90c94b16b30cf14.
-- Sources:
-- proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H1.lean
-- proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H3.R1.H2.lean
-- Credits: @ali-hamdan-007, @carl2sheriff, @computerfreak97 and philipsaint.
-- The separator profile counts and final census assembly below are new.

section
open SimpleGraph
open scoped BigOperators
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma degree_pair [DecidableRel G.Adj] [Nontrivial V] (x y : V) (hne : x ≠ y) :
    secondSmallestDegree G ≤ G.degree x ∨ secondSmallestDegree G ≤ G.degree y := by
  classical
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a,b,l,heq⟩ : ∃ a b l, ds = a :: b :: l := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a tail =>
      cases hh : tail with
      | nil => simp [h, hh] at hlen
      | cons b l => exact ⟨a,b,l,rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [heq] at hs
  have hlow : ∀ t ∈ l, b ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  have hnil : l.filter (fun t => decide (t < b)) = [] := by
    simpa [List.filter_eq_nil_iff] using hlow
  have hct : (ds.filter (fun t => decide (t < b))).length ≤ 1 := by
    rw [heq]
    by_cases h : a < b <;> simp [h,hnil]
  have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [ds, degreeSequence]
  let low := Finset.univ.filter (fun v : V => G.degree v < b)
  have hl : low.card ≤ 1 := by
    change (Multiset.filter (fun t => G.degree t < b) Finset.univ.val).card ≤ 1
    have hct' : (Multiset.filter (fun t => t < b) (↑ds : Multiset ℕ)).card ≤ 1 := hct
    rw [hcoeds, Multiset.filter_map, Multiset.card_map] at hct'
    exact hct'
  have hb : secondSmallestDegree G = b := by
    change ds.getD 1 0 = b
    simp [heq]
  rw [hb]
  by_contra! h
  exact hne (Finset.card_le_one.mp hl x (by simpa [low] using h.1) y (by simpa [low] using h.2))
end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
end

-- Source module Graph189CutSides
section
namespace Graph189CutSides
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
theorem walk_exits (P : V → Prop) {x y : V} (p : G.Walk x y) (hx : P x) (hy : ¬ P y) :
    ∃ u v, P u ∧ ¬ P v ∧ G.Adj u v ∧ v ∈ p.support := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons x t y e p ih =>
    by_cases ht : P t
    · obtain ⟨u,v,hu,hv,huv,hm⟩ := ih ht hy
      exact ⟨u,v,hu,hv,huv, List.mem_cons_of_mem _ hm⟩
    · exact ⟨x,t,hx,ht,e, List.mem_cons_of_mem _ p.start_mem_support⟩
structure CutSides (G : SimpleGraph V) (A B S : Finset V) : Prop where
  left_nonempty : A.Nonempty
  right_nonempty : B.Nonempty
  apart : Disjoint A B
  left_cut : Disjoint A S
  right_cut : Disjoint B S
  cover : ∀ u, u ∈ A ∨ u ∈ B ∨ u ∈ S
  no_cross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v
namespace CutSides
variable {A B S : Finset V} (sides : CutSides G A B S)
include sides
theorem swap : CutSides G B A S where
  left_nonempty := sides.right_nonempty
  right_nonempty := sides.left_nonempty
  apart := sides.apart.symm
  left_cut := sides.right_cut
  right_cut := sides.left_cut
  cover u := by rcases sides.cover u with h | h | h <;> tauto
  no_cross v hv u hu h := sides.no_cross u hu v hv h.symm
theorem meets {x y : V} (hx : x ∈ A) (hy : y ∈ B) (p : G.Walk x y) :
    ∃ i ∈ S, i ∈ p.support := by
  obtain ⟨u,v,hu,hv,huv,hm⟩ :=
    walk_exits (· ∈ A) p hx (fun ha => disjoint_left.mp sides.apart ha hy)
  rcases sides.cover v with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u hu v h huv).elim
  · exact ⟨v,h,hm⟩
variable [DecidableEq V]
theorem contact {i : V}
    (restore : (G.induce {u : V | u ∉ S.erase i}).Connected) :
    ∃ a ∈ A, G.Adj a i := by
  classical
  obtain ⟨x,hx⟩ := sides.left_nonempty
  obtain ⟨y,hy⟩ := sides.right_nonempty
  let T : Set V := {u : V | u ∉ S.erase i}
  have hxt : x ∈ T := fun h => disjoint_left.mp sides.left_cut hx (mem_erase.mp h).2
  have hyt : y ∈ T := fun h => disjoint_left.mp sides.right_cut hy (mem_erase.mp h).2
  obtain ⟨p⟩ := restore (⟨x,hxt⟩ : T) (⟨y,hyt⟩ : T)
  obtain ⟨u,v,hu,hv,edge,_⟩ := walk_exits (G := G.induce T) (fun t : T => t.val ∈ A)
    p hx (fun h => disjoint_left.mp sides.apart h hy)
  have adj : G.Adj u.val v.val := edge
  rcases sides.cover v.val with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u.val hu v.val h adj).elim
  · have eq : v.val = i := by
      by_contra ne
      exact v.property (mem_erase.mpr ⟨ne,h⟩)
    exact ⟨u.val,hu,eq ▸ adj⟩
theorem contacts_of_minimum
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {i : V} (hi : i ∈ S) :
    (∃ a ∈ A, G.Adj a i) ∧ (∃ b ∈ B, G.Adj b i) := by
  have h := smaller (S.erase i) (card_erase_lt_of_mem hi)
  exact ⟨sides.contact h, sides.swap.contact h⟩
end CutSides
end Graph189CutSides
end

-- Source module Graph189MinimumCutOrder
section
namespace Graph189CutSides
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connected_after_smaller_deletion (T : Finset V) (ht : T.card < G.vertexConnectivity) :
    (G.induce {u : V | u ∉ T}).Connected := by
  classical
  by_contra bad
  have hn := Fintype.one_lt_card (α := V)
  have bound : G.vertexConnectivity ≤ T.card := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬ Fintype.card V ≤ 1)]
    exact Nat.sInf_le ⟨T,rfl,Or.inl bad⟩
  omega
end Graph189CutSides
end

-- Source module Graph189DistanceLayers
section
namespace Graph189LowDegreeTwo
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem two_edges {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hne : a ≠ c) (hn : ¬ G.Adj a c) : G.dist a c = 2 := by
  let p : G.Walk a c := .cons hab (.cons hbc .nil)
  have hp : G.dist a c ≤ 2 := by simpa [p] using G.dist_le p
  have hpos : 0 < G.dist a c := Nat.pos_of_ne_zero
    (fun h => hne (p.reachable.dist_eq_zero_iff.mp h))
  have hone : G.dist a c ≠ 1 := fun h => hn (dist_eq_one_iff_adj.mp h)
  omega
end Graph189LowDegreeTwo
end


-- Source module Graph189ExteriorPopulation
section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
theorem degree_induce_filter {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidablePred (· ∈ S)] (x : S) :
    (G.induce S).degree x = ((G.neighborFinset x.val).filter (fun v => v ∈ S)).card := by
  classical
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have same : ((G.induce S).neighborFinset x).map f =
      (G.neighborFinset x.val).filter (fun y => y ∈ S) := by
    ext y
    constructor
    · intro hy
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (((G.induce S).mem_neighborFinset _ _).mp hu),u.property⟩
    · intro hy
      obtain ⟨he,hs⟩ := mem_filter.mp hy
      exact mem_map.mpr ⟨⟨y,hs⟩,((G.induce S).mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp he),rfl⟩
  have card := congrArg Finset.card same
  rwa [card_map,(G.induce S).card_neighborFinset_eq_degree] at card
end Graph189ExteriorDegreeCycle
end

-- Source module Graph189DenseSideRoute
section
open SimpleGraph Finset
namespace Graph189DenseSideRoute
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def Route (G : SimpleGraph V) (W : Finset V) (u : V) (loss : ℕ) : Prop :=
  ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ G.Adj u a ∧ (∀ v∈p.support, v∈W) ∧
    W.card ≤ p.support.length+loss
theorem retained (W T : Finset V) (closed : ∀ x∈W, ∀ y, G.Adj x y → y∉W → y∈T)
    (x : W) : G.degree x.val≤(G.induce (W:Set V)).degree x+T.card := by
  classical
  let N := (G.neighborFinset x.val).filter (fun y => y∈(W:Set V))
  have inc : G.neighborFinset x.val⊆N∪T := by
    intro y hy
    by_cases h : y∈W
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    · exact mem_union_right _ (closed x.val x.property y ((G.mem_neighborFinset _ _).mp hy) h)
  have cnt := (card_le_card inc).trans (card_union_le N T)
  rw [G.card_neighborFinset_eq_degree] at cnt
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  exact cnt
end Graph189DenseSideRoute
end

-- Source module Graph189PortLabels
section
namespace Graph189PortLabels
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def support (S : Finset V) (v : V) := S.filter (G.Adj v)
end Graph189PortLabels
end

-- Source module Graph189PortDifference
section
namespace Graph189PortDifference
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
omit [DecidableRel G.Adj] in
theorem even_cover (R Y : Finset V) (k : ℕ) (dis : Disjoint R Y)
    (cap : ∀ a, G.distEven a ≤ k+1)
    (cover : ∀ v ∈ Y, ∃ a ∈ R, Even (G.dist a v)) : Y.card ≤ R.card*k := by
  classical
  let E (a : V) := (univ.filter (fun y => Even (G.dist a y))).erase a
  have count (a : V) : (E a).card ≤ k := by
    have self : a ∈ univ.filter (fun y => Even (G.dist a y)) := by simp
    have c := card_erase_of_mem self
    have ca := cap a
    change (univ.filter (fun y => Even (G.dist a y))).card ≤ k+1 at ca
    dsimp [E]; omega
  have incl : Y ⊆ R.biUnion E := by
    intro y hy
    obtain ⟨a,ha,he⟩ := cover y hy
    exact mem_biUnion.mpr ⟨a,ha,mem_erase.mpr
      ⟨fun eq => (Finset.disjoint_left.mp dis ha) (eq ▸ hy),mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩
  calc Y.card ≤ (R.biUnion E).card := card_le_card incl
       _ ≤ ∑ a ∈ R, (E a).card := card_biUnion_le
       _ ≤ ∑ _a ∈ R, k := Finset.sum_le_sum (fun a _ => count a)
       _ = _ := by simp
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cross_two (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x v j : V} (hx : x ∈ A) (hv : v ∈ B) (xj : G.Adj x j) (jv : G.Adj j v) :
    G.dist x v = 2 := by
  have ne : x ≠ v := by rintro rfl; exact Finset.disjoint_left.mp sides.apart hx hv
  have lo := (hc x v).one_lt_dist_of_ne_of_not_adj ne (sides.no_cross x hx v hv)
  have hi := hc.dist_triangle (u:=x) (v:=j) (w:=v)
  rw [dist_eq_one_iff_adj.mpr xj,dist_eq_one_iff_adj.mpr jv] at hi
  omega
end Graph189PortDifference
end

-- Source module Graph189TwofoldCover
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwofoldCover
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A B S Y : Finset V}
theorem outside_quota {k : ℕ} (cap : ∀ u, G.distEven u ≤ k+1)
    (Y : Finset V) {u : V} (outside : u ∉ Y) :
    (Y.filter (fun y => Even (G.dist u y))).card ≤ k := by
  classical
  let E := univ.filter (fun y => Even (G.dist u y))
  have su : u ∈ E := by simp [E]
  have incl : Y.filter (fun y => Even (G.dist u y)) ⊆ E.erase u := by
    intro y hy
    obtain ⟨ym,ye⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun eq => outside (eq ▸ ym),mem_filter.mpr ⟨mem_univ _,ye⟩⟩
  have h := card_le_card incl
  have he := card_erase_add_one su
  have hcap : E.card ≤ k+1 := cap u
  omega
variable [Nontrivial V] [DecidableRel G.Adj]
end Graph189TwofoldCover
end

-- Source module Graph189BalancedSideRoutes
section
open SimpleGraph Finset Graph189DenseSideRoute
namespace Graph189BalancedSideRoutes
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem retained_at (W T : Finset V) (a : W)
    (exit : ∀y,G.Adj a.val y → y∉W → y∈T) :
    G.degree a.val≤(G.induce (W:Set V)).degree a+T.card := by
  classical
  let N := (G.neighborFinset a.val).filter (fun y => y∈(W:Set V))
  have sub : G.neighborFinset a.val⊆N∪T := by
    intro y h
    by_cases wy : y∈W
    · exact mem_union_left _ (mem_filter.mpr ⟨h,wy⟩)
    · exact mem_union_right _ (exit y ((G.mem_neighborFinset _ _).mp h) wy)
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree] at count
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  exact count
end Graph189BalancedSideRoutes
end

-- Source module Graph189BoundaryDebit
section
open Finset SimpleGraph
namespace Graph189BoundaryDebit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S Y : Finset V}
theorem even_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (sub : Y ⊆ B) {x : V} (hx : x ∈ A) :
    (Y.filter (fun v => Even (G.dist x v))).card + S.card ≤
      k + (Graph189PortLabels.support G S x).card := by
  classical
  let P := Graph189PortLabels.support G S x
  let regions := (univ.filter (fun y => Even (G.dist x y))).erase x
  let E := regions \ B
  let K := P ∪ E
  let W := A.filter (fun y => y = x ∨ G.Adj x y)
  have xw : x ∈ W := mem_filter.mpr ⟨hx,Or.inl rfl⟩
  have xk : x ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.left_cut hx (mem_filter.mp p).1
    · exact (mem_erase.mp (mem_sdiff.mp e).1).1 rfl
  have b_free {b : V} (hb : b ∈ B) : b ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.right_cut hb (mem_filter.mp p).1
    · exact (mem_sdiff.mp e).2 hb
  have exit {a b : V} (ha : a ∈ W) (hb : b ∉ W) (ab : G.Adj a b) : b ∈ K := by
    obtain ⟨aa,ax⟩ := mem_filter.mp ha
    have nb : b ∉ B := fun h => sides.no_cross a aa b h ab
    by_cases xb : G.Adj x b
    · rcases sides.cover b with ba | bb | bs
      · exact (hb (mem_filter.mpr ⟨ba,Or.inr xb⟩)).elim
      · exact (nb bb).elim
      · exact mem_union_left _ (mem_filter.mpr ⟨bs,xb⟩)
    · have ne : x ≠ b := fun eq => hb (eq ▸ xw)
      have xa : G.Adj x a := ax.resolve_left (fun e => xb (e ▸ ab))
      have two := hc.dist_triangle (u:=x) (v:=a) (w:=b)
      rw [dist_eq_one_iff_adj.mpr xa,dist_eq_one_iff_adj.mpr ab] at two
      have nz : G.dist x b ≠ 0 := fun eq => ne (hc.dist_eq_zero_iff.mp eq)
      have no : G.dist x b ≠ 1 := fun eq => xb (dist_eq_one_iff_adj.mp eq)
      have dist : G.dist x b = 2 := by omega
      have even : Even (G.dist x b) := by rw [dist]; decide
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,
        mem_filter.mpr ⟨mem_univ _,even⟩⟩,nb⟩)
  have minbound : S.card ≤ K.card := by
    by_contra! lt
    obtain ⟨b,hb⟩ := sides.right_nonempty
    have bw : b ∉ W := fun h => Finset.disjoint_left.mp sides.apart (mem_filter.mp h).1 hb
    let T : Set V := {v | v ∉ K}
    obtain ⟨walk⟩ := smaller K lt (⟨x,xk⟩ : T) (⟨b,b_free hb⟩ : T)
    obtain ⟨u,v,hu,hv,edge,_⟩ := Graph189CutSides.walk_exits (G := G.induce T)
      (fun v : T => v.val ∈ W) walk xw bw
    exact v.property (exit hu hv edge)
  let Z := Y.filter (fun v => Even (G.dist x v))
  have ez : Disjoint E Z := Finset.disjoint_left.mpr (fun _ a b =>
    (mem_sdiff.mp a).2 (sub (mem_filter.mp b).1))
  have inside : E ∪ Z ⊆ regions := by
    intro v h
    rcases mem_union.mp h with he | hz
    · exact (mem_sdiff.mp he).1
    · obtain ⟨vy,ev⟩ := mem_filter.mp hz
      have ne : v ≠ x := fun eq => Finset.disjoint_left.mp sides.apart hx (eq ▸ sub vy)
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,ev⟩⟩
  have ezcard := card_le_card inside
  rw [card_union_of_disjoint ez] at ezcard
  have ec := card_erase_of_mem (show x ∈ univ.filter (fun y => Even (G.dist x y)) by simp)
  have capx := cap x
  change (univ.filter (fun y => Even (G.dist x y))).card ≤ k+1 at capx
  have kc : K.card ≤ P.card + E.card := card_union_le _ _
  change Z.card + S.card ≤ k + P.card
  change regions.card = _ at ec
  omega
end Graph189BoundaryDebit
end


open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1

namespace Graph189AdjacentCut

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q : V}

lemma cross_metric (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    {x y : V} (xa : x∈A) (yb : y∈B) :
    G.dist x y = min (G.dist x p+G.dist p y) (G.dist x q+G.dist q y) := by
  apply le_antisymm
  · exact le_min (hc.dist_triangle) (hc.dist_triangle)
  · obtain ⟨r,len⟩ := (hc x y).exists_walk_length_eq_dist
    obtain ⟨i,si,hit⟩ := sides.meets xa yb r
    have split := congrArg Walk.length (Walk.take_spec r hit)
    rw [Walk.length_append] at split
    have left := G.dist_le (r.takeUntil i hit)
    have right := G.dist_le (r.dropUntil i hit)
    rcases (show i=p ∨ i=q by simpa using si) with rfl|rfl <;> omega

lemma private_metric (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (edge : G.Adj p q) {b : V} (bb : b∈B) (bp : G.Adj b p) (bq : ¬G.Adj b q)
    {x : V} (xa : x∈A) : G.dist b x=G.dist p x+1 := by
  have apart : q≠b := fun eq => Finset.disjoint_left.mp sides.right_cut bb (by simp [eq])
  have two := Graph189LowDegreeTwo.two_edges edge.symm bp.symm apart (fun e => bq e.symm)
  have h := cross_metric hc sides xa bb
  have step := edge.diff_dist_adj (u:=x)
  rw [dist_eq_one_iff_adj.mpr bp.symm,two] at h
  rw [G.dist_comm (u:=b) (v:=x),h,G.dist_comm (u:=p) (v:=x)]
  omega

lemma two_cover (T : Finset V) (u v : V)
    (cover : ∀x∈T,Even (G.dist u x) ∨ Even (G.dist v x)) :
    T.card ≤ (T.filter (fun x => Even (G.dist u x))).card +
      (T.filter (fun x => Even (G.dist v x))).card := by
  classical
  have sub : T ⊆ (T.filter (fun x => Even (G.dist u x)))∪
      (T.filter (fun x => Even (G.dist v x))) := by
    intro x hx
    rcases cover x hx with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

lemma quota_bonus {k : ℕ} (cap : ∀v,G.distEven v≤k+1)
    (T : Finset V) (u v : V) (uout : u∉T) (vout : v∉T) (ne : u≠v)
    (even : Even (G.dist u v)) : (T.filter (fun x => Even (G.dist u x))).card+1≤k := by
  classical
  have no : u∉insert v T := by simp [uout,ne]
  have h := Graph189TwofoldCover.outside_quota cap (insert v T) no
  have e : (insert v T).filter (fun x => Even (G.dist u x))=
      insert v (T.filter (fun x => Even (G.dist u x))) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h, he⟩
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨h, he⟩
    · rintro (rfl | ⟨h, he⟩)
      · exact ⟨Or.inl rfl, even⟩
      · exact ⟨Or.inr h, he⟩
  rw [e,card_insert_of_notMem (fun h => vout (mem_filter.mp h).1)] at h
  omega

lemma left_small (hc : G.Connected) (cap : ∀v,G.distEven v≤G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (edge : G.Adj p q)
    {b c : V} (bb : b∈B) (cb : c∈B)
    (bp : G.Adj b p) (bq : ¬G.Adj b q) (cq : G.Adj c q) (cp : ¬G.Adj c p) :
    A.card+2≤2*G.secondSmallestDegree := by
  classical
  have pA : p∉A := fun h => Finset.disjoint_left.mp sides.left_cut h (by simp)
  have qA : q∉A := fun h => Finset.disjoint_left.mp sides.left_cut h (by simp)
  have bA : b∉A := fun h => Finset.disjoint_left.mp sides.apart h bb
  have cA : c∉A := fun h => Finset.disjoint_left.mp sides.apart h cb
  have pc : p≠c := fun e => Finset.disjoint_left.mp sides.right_cut cb (by simp [e])
  have qb : q≠b := fun e => Finset.disjoint_left.mp sides.right_cut bb (by simp [e])
  have pc2 := Graph189LowDegreeTwo.two_edges edge cq.symm pc (fun e => cp e.symm)
  have bq2 := Graph189LowDegreeTwo.two_edges bp edge qb.symm bq
  have hp := quota_bonus cap A p c pA cA pc (by rw [pc2]; decide)
  have hb := quota_bonus cap A b q bA qA qb.symm (by rw [bq2]; decide)
  have h := two_cover A p b (fun x hx => by
    have metric := private_metric hc sides edge bb bp bq hx
    rw [metric]
    simp only [Nat.even_iff]
    omega)
  omega

lemma private_impossible (hc : G.Connected) (cap : ∀v,G.distEven v≤G.secondSmallestDegree+1)
    (large : 3*G.secondSmallestDegree+3≤Fintype.card V)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (edge : G.Adj p q)
    {a b : V} (aa : a∈A) (bb : b∈B)
    (ap : G.Adj a p) (aq : ¬G.Adj a q) (bp : G.Adj b p) (bq : ¬G.Adj b q) : False := by
  classical
  let ep := univ.filter (fun x => Even (G.dist p x))
  let ea := univ.filter (fun x => Even (G.dist a x))
  let eb := univ.filter (fun x => Even (G.dist b x))
  have abne : a≠b := fun e => Finset.disjoint_left.mp sides.apart aa (e ▸ bb)
  have ab2 := Graph189PortDifference.cross_two hc sides aa bb ap bp.symm
  have qab : q≠a := fun e => Finset.disjoint_left.mp sides.left_cut aa (by simp [e])
  have qbb : q≠b := fun e => Finset.disjoint_left.mp sides.right_cut bb (by simp [e])
  have qa2 := Graph189LowDegreeTwo.two_edges edge.symm ap.symm qab (fun e => aq e.symm)
  have qb2 := Graph189LowDegreeTwo.two_edges edge.symm bp.symm qbb (fun e => bq e.symm)
  have aea : a∈ea := by simp [ea]
  have bea : b∈ea := by simp [ea,ab2]
  have beb : b∈eb := by simp [eb]
  have aeb : a∈eb := by simp [eb,G.dist_comm (u:=b) (v:=a),ab2]
  have cover : (univ : Finset V)⊆ep∪(ea∪eb) := by
    intro x _
    rcases sides.cover x with xa|xb|xs
    · have d := private_metric hc sides edge bb bp bq xa
      have h : Even (G.dist p x) ∨ Even (G.dist b x) := by rw [d]; simp only [Nat.even_iff]; omega
      rcases h with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    · have d := private_metric hc sides.swap edge aa ap aq xb
      have h : Even (G.dist p x) ∨ Even (G.dist a x) := by rw [d]; simp only [Nat.even_iff]; omega
      rcases h with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    · rcases (show x=p ∨ x=q by simpa using xs) with xp|xq
      · subst x; simp [ep]
      · subst x
        exact mem_union_right _ (mem_union_left _ (by simp [ea,G.dist_comm (u:=a) (v:=q),qa2]))
  have meet : ({a,b}:Finset V)⊆ea∩eb := by
    intro x hx
    rcases (show x=a ∨ x=b by simpa using hx) with rfl|rfl
    · exact mem_inter.mpr ⟨aea,aeb⟩
    · exact mem_inter.mpr ⟨bea,beb⟩
  have cnt := card_le_card cover
  have m := card_le_card meet
  have u := card_union_le ep (ea∪eb)
  have eq := card_union_add_card_inter ea eb
  have hp : ep.card≤G.secondSmallestDegree+1 := cap p
  have ha : ea.card≤G.secondSmallestDegree+1 := cap a
  have hb : eb.card≤G.secondSmallestDegree+1 := cap b
  rw [card_univ] at cnt
  rw [card_pair abne] at m
  omega

lemma total (sides : Graph189CutSides.CutSides G A B {p,q}) (ne : p≠q) :
    A.card+B.card+2=Fintype.card V := by
  have all : A∪B∪{p,q}=univ := eq_univ_of_forall (by
    intro u
    rcases sides.cover u with h|h|h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h)
  have count := congrArg Finset.card all
  rwa [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨sides.left_cut,sides.right_cut⟩),
    card_union_of_disjoint sides.apart,card_pair ne,card_univ] at count

lemma side_degree (sides : Graph189CutSides.CutSides G A B {p,q}) (ne : p≠q)
    {x : V} (xa : x∈A) : G.degree x ≤ A.card+1 := by
  classical
  have h := Graph189DenseSideRoute.retained (G:=G) A {p,q} (fun a ha y e ny => by
    rcases sides.cover y with h|h|h
    · exact (ny h).elim
    · exact (sides.no_cross a ha y h e).elim
    · exact h) (⟨x,xa⟩ : A)
  have d := (G.induce (A:Set V)).degree_lt_card_verts (⟨x,xa⟩ : A)
  have ca : Fintype.card (A:Set V) = A.card := Fintype.card_of_finset' A (fun _ => Iff.rfl)
  rw [ca] at d
  rw [card_pair ne] at h
  change G.degree x ≤ (G.induce (A:Set V)).degree (⟨x,xa⟩ : A) + 2 at h
  omega

lemma side_lower (sides : Graph189CutSides.CutSides G A B {p,q}) (ne : p≠q)
    (minimum : 3≤G.minDegree) : 2≤A.card ∧ G.secondSmallestDegree≤A.card+1 := by
  obtain ⟨x,hx⟩ := sides.left_nonempty
  have d := side_degree sides ne hx
  have lo := minimum.trans (G.minDegree_le_degree x)
  have two : 2≤A.card := by omega
  obtain ⟨a,aa,b,ba,ab⟩ := Finset.one_lt_card.mp (show 1<A.card by omega)
  have da := side_degree sides ne aa
  have db := side_degree sides ne ba
  have pair := degree_pair (G:=G) a b ab
  exact ⟨two,by rcases pair with h|h <;> omega⟩

lemma universal_of_no_two (con : (G.induce (B:Set V)).Connected) {b : V} (bb : b∈B)
    (none : ∀y∈B,G.dist b y≠2) : ∀y∈B,y≠b → G.Adj b y := by
  intro y yb ne
  by_contra absent
  obtain ⟨r⟩ := con (⟨b,bb⟩ : B) (⟨y,yb⟩ : B)
  obtain ⟨u,v,hu,hv,uv,_⟩ := Graph189CutSides.walk_exits
    (fun z : B => z.val=b ∨ G.Adj b z.val) r (Or.inl rfl) (by
      rintro (eq|h)
      · exact ne eq
      · exact absent h)
  have bu : G.Adj b u.val := by
    rcases hu with eq|h
    · exact (hv (Or.inr (eq ▸ uv))).elim
    · exact h
  have different : b≠v.val := fun eq => hv (Or.inl eq.symm)
  have two := Graph189LowDegreeTwo.two_edges bu uv different (fun e => hv (Or.inr e))
  exact none v.val v.property two


end Graph189AdjacentCut

section
open SimpleGraph
open scoped BigOperators
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma geodesic (hc : G.Connected) {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b)
    (i j : ℕ) (hle : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hseg := dist_le ((p.drop i).take (j-i))
  rw [Walk.take_length, Walk.drop_length, Walk.drop_getVert, Nat.add_sub_of_le hle] at hseg
  have hfirst := dist_le (p.take i)
  have hlast := dist_le (p.drop j)
  rw [Walk.take_length] at hfirst
  rw [Walk.drop_length] at hlast
  have ht1 := hc.dist_triangle (u := a) (v := p.getVert i) (w := p.getVert j)
  have ht2 := hc.dist_triangle (u := a) (v := p.getVert j) (w := b)
  omega
private def closedIndicator (n : ℕ) : ℕ := if n ≤ 1 then 1 else 0
private def evenIndicator (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 0
lemma dist_le_one_count [DecidableRel G.Adj] (hc : G.Connected) (x : V) :
    (∑ y : V, (if G.dist x y ≤ 1 then 1 else 0 : ℕ)) = G.degree x + 1 := by
  classical
  rw [← Finset.card_filter]
  have he : Finset.univ.filter (fun y => G.dist x y ≤ 1) = insert x (G.neighborFinset x) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,mem_neighborFinset]
    constructor
    · intro hd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h | h
      · exact Or.inl ((hc.dist_eq_zero_iff.mp h).symm)
      · exact Or.inr (dist_eq_one_iff_adj.mp h)
    · rintro (rfl | h)
      · simp
      · exact (dist_eq_one_iff_adj.mpr h).le
  rw [he,Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _), card_neighborFinset_eq_degree]
section Five
variable (hc : G.Connected) (v : ℕ → V)
variable (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i)
include hc hg in
lemma profile_bounds (y : V) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) :
    G.dist (v i) y ≤ G.dist (v j) y + (j-i) ∧
    G.dist (v j) y ≤ G.dist (v i) y + (j-i) ∧ j-i ≤ G.dist (v i) y + G.dist (v j) y := by
  have h₁ := hc.dist_triangle (u := v i) (v := v j) (w := y)
  have h₂ := hc.dist_triangle (u := v j) (v := v i) (w := y)
  have h₃ := hc.dist_triangle (u := v i) (v := y) (w := v j)
  rw [SimpleGraph.dist_comm (u := v j) (v := v i)] at h₂
  rw [SimpleGraph.dist_comm (u := y) (v := v j)] at h₃
  rw [hg i j hi hj] at h₁ h₂ h₃
  omega
private lemma sum_evenIndicator [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (x : V) :
    ∑ y : V, evenIndicator (G.dist x y) ≤ G.secondSmallestDegree + 1 := by
  classical
  simpa only [evenIndicator,distEven,Finset.card_filter,Nat.even_iff] using hb x
include hc hg in
lemma low_bad_left [DecidableRel G.Adj]
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs3 : G.secondSmallestDegree ≤ G.degree (v 3))
    (hs5 : G.secondSmallestDegree ≤ G.degree (v 5))
    (x : V) (hx0 : G.dist (v 0) x ≤ 1)
    (hx2 : G.dist (v 2) x = 3) (hx3 : G.dist (v 3) x = 3) : G.degree x < G.secondSmallestDegree := by
  classical
  have h5x := profile_bounds hc v hg x 0 5 (by decide) (by decide)
  norm_num1 at h5x
  let B (a y : V) := closedIndicator (G.dist a y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  have hpoint (y : V) : B x y + B (v 3) y + B (v 5) y ≤ E 0 y + E 1 y + E 2 y := by
    have h01 := profile_bounds hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_bounds hc v hg y 1 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h01 h12 h03 h05 h23 h25 h35
    have h0 := hc.dist_triangle (u := v 0) (v := x) (w := y)
    have h2 := hc.dist_triangle (u := v 2) (v := y) (w := x)
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    have h5 := hc.dist_triangle (u := v 5) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h2 h3 h5
    dsimp only [B,E,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have hstrict : B x (v 0) + B (v 3) (v 0) + B (v 5) (v 0) <
      E 0 (v 0) + E 1 (v 0) + E 2 (v 0) := by
    rw [SimpleGraph.dist_comm] at hx0
    have h1 := hg 0 1 (by decide) (by decide)
    have h2 := hg 0 2 (by decide) (by decide)
    have h3 := hg 0 3 (by decide) (by decide)
    have h5 := hg 0 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h1 h2 h3 h5
    norm_num [B,E,closedIndicator,evenIndicator,hx0,h1,h2,h3,h5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B x y + B (v 3) y + B (v 5) y) (g := fun y => E 0 y + E 1 y + E 2 y)
    (fun y _ => hpoint y) ⟨v 0,Finset.mem_univ _,hstrict⟩
  have hB (a : V) : ∑ y : V, B a y = G.degree a + 1 := dist_le_one_count hc a
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he0 := he 0
  have he1 := he 1
  have he2 := he 2
  omega
include hc hg in
lemma exists_bad [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs0 : G.secondSmallestDegree ≤ G.degree (v 0)) (hs5 : G.secondSmallestDegree ≤ G.degree (v 5)) :
    ∃ x, (G.dist (v 0) x ≤ 1 ∨ G.dist (v 5) x ≤ 1) ∧
      G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  classical
  let B (i : ℕ) (y : V) := closedIndicator (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  by_contra hno
  have hpoint (y : V) : B 0 y + B 5 y ≤ E 2 y + E 3 y := by
    have hneg : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧
        G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := fun h => hno ⟨y,h⟩
    have h02 := profile_bounds hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    dsimp only [B,E,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have hstrict : B 0 (v 2) + B 5 (v 2) < E 2 (v 2) + E 3 (v 2) := by
    have h0 := hg 0 2 (by decide) (by decide)
    have h3 := hg 2 3 (by decide) (by decide)
    have h5 := hg 2 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h3 h5
    norm_num [B,E,closedIndicator,evenIndicator,h0,h3,h5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B 0 y + B 5 y) (g := fun y => E 2 y + E 3 y)
    (fun y _ => hpoint y) ⟨v 2,Finset.mem_univ _,hstrict⟩
  have hB (i : ℕ) : ∑ y : V, B i y = G.degree (v i) + 1 := dist_le_one_count hc (v i)
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he2 := he 2
  have he3 := he 3
  omega
include hc hg in
lemma five_low [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs : ∀ i ∈ ([0,2,3,5] : List ℕ), G.secondSmallestDegree ≤ G.degree (v i)) :
    ∃ x, G.degree x < G.secondSmallestDegree ∧ G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  obtain ⟨x,hnear,hx2,hx3⟩ := exists_bad hc v hg hb (hs 0 (by decide)) (hs 5 (by decide))
  refine ⟨x,?_,hx2,hx3⟩
  rcases hnear with hn | hn
  · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) x hn hx2 hx3
  · let w (i : ℕ) := v (5-i)
    have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
      dsimp only [w]
      rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
      omega
    exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) x hn hx3 hx2
end Five
lemma five_hits_low [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (v : ℕ → V)
    (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i) :
    ∃ i ∈ ([0,2,3,5] : List ℕ), G.degree (v i) < G.secondSmallestDegree := by
  classical
  by_contra! hs
  obtain ⟨x,hx,_,_⟩ := five_low hc v hg hb hs
  have bad (y : V) (hn : G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1)
      (hy2 : G.dist (v 2) y = 3) (hy3 : G.dist (v 3) y = 3) : y = x := by
    have hy : G.degree y < G.secondSmallestDegree := by
      rcases hn with hn | hn
      · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) y hn hy2 hy3
      · let w (i : ℕ) := v (5-i)
        have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
          dsimp only [w]
          rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
          omega
        exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) y hn hy3 hy2
    by_contra h
    have h' := degree_pair (G := G) y x h
    omega
  let B (i : ℕ) (y : V) := closedIndicator (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  let I (a y : V) : ℕ := if a = y then 1 else 0
  have hp (y : V) : B 0 y + B 5 y + I (v 2) y + I (v 3) y ≤ E 2 y + E 3 y + I x y := by
    have h02 := profile_bounds hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    by_cases hy2 : v 2 = y
    · have hdist : G.dist (v 2) y = 0 := by rw [hy2]; simp
      have hne : v 3 ≠ y := by
        intro h
        have h' : G.dist (v 3) y = 0 := by rw [h]; simp
        omega
      dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    by_cases hy3 : v 3 = y
    · have hdist : G.dist (v 3) y = 0 := by rw [hy3]; simp
      dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    by_cases hyx : x = y
    · dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    have hno : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧
        G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := by
      rintro ⟨hn,h2,h3⟩
      exact hyx (bad y hn h2 h3).symm
    dsimp only [B,E,I,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun y _ => hp y)
  have hB (i : ℕ) : ∑ y : V, B i y = G.degree (v i) + 1 := dist_le_one_count hc (v i)
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  have hI (a : V) : ∑ y : V, I a y = 1 := by simp [I]
  simp only [Finset.sum_add_distrib,hB,hI] at ht
  have he2 := he 2
  have he3 := he 3
  have hs0 := hs 0 (by decide)
  have hs5 := hs 5 (by decide)
  omega
section FiveEndpoint
variable [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (v : ℕ → V)
    (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i)
include hc hb hg in
lemma no_triangle_at_low_middle (hs : G.degree (v 2) < G.secondSmallestDegree) (z : V) :
    ¬(G.dist (v 1) z = 1 ∧ G.dist (v 2) z = 1 ∧ G.dist (v 3) z = 1) := by
  rintro ⟨h1,h2,h3⟩
  let w (i : ℕ) := if i = 2 then z else v i
  have hz (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) :
      G.dist (v i) z = if i ≤ 2 then 2-i else i-2 := by
    have h01 := profile_bounds hc v hg z 0 1 (by decide) (by decide)
    have h03 := profile_bounds hc v hg z 0 3 (by decide) (by decide)
    have h14 := profile_bounds hc v hg z 1 4 (by decide) (by decide)
    have h34 := profile_bounds hc v hg z 3 4 (by decide) (by decide)
    have h15 := profile_bounds hc v hg z 1 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg z 3 5 (by decide) (by decide)
    norm_num1 at h01 h03 h14 h34 h15 h35
    interval_cases i <;> norm_num1 <;> simp only [if_true,if_false] <;> omega
  have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
    by_cases hi2 : i = 2
    · subst i
      by_cases hj2 : j = 2
      · subst j
        simp
      · have h := hz j hj hj2
        rw [SimpleGraph.dist_comm] at h
        simp only [w,if_pos rfl,if_neg hj2]
        rw [h,if_neg (by omega)]
    · by_cases hj2 : j = 2
      · subst j
        simpa only [w,if_pos rfl,if_neg hi2,if_pos hij] using hz i (by omega) hi2
      · simpa only [w,if_neg hi2,if_neg hj2] using hg i j hij hj
  obtain ⟨i,hi,hl⟩ := five_hits_low hc hb w hw
  have hne : v 2 ≠ w i := by
    by_cases hi2 : i = 2
    · subst i
      simp only [w,if_pos rfl]
      intro he
      rw [he,SimpleGraph.dist_self] at h2
      omega
    · have hi5 : i ≤ 5 := by simp at hi; omega
      simp only [w,if_neg hi2]
      intro he
      rcases lt_or_gt_of_ne hi2 with h | h
      · have hh := hg i 2 h.le (by decide)
        rw [he,SimpleGraph.dist_self] at hh
        omega
      · have hh := hg 2 i h.le hi5
        rw [he,SimpleGraph.dist_self] at hh
        omega
  have h := degree_pair (G := G) _ _ hne
  omega
private lemma right_cost (d0 d1 d2 d3 d4 d5 t : ℕ)
    (h01 : d0 ≤ d1+1 ∧ d1 ≤ d0+1) (h12 : d1 ≤ d2+1 ∧ d2 ≤ d1+1)
    (h23 : d2 ≤ d3+1 ∧ d3 ≤ d2+1) (h34 : d3 ≤ d4+1 ∧ d4 ≤ d3+1)
    (h45 : d4 ≤ d5+1 ∧ d5 ≤ d4+1) (h05 : 5 ≤ d0+d5)
    (ht : ¬(d1 = 1 ∧ d2 = 1 ∧ d3 = 1)) (h3 : 3 ≤ d3+t) (h5 : d5 ≤ t+1) :
    closedIndicator d0 + closedIndicator d1 + closedIndicator d3 + closedIndicator t ≤
      evenIndicator d2 + evenIndicator d3 + evenIndicator d4 + evenIndicator d5 := by
  unfold closedIndicator evenIndicator
  split_ifs <;> omega
include hc hg hb in
lemma bad_right_middle (hs2 : G.degree (v 2) < G.secondSmallestDegree)
    (hs : ∀ i ∈ ([0,1,3] : List ℕ), G.secondSmallestDegree ≤ G.degree (v i))
    (x : V) (hx5 : G.dist (v 5) x ≤ 1) (hx3 : G.dist (v 3) x = 3) :
    G.degree x < G.secondSmallestDegree := by
  classical
  let B (a y : V) := closedIndicator (G.dist a y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  have hp (y : V) : B (v 0) y + B (v 1) y + B (v 3) y + B x y ≤
      E 2 y + E 3 y + E 4 y + E 5 y := by
    have h01 := profile_bounds hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_bounds hc v hg y 1 2 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h34 := profile_bounds hc v hg y 3 4 (by decide) (by decide)
    have h45 := profile_bounds hc v hg y 4 5 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    norm_num1 at h01 h12 h23 h34 h45 h05
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h3
    have h5 := hc.dist_triangle (u := v 5) (v := x) (w := y)
    exact right_cost _ _ _ _ _ _ _ ⟨h01.1,h01.2.1⟩ ⟨h12.1,h12.2.1⟩
      ⟨h23.1,h23.2.1⟩ ⟨h34.1,h34.2.1⟩ ⟨h45.1,h45.2.1⟩ h05.2.2
      (no_triangle_at_low_middle hc hb v hg hs2 y) (by omega) (by omega)
  have hstrict : B (v 0) (v 5) + B (v 1) (v 5) + B (v 3) (v 5) + B x (v 5) <
      E 2 (v 5) + E 3 (v 5) + E 4 (v 5) + E 5 (v 5) := by
    have h0 := hg 0 5 (by decide) (by decide)
    have h1 := hg 1 5 (by decide) (by decide)
    have h2 := hg 2 5 (by decide) (by decide)
    have h3 := hg 3 5 (by decide) (by decide)
    have h4 := hg 4 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at hx5
    norm_num [B,E,closedIndicator,evenIndicator,h0,h1,h2,h3,h4,hx5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B (v 0) y + B (v 1) y + B (v 3) y + B x y)
    (g := fun y => E 2 y + E 3 y + E 4 y + E 5 y)
    (fun y _ => hp y) ⟨v 5,Finset.mem_univ _,hstrict⟩
  have hB (a : V) : ∑ y : V, B a y = G.degree a + 1 := dist_le_one_count hc a
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he2 := he 2
  have he3 := he 3
  have he4 := he 4
  have he5 := he 5
  have hs0 := hs 0 (by decide)
  have hs1 := hs 1 (by decide)
  have hs3 := hs 3 (by decide)
  omega
include hc hg hb in
lemma middle_cannot_be_low (hs2 : G.degree (v 2) < G.secondSmallestDegree) : False := by
  have hs (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) : G.secondSmallestDegree ≤ G.degree (v i) := by
    have hne : v 2 ≠ v i := by
      intro he
      rcases lt_or_gt_of_ne hi2 with h | h
      · have hh := hg i 2 h.le (by decide)
        rw [he,SimpleGraph.dist_self] at hh
        omega
      · have hh := hg 2 i h.le hi
        rw [he,SimpleGraph.dist_self] at hh
        omega
    exact (degree_pair _ _ hne).resolve_left (by omega)
  obtain ⟨x,hn,h2,h3⟩ := exists_bad hc v hg hb (hs 0 (by decide) (by decide)) (hs 5 (by decide) (by decide))
  have hx : G.degree x < G.secondSmallestDegree := by
    rcases hn with h | h
    · exact low_bad_left hc v hg hb (hs 3 (by decide) (by decide)) (hs 5 (by decide) (by decide)) x h h2 h3
    · refine bad_right_middle hc hb v hg hs2 ?_ x h h3
      intro i hi
      simp at hi
      exact hs i (by omega) (by omega)
  have hne : v 2 ≠ x := by
    intro he
    rw [he,SimpleGraph.dist_self] at h2
    omega
  have h := degree_pair (G := G) _ _ hne
  omega
include hc hg hb in
lemma geodesic_five_endpoints :
    G.degree (v 0) < G.secondSmallestDegree ∨ G.degree (v 5) < G.secondSmallestDegree := by
  obtain ⟨i,hi,hl⟩ := five_hits_low hc hb v hg
  simp at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact Or.inl hl
  · exact (middle_cannot_be_low hc hb v hg hl).elim
  · let w (i : ℕ) := v (5-i)
    have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
      dsimp only [w]
      rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
      omega
    exact (middle_cannot_be_low hc hb w hw hl).elim
  · exact Or.inr hl
end FiveEndpoint
lemma five_endpoints [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (a b : V) (hd : G.dist a b = 5) :
    G.degree a < G.secondSmallestDegree ∨ G.degree b < G.secondSmallestDegree := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  have hg (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) :
      G.dist (p.getVert i) (p.getVert j) = j-i := geodesic hc p hp _ _ hi (by omega)
  have h := geodesic_five_endpoints hc hb p.getVert hg
  rw [p.getVert_zero,p.getVert_of_length_le (by omega : p.length ≤ 5)] at h
  exact h
lemma diameter_le_five [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) : G.diam ≤ 5 := by
  have hb' : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1 := by
    simpa only [Nat.add_comm 1] using hb
  by_contra! h
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  let v := p.getVert
  have hg (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 6) :
      G.dist (v i) (v j) = j-i := geodesic hc p hp _ _ hi (by omega)
  have vne (i j : ℕ) (hi : i < j) (hj : j ≤ 6) : v i ≠ v j := by
    intro he
    have h := hg i j hi.le hj
    rw [he,SimpleGraph.dist_self] at h
    omega
  have h05 := five_endpoints hc hb' _ _ (hg 0 5 (by decide) (by decide))
  have h16 := five_endpoints hc hb' _ _ (hg 1 6 (by decide) (by decide))
  have h01 := degree_pair (G := G) _ _ (vne 0 1 (by decide) (by decide))
  have h06 := degree_pair (G := G) _ _ (vne 0 6 (by decide) (by decide))
  have h15 := degree_pair (G := G) _ _ (vne 1 5 (by decide) (by decide))
  have h56 := degree_pair (G := G) _ _ (vne 5 6 (by decide) (by decide))
  omega
end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
end

-- Source module Graph189DeepPairData
section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189DeepCommonPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
def Deep (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V) (x : V) : Prop :=
  x∈A ∧ G.secondSmallestDegree ≤ G.degree x ∧ ∀i∈S, ¬G.Adj i x
theorem nearest (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) {x y : V} (left : Deep G A S x) (right : Deep G B S y) :
    ∃a∈S,G.dist a x=2 ∧ G.dist a y=2 ∧ G.dist x y=4 := by
  have bound := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
    (diameter_le_five hc (fun v => by simpa only [Nat.add_comm] using cap v))
  have five : G.dist x y≠5 := by
    intro eq
    rcases five_endpoints hc cap x y eq with h|h
    · exact (not_lt_of_ge left.2.1) h
    · exact (not_lt_of_ge right.2.1) h
  obtain ⟨p,len⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨a,sa,hit⟩ := sides.meets left.1 right.1 p
  have wt := congrArg Walk.length (Walk.take_spec p hit)
  rw [Walk.length_append] at wt
  have l := G.dist_le (p.takeUntil a hit)
  have r := G.dist_le (p.dropUntil a hit)
  rw [G.dist_comm (u:=x) (v:=a)] at l
  have left0 : G.dist a x≠0 := fun h => Finset.disjoint_left.mp sides.left_cut left.1 ((hc.dist_eq_zero_iff.mp h) ▸ sa)
  have right0 : G.dist a y≠0 := fun h => Finset.disjoint_left.mp sides.right_cut right.1 ((hc.dist_eq_zero_iff.mp h) ▸ sa)
  have left1 : G.dist a x≠1 := fun h => left.2.2 a sa (dist_eq_one_iff_adj.mp h)
  have right1 : G.dist a y≠1 := fun h => right.2.2 a sa (dist_eq_one_iff_adj.mp h)
  exact ⟨a,sa,by omega,by omega,by omega⟩
theorem port_bound (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) {p : V}
    (pa : p∈A) (hit : ∀i∈S,G.Adj p i) :
    (B.filter (fun v => ∃i∈S,G.Adj i v)).card ≤ G.secondSmallestDegree := by
  classical
  let T := B.filter (fun v => ∃i∈S,G.Adj i v)
  have out : p∉T := fun h => Finset.disjoint_left.mp sides.apart pa (mem_filter.mp h).1
  have bound := Graph189TwofoldCover.outside_quota cap T out
  rwa [filter_eq_self.mpr (by
    intro v hv
    obtain ⟨vb,i,si,iv⟩ := mem_filter.mp hv
    rw [Graph189PortDifference.cross_two hc sides pa vb (hit i si) iv]
    decide)] at bound
end Graph189DeepCommonPair
end

-- Source module Graph189MixedDeepCounts
section
open Finset SimpleGraph Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189MixedDeepCounts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
private def ports (G : SimpleGraph V) [DecidableRel G.Adj] (X S : Finset V) :=
  X.filter (fun y => ∃i∈S,G.Adj i y)
theorem nonports (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    {x : V} (deep : Deep G A S x) : (B\ports G B S).card+S.card ≤ G.secondSmallestDegree+1 := by
  classical
  let R := B\ports G B S
  let H := R.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  have support : Graph189PortLabels.support G S x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨si,xi⟩ := mem_filter.mp hi
    exact deep.2.2 i si xi.symm
  have cover : H.filter (fun y => Even (G.dist x y))=H := filter_eq_self.mpr (by
    intro y hh
    obtain ⟨yr,hy⟩ := mem_filter.mp hh
    have low : Deep G B S y := ⟨(mem_sdiff.mp yr).1,hy,fun i si iy =>
      (mem_sdiff.mp yr).2 (mem_filter.mpr ⟨(mem_sdiff.mp yr).1,i,si,iy⟩)⟩
    obtain ⟨_,_,_,_,four⟩ := nearest hc sides cap deep low
    rw [four]; decide)
  have bd := Graph189BoundaryDebit.even_quota hc sides (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (h.trans_le sc)) cap
    (show H⊆B from (filter_subset _ _).trans sdiff_subset) deep.1
  rw [cover,support,card_empty,Nat.add_zero] at bd
  have few : (R\H).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra diff
    exact (degree_pair (G:=G) u v diff).elim
      (fun high => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,high⟩))
      (fun high => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,high⟩))
  have pop := card_sdiff_add_card_eq_card (show H⊆R from filter_subset _ _)
  change R.card+S.card ≤ G.secondSmallestDegree+1
  omega
theorem opposite (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    (sz : S.card=2) {y z : V} (deep : Deep G B S y) (zb : z∈B) (common : ∀i∈S,G.Adj z i) :
    A.card+1≤2*G.secondSmallestDegree := by
  classical
  have debit := nonports hc cap sides.swap sc deep
  rw [sz] at debit
  have quota := port_bound hc sides.swap cap zb common
  change (ports G A S).card ≤ G.secondSmallestDegree at quota
  have total := card_sdiff_add_card_eq_card (show ports G A S⊆A from filter_subset _ _)
  omega
end Graph189MixedDeepCounts
end

open SimpleGraph Finset
open scoped BigOperators

namespace Graph189H3Counts

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q : V} {k : ℕ}

noncomputable def mass (G : SimpleGraph V) (x : V) (X : Finset V) : ℕ := by
  classical
  exact (X.filter (fun y => Even (G.dist x y))).card

def ports (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (p q : V) : Finset V :=
  X.filter (fun x => G.Adj p x ∨ G.Adj q x)

def commons (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (p q : V) : Finset V :=
  X.filter (fun x => G.Adj p x ∧ G.Adj q x)

noncomputable def shorts (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (p q : V) : Finset V := by
  classical
  exact X.filter (fun x => (G.Adj p x ∧ G.dist q x = 2) ∨ (G.Adj q x ∧ G.dist p x = 2))

private def ev (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 0

private lemma sum_ev (x : V) (X : Finset V) :
    ∑ y ∈ X, ev (G.dist x y) = mass G x X := by
  classical
  simp only [mass, Finset.card_filter, ev, Nat.even_iff]

private lemma three_parity (a b : ℕ) :
    1 ≤ ev a + ev b + ev (1 + min a b) := by
  unfold ev
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
private lemma five_parity (a b c : ℕ)
    (h1 : a ≤ c+1) (h2 : c ≤ a+1) (h3 : b ≤ c+1) (h4 : c ≤ b+1) :
    2 ≤ ev a + ev b + ev (min (1+a) (2+b)) + ev (min (2+a) (1+b)) + ev c := by
  unfold ev
  split_ifs <;> omega

lemma adj_bounds (hc : G.Connected) {c i : V} (ci : G.Adj c i) (v : V) :
    G.dist i v ≤ G.dist c v+1 ∧ G.dist c v ≤ G.dist i v+1 := by
  have a := hc.dist_triangle (u:=i) (v:=c) (w:=v)
  have b := hc.dist_triangle (u:=c) (v:=i) (w:=v)
  rw [dist_eq_one_iff_adj.mpr ci.symm] at a
  rw [dist_eq_one_iff_adj.mpr ci] at b
  omega

lemma partition (sides : Graph189CutSides.CutSides G A B {p,q}) (x : V) :
    mass G x A + mass G x B + mass G x {p,q} = G.distEven x := by
  classical
  have cover : A ∪ B ∪ {p,q} = univ := eq_univ_of_forall (by
    intro v
    rcases sides.cover v with va|vb|vs
    · exact mem_union_left _ (mem_union_left _ va)
    · exact mem_union_left _ (mem_union_right _ vb)
    · exact mem_union_right _ vs)
  have apart (X Y : Finset V) (h : Disjoint X Y) :
      Disjoint (X.filter (fun v => Even (G.dist x v))) (Y.filter (fun v => Even (G.dist x v))) :=
    Finset.disjoint_left.mpr (fun _ a b => Finset.disjoint_left.mp h (mem_filter.mp a).1 (mem_filter.mp b).1)
  have h := congrArg (fun X : Finset V => (X.filter (fun v => Even (G.dist x v))).card) cover
  rw [filter_union, filter_union,
    card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨apart A _ sides.left_cut, apart B _ sides.right_cut⟩),
    card_union_of_disjoint (apart A B sides.apart)] at h
  exact h

lemma pair_mass (ne : p ≠ q) (pq : G.dist p q = 2) :
    mass G p {p,q} = 2 ∧ mass G q {p,q} = 2 := by
  classical
  have qp : G.dist q p = 2 := by simpa only [G.dist_comm] using pq
  simp [mass, Finset.filter_insert, Finset.filter_singleton, pq, qp, ne]

lemma common_metric (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    {c v : V} (ca : c∈A) (cp : G.Adj c p) (cq : G.Adj c q) (vb : v∈B) :
    G.dist c v = 1 + min (G.dist p v) (G.dist q v) := by
  rw [Graph189AdjacentCut.cross_metric hc sides ca vb,
    dist_eq_one_iff_adj.mpr cp, dist_eq_one_iff_adj.mpr cq]
  omega

lemma private_metric (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    {x v : V} (xa : x∈A) (xp : G.Adj x p) (xq : G.dist x q=2) (vb : v∈B) :
    G.dist x v = min (1+G.dist p v) (2+G.dist q v) := by
  rw [Graph189AdjacentCut.cross_metric hc sides xa vb,dist_eq_one_iff_adj.mpr xp,xq]

lemma common_port_bound (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (cap : ∀v,G.distEven v≤k+1) {c : V} (ca : c∈A) (cp : G.Adj c p) (cq : G.Adj c q) :
    (ports G B p q).card ≤ k := by
  classical
  have co : c∉ports G B p q := fun h => Finset.disjoint_left.mp sides.apart ca (mem_filter.mp h).1
  have h := Graph189TwofoldCover.outside_quota cap (ports G B p q) co
  rwa [filter_eq_self.mpr (by
    intro v hv
    obtain ⟨vb,vp|vq⟩ := mem_filter.mp hv
    · rw [Graph189PortDifference.cross_two hc sides ca vb cp vp]; decide
    · rw [Graph189PortDifference.cross_two hc sides ca vb cq vq]; decide)] at h

lemma private_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (smaller : ∀T : Finset V,T.card<2 → (G.induce {v : V | v∉T}).Connected)
    (ne : p≠q) (cap : ∀v,G.distEven v≤k+1)
    {x : V} (xa : x∈A) (xp : G.Adj x p) (xq : ¬G.Adj x q) : mass G x B+1≤k := by
  classical
  have h := Graph189BoundaryDebit.even_quota hc sides
    (fun T ht => smaller T (by simpa [ne] using ht)) cap (Subset.rfl : B⊆B) xa
  have e : Graph189PortLabels.support G {p,q} x = {p} := by
    ext v
    simp only [Graph189PortLabels.support,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hv,edge⟩
      rcases hv with rfl|rfl
      · rfl
      · exact (xq edge).elim
    · rintro rfl
      exact ⟨Or.inl rfl,xp⟩
  rw [e,card_singleton,card_pair ne] at h
  change mass G x B+2≤k+1 at h
  omega

lemma short_other (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (pq : G.dist p q=2) (free : ∀v∈B,¬(G.Adj v p ∧ G.Adj v q))
    {v : V} (vb : v∈B) (vp : G.Adj p v) : G.dist q v=2 ∨ G.dist q v=3 := by
  have qv : q≠v := fun e => Finset.disjoint_left.mp sides.right_cut vb (by simp [e])
  have pos := (hc q v).one_lt_dist_of_ne_of_not_adj qv (fun h => free v vb ⟨vp.symm,h.symm⟩)
  have upper := hc.dist_triangle (u:=q) (v:=p) (w:=v)
  rw [G.dist_comm (u:=q) (v:=p),pq,dist_eq_one_iff_adj.mpr vp] at upper
  omega

lemma three_quota (sides : Graph189CutSides.CutSides G A B {p,q})
    (ne : p≠q) (pq : G.dist p q=2) (cap : ∀v,G.distEven v≤k+1) (c : V) :
    mass G p A+mass G q A+mass G c A+mass G p B+mass G q B+mass G c B+4≤3*k+3 := by
  have hp := partition sides p
  have hq := partition sides q
  have hc := partition sides c
  obtain ⟨ps,qs⟩ := pair_mass ne pq
  have cp := cap p
  have cq := cap q
  have cc := cap c
  omega

lemma three_lower (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    {c : V} (ca : c∈A) (cp : G.Adj c p) (cq : G.Adj c q) :
    B.card+(shorts G B p q).card ≤ mass G p B+mass G q B+mass G c B := by
  classical
  have point (v : V) (vb : v∈B) :
      1+(if (G.Adj p v ∧ G.dist q v=2) ∨ (G.Adj q v ∧ G.dist p v=2) then 1 else 0)≤
        ev (G.dist p v)+ev (G.dist q v)+ev (G.dist c v) := by
    rw [common_metric hc sides ca cp cq vb]
    by_cases h : (G.Adj p v ∧ G.dist q v=2) ∨ (G.Adj q v ∧ G.dist p v=2)
    · rw [if_pos h]
      rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [dist_eq_one_iff_adj.mpr h1,h2]; decide
      · rw [dist_eq_one_iff_adj.mpr h1,h2]; decide
    · rw [if_neg h,Nat.add_zero]
      exact three_parity _ _
  have sum := Finset.sum_le_sum (s:=B) (fun v hv => point v hv)
  simpa [-Finset.sum_boole, Finset.sum_add_distrib, ev, mass, shorts, Finset.card_filter, Nat.even_iff] using sum

lemma five_lower_cross (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    {c x z : V} (ca : c∈A) (cp : G.Adj c p) (cq : G.Adj c q)
    (xa : x∈A) (xp : G.Adj x p) (xq : G.dist x q=2)
    (za : z∈A) (zq : G.Adj z q) (zp : G.dist z p=2) :
    2*B.card+(shorts G B p q).card≤
      mass G p B+mass G q B+mass G x B+mass G z B+mass G c B := by
  classical
  have point (v : V) (vb : v∈B) :
      2+(if (G.Adj p v ∧ G.dist q v=2) ∨ (G.Adj q v ∧ G.dist p v=2) then 1 else 0)≤
        ev (G.dist p v)+ev (G.dist q v)+ev (G.dist x v)+ev (G.dist z v)+ev (G.dist c v) := by
    have dx := private_metric hc sides xa xp xq vb
    have dz : G.dist z v=min (2+G.dist p v) (1+G.dist q v) := by
      rw [Graph189AdjacentCut.cross_metric hc sides za vb,zp,dist_eq_one_iff_adj.mpr zq]
    by_cases h : (G.Adj p v ∧ G.dist q v=2) ∨ (G.Adj q v ∧ G.dist p v=2)
    · rw [if_pos h,dx,dz,common_metric hc sides ca cp cq vb]
      rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [dist_eq_one_iff_adj.mpr h1,h2]; decide
      · rw [dist_eq_one_iff_adj.mpr h1,h2]; decide
    · rw [if_neg h,Nat.add_zero,dx,dz]
      obtain ⟨a1,a2⟩ := adj_bounds hc cp v
      obtain ⟨b1,b2⟩ := adj_bounds hc cq v
      exact five_parity _ _ _ a1 a2 b1 b2
  have sum := Finset.sum_le_sum (s:=B) (fun v hv => point v hv)
  simpa [-Finset.sum_boole, Finset.sum_add_distrib, ev, mass, shorts, Finset.card_filter, Nat.even_iff, Nat.mul_comm] using sum

lemma three_lower_source (hc : G.Connected)
    {c : V} (ca : c∈A) (cp : G.Adj c p) (cq : G.Adj c q)
    (allport : ∀v∈A,G.Adj p v ∨ G.Adj q v)
    (shortP : ∀v∈A,G.Adj p v → ¬G.Adj q v → G.dist q v=2)
    (shortQ : ∀v∈A,G.Adj q v → ¬G.Adj p v → G.dist p v=2) :
    A.card+1 ≤ mass G p A+mass G q A+mass G c A+(commons G A p q).card := by
  classical
  have point (v : V) (va : v∈A) :
      1+(if v=c then 1 else 0)≤ev (G.dist p v)+ev (G.dist q v)+ev (G.dist c v)+
        (if G.Adj p v ∧ G.Adj q v then 1 else 0) := by
    by_cases vc : v=c
    · subst v
      simp [ev,dist_eq_one_iff_adj.mpr cp.symm,dist_eq_one_iff_adj.mpr cq.symm,cp.symm,cq.symm]
    rw [if_neg vc,Nat.add_zero]
    by_cases both : G.Adj p v ∧ G.Adj q v
    · rw [if_pos both]; omega
    rw [if_neg both,Nat.add_zero]
    rcases allport v va with vp|vq
    · have d := shortP v va vp (fun h => both ⟨vp,h⟩)
      rw [d]
      simp only [ev, Nat.reduceMod, if_true]
      omega
    · have d := shortQ v va vq (fun h => both ⟨h,vq⟩)
      rw [d]
      simp only [ev, Nat.reduceMod, if_true]
      omega
  have sum := Finset.sum_le_sum (s:=A) (fun v hv => point v hv)
  simpa [-Finset.sum_boole, Finset.sum_add_distrib, ev, mass, commons, Finset.card_filter, Nat.even_iff,ca] using sum

lemma five_lower_same (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    {c x z : V} (ca : c∈A) (cp : G.Adj c p) (cq : G.Adj c q)
    (xb : x∈B) (xp : G.Adj x p) (xq : G.dist x q=2)
    (zb : z∈B) (zq : G.Adj z q) (zp : G.dist z p=2) :
    2*A.card+1 ≤ mass G p A+mass G q A+mass G x A+mass G z A+mass G c A := by
  classical
  have point (v : V) (va : v∈A) :
      2+(if v=c then 1 else 0)≤
        ev (G.dist p v)+ev (G.dist q v)+ev (G.dist x v)+ev (G.dist z v)+ev (G.dist c v) := by
    have dx := private_metric hc sides.swap xb xp xq va
    have dz : G.dist z v=min (2+G.dist p v) (1+G.dist q v) := by
      rw [Graph189AdjacentCut.cross_metric hc sides.swap zb va,zp,dist_eq_one_iff_adj.mpr zq]
    by_cases vc : v=c
    · subst v
      rw [dx,dz,dist_eq_one_iff_adj.mpr cp.symm,dist_eq_one_iff_adj.mpr cq.symm]
      simp [ev]
    · rw [if_neg vc,Nat.add_zero,dx,dz]
      obtain ⟨a1,a2⟩ := adj_bounds hc cp v
      obtain ⟨b1,b2⟩ := adj_bounds hc cq v
      exact five_parity _ _ _ a1 a2 b1 b2
  have sum := Finset.sum_le_sum (s:=A) (fun v hv => point v hv)
  simpa [-Finset.sum_boole, Finset.sum_add_distrib, ev, mass, Finset.card_filter, Nat.even_iff,ca,Nat.mul_comm] using sum

lemma mirror_bound (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (smaller : ∀T : Finset V,T.card<2 → (G.induce {v : V | v∉T}).Connected)
    (ne : p≠q) (pq : G.dist p q=2) (cap : ∀v,G.distEven v≤k+1)
    {c x z : V} (ca : c∈A) (cp : G.Adj c p) (cq : G.Adj c q)
    (xa : x∈A) (xp : G.Adj x p) (xq : G.dist x q=2)
    (za : z∈A) (zq : G.Adj z q) (zp : G.dist z p=2)
    (allport : ∀v∈A,G.Adj p v ∨ G.Adj q v)
    (shortP : ∀v∈A,G.Adj p v → ¬G.Adj q v → G.dist q v=2)
    (shortQ : ∀v∈A,G.Adj q v → ¬G.Adj p v → G.dist p v=2) :
    2*B.card+(shorts G B p q).card+A.card+4≤5*k+(commons G A p q).card := by
  have h1 := three_quota sides ne pq cap c
  have h2 := five_lower_cross hc sides ca cp cq xa xp xq za zq zp
  have h3 := three_lower_source hc ca cp cq allport shortP shortQ
  have h4 := private_quota hc sides smaller ne cap xa xp (fun e => by rw [dist_eq_one_iff_adj.mpr e] at xq; omega)
  have swapped : Graph189CutSides.CutSides G A B {q,p} := (Finset.pair_comm p q) ▸ sides
  have h5 := private_quota hc swapped smaller ne.symm cap za zq (fun e => by rw [dist_eq_one_iff_adj.mpr e] at zp; omega)
  omega

lemma deep_bound (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (smaller : ∀T : Finset V,T.card<2 → (G.induce {v : V | v∉T}).Connected)
    (ne : p≠q) (pq : G.dist p q=2) (cap : ∀v,G.distEven v≤k+1)
    {c x z : V} (ca : c∈A) (cp : G.Adj c p) (cq : G.Adj c q)
    (xb : x∈B) (xp : G.Adj x p) (xq : G.dist x q=2)
    (zb : z∈B) (zq : G.Adj z q) (zp : G.dist z p=2) :
    2*A.card+B.card+(shorts G B p q).card+4≤5*k := by
  have h1 := three_quota sides ne pq cap c
  have h2 := five_lower_same hc sides ca cp cq xb xp xq zb zq zp
  have h3 := three_lower hc sides ca cp cq
  have h4 := private_quota hc sides.swap smaller ne cap xb xp (fun e => by rw [dist_eq_one_iff_adj.mpr e] at xq; omega)
  have swapped : Graph189CutSides.CutSides G B A {q,p} := (Finset.pair_comm p q) ▸ sides.swap
  have h5 := private_quota hc swapped smaller ne.symm cap zb zq (fun e => by rw [dist_eq_one_iff_adj.mpr e] at zp; omega)
  omega

lemma small_budgets (ne : p≠q) (sides : Graph189CutSides.CutSides G A B {p,q})
    (large : 7≤k) (a : A.card+2≤2*k) (b : B.card+1≤2*k)
    (marksA : 1≤(ports G A p q).card) (marksB : 1≤(ports G B p q).card) :
    Fintype.card V≤5*k-5 ∧
      ((B.card+1≤2*k ∧ A.card<2*(k-1)+(ports G A p q).card) ∨
       (A.card+1≤2*k ∧ B.card<2*(k-1)+(ports G B p q).card)) ∧
      min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3)))+(B.card-(2*k-2))+3≤k := by
  have h := Graph189AdjacentCut.total sides ne
  omega

end Graph189H3Counts

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1

namespace Graph189H3Shallow

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q : V} {k : ℕ}

theorem gate_bound (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (cap : ∀v,G.distEven v≤k+1) (conB : (G.induce (B:Set V)).Connected)
    (free : ∀v∈B,¬(G.Adj v p ∧ G.Adj v q))
    (bp : ∃b∈B,G.Adj b p) (bq : ∃b∈B,G.Adj b q) :
    (A.filter (G.Adj p)).card+1≤k := by
  classical
  obtain ⟨b,bb,bp⟩ := bp
  let P := A.filter (G.Adj p)
  change P.card+1≤k
  have bP : b∉P := fun h => Finset.disjoint_left.mp sides.apart (mem_filter.mp h).1 bb
  have all (a : V) (ha : a∈P) : Even (G.dist b a) := by
    obtain ⟨aa,pa⟩ := mem_filter.mp ha
    have ba : b≠a := fun eq => Finset.disjoint_left.mp sides.apart aa (eq ▸ bb)
    have no : ¬G.Adj b a := fun e => sides.no_cross a aa b bb e.symm
    rw [Graph189LowDegreeTwo.two_edges bp pa ba no]
    decide
  have quota := Graph189TwofoldCover.outside_quota cap P bP
  rw [filter_eq_self.mpr all] at quota
  by_contra! fail
  have eq : P.card=k := by omega
  have none : ∀y∈B,G.dist b y≠2 := by
    intro y yb two
    have yP : y∉P := fun h => Finset.disjoint_left.mp sides.apart (mem_filter.mp h).1 yb
    have ne : b≠y := by intro h; subst y; simp at two
    have bound := Graph189AdjacentCut.quota_bonus cap P b y bP yP ne (by rw [two]; decide)
    rw [filter_eq_self.mpr all] at bound
    omega
  obtain ⟨c,cb,cq⟩ := bq
  have bcne : b≠c := fun h => free b bb ⟨bp,h ▸ cq⟩
  have bc := Graph189AdjacentCut.universal_of_no_two conB bb none c cb bcne.symm
  have bqne : b≠q := fun h => Finset.disjoint_left.mp sides.right_cut bb (by simp [h])
  have bqno : ¬G.Adj b q := fun h => free b bb ⟨bp,h⟩
  have two := Graph189LowDegreeTwo.two_edges bc cq bqne bqno
  have qP : q∉P := fun h => Finset.disjoint_left.mp sides.left_cut (mem_filter.mp h).1 (by simp)
  have bound := Graph189AdjacentCut.quota_bonus cap P b q bP qP bqne (by rw [two]; decide)
  rw [filter_eq_self.mpr all] at bound
  omega

theorem low_unique (pair : ∀x y,x≠y → k≤G.degree x ∨ k≤G.degree y)
    {z : V} (low : G.degree z<k) : ∀x,x≠z → k≤G.degree x := by
  intro x ne
  exact (pair x z ne).resolve_right (not_le.mpr low)

theorem nonports_card (pair : ∀x y,x≠y → k≤G.degree x ∨ k≤G.degree y)
    (shallow : ∀x∈A,k≤G.degree x → G.Adj x p ∨ G.Adj x q) :
    (A.filter (fun x => ¬G.Adj x p ∧ ¬G.Adj x q)).card≤1 := by
  classical
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain ⟨xa,xp,xq⟩ := mem_filter.mp hx
  obtain ⟨ya,yp,yq⟩ := mem_filter.mp hy
  rcases pair x y ne with high|high
  · exact (shallow x xa high).elim xp xq
  · exact (shallow y ya high).elim yp yq

theorem port_census :
    A.card+(A.filter (fun x => G.Adj x p ∧ G.Adj x q)).card =
      (A.filter (G.Adj p)).card+(A.filter (G.Adj q)).card+
        (A.filter (fun x => ¬G.Adj x p ∧ ¬G.Adj x q)).card := by
  classical
  let P := A.filter (G.Adj p)
  let Q := A.filter (G.Adj q)
  let T := A.filter (fun x => ¬G.Adj x p ∧ ¬G.Adj x q)
  have union : (P∪Q)∪T=A := by
    ext x
    simp only [P,Q,T,mem_union,mem_filter]
    have hp := G.adj_comm (u:=x) (v:=p)
    have hq := G.adj_comm (u:=x) (v:=q)
    tauto
  have dis : Disjoint (P∪Q) T := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    obtain ⟨_,np,nq⟩ := mem_filter.mp ht
    rcases mem_union.mp hx with hp|hq
    · exact np (mem_filter.mp hp).2.symm
    · exact nq (mem_filter.mp hq).2.symm
  have inter : P∩Q=A.filter (fun x => G.Adj x p ∧ G.Adj x q) := by
    ext x
    simp only [P,Q,mem_inter,mem_filter]
    have hp := G.adj_comm (u:=x) (v:=p)
    have hq := G.adj_comm (u:=x) (v:=q)
    tauto
  have h₁ := card_union_add_card_inter P Q
  have h₂ := card_union_of_disjoint dis
  rw [union] at h₂
  rw [inter] at h₁
  change A.card+_ = P.card+Q.card+T.card
  omega

theorem shallow_size (pair : ∀x y,x≠y → k≤G.degree x ∨ k≤G.degree y)
    (shallow : ∀x∈A,k≤G.degree x → G.Adj x p ∨ G.Adj x q)
    (boundP : (A.filter (G.Adj p)).card+1≤k)
    (boundQ : (A.filter (G.Adj q)).card+1≤k)
    (common : ∃c∈A,G.Adj c p ∧ G.Adj c q) : A.card+2≤2*k := by
  classical
  have small := nonports_card pair shallow
  have pop := port_census (G:=G) (A:=A) (p:=p) (q:=q)
  have positive : 1≤(A.filter (fun x => G.Adj x p ∧ G.Adj x q)).card := by
    obtain ⟨c,ca,cp,cq⟩ := common
    exact card_pos.mpr ⟨c,mem_filter.mpr ⟨ca,cp,cq⟩⟩
  omega

theorem private_degree (sides : Graph189CutSides.CutSides G A B {p,q})
    {x : V} (xa : x∈A) (nq : ¬G.Adj x q) : G.degree x≤A.card := by
  classical
  have pA : p∉A := fun h => Finset.disjoint_left.mp sides.left_cut h (by simp)
  have sub : G.neighborFinset x⊆insert p (A.erase x) := by
    intro y hy
    have xy := (G.mem_neighborFinset _ _).mp hy
    rcases sides.cover y with ya|yb|ys
    · exact mem_insert_of_mem (mem_erase.mpr ⟨xy.ne.symm,ya⟩)
    · exact (sides.no_cross x xa y yb xy).elim
    · rcases (show y=p ∨ y=q by simpa using ys) with rfl|rfl
      · exact mem_insert_self _ _
      · exact (nq xy).elim
  have bound := card_le_card sub
  rw [G.card_neighborFinset_eq_degree,card_insert_of_notMem (fun h => pA (mem_erase.mp h).2)] at bound
  have erased := card_erase_add_one xa
  omega

theorem nonport_profile (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (pair : ∀x y,x≠y → k≤G.degree x ∨ k≤G.degree y)
    (shallow : ∀x∈A,k≤G.degree x → G.Adj x p ∨ G.Adj x q)
    (nearP : ∀x∈A,G.Adj x p → G.dist x q≤2)
    (nearQ : ∀x∈A,G.Adj x q → G.dist x p≤2)
    (common : ∃c∈A,G.Adj c p ∧ G.Adj c q)
    {z : V} (za : z∈A) (zp : ¬G.Adj z p) (zq : ¬G.Adj z q)
    (positive : 0<G.degree z) :
    ∃c∈A,G.dist z p=G.dist c p+1 ∧ G.dist z q=G.dist c q+1 := by
  have low : G.degree z<k := by
    by_contra! high
    exact (shallow z za high).elim zp zq
  obtain ⟨u,zu⟩ := (G.degree_pos_iff_exists_adj z).mp positive
  have ua : u∈A := by
    rcases sides.cover u with ua|ub|us
    · exact ua
    · exact (sides.no_cross z za u ub zu).elim
    · rcases (show u=p ∨ u=q by simpa using us) with rfl|rfl
      · exact (zp zu).elim
      · exact (zq zu).elim
  have uh := low_unique pair low u zu.ne.symm
  have zpn : z≠p := fun h => Finset.disjoint_left.mp sides.left_cut za (by simp [h])
  have zqn : z≠q := fun h => Finset.disjoint_left.mp sides.left_cut za (by simp [h])
  have lowerP := (hc z p).one_lt_dist_of_ne_of_not_adj zpn zp
  have lowerQ := (hc z q).one_lt_dist_of_ne_of_not_adj zqn zq
  obtain ⟨c,ca,cp,cq⟩ := common
  have finish (dp : G.dist z p=2) (dq : G.dist z q=2) :
      ∃c∈A,G.dist z p=G.dist c p+1 ∧ G.dist z q=G.dist c q+1 := by
    exact ⟨c,ca,by rw [dp,dist_eq_one_iff_adj.mpr cp],by rw [dq,dist_eq_one_iff_adj.mpr cq]⟩
  rcases shallow u ua uh with up|uq
  · have dp := Graph189LowDegreeTwo.two_edges zu up zpn zp
    have nq := nearP u ua up
    have upper := hc.dist_triangle (u:=z) (v:=u) (w:=q)
    rw [dist_eq_one_iff_adj.mpr zu] at upper
    by_cases dq : G.dist z q=2
    · exact finish dp dq
    · refine ⟨u,ua,?_,?_⟩
      · rw [dp,dist_eq_one_iff_adj.mpr up]
      · omega
  · have dq := Graph189LowDegreeTwo.two_edges zu uq zqn zq
    have np := nearQ u ua uq
    have upper := hc.dist_triangle (u:=z) (v:=u) (w:=p)
    rw [dist_eq_one_iff_adj.mpr zu] at upper
    by_cases dp : G.dist z p=2
    · exact finish dp dq
    · refine ⟨u,ua,?_,?_⟩
      · omega
      · rw [dq,dist_eq_one_iff_adj.mpr uq]

theorem nonport_small (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (ne : p≠q) (conn : 2≤G.vertexConnectivity) (cap : ∀v,G.distEven v≤k+1)
    (pair : ∀x y,x≠y → k≤G.degree x ∨ k≤G.degree y)
    (shallow : ∀x∈A,k≤G.degree x → G.Adj x p ∨ G.Adj x q)
    (nearP : ∀x∈A,G.Adj x p → G.dist x q≤2)
    (nearQ : ∀x∈A,G.Adj x q → G.dist x p≤2)
    (common : ∃c∈A,G.Adj c p ∧ G.Adj c q)
    {z : V} (za : z∈A) (zp : ¬G.Adj z p) (zq : ¬G.Adj z q)
    (positive : 0<G.degree z) : B.card+2≤2*k := by
  classical
  obtain ⟨c,ca,dp,dq⟩ := nonport_profile hc sides pair shallow nearP nearQ common za zp zq positive
  have offset (y : V) (yb : y∈B) : G.dist z y=G.dist c y+1 := by
    rw [Graph189AdjacentCut.cross_metric hc sides za yb,
      Graph189AdjacentCut.cross_metric hc sides ca yb,dp,dq]
    omega
  have cover := Graph189AdjacentCut.two_cover B z c (by
    intro y yb
    rw [offset y yb]
    simp only [Nat.even_iff]
    omega)
  have smaller : ∀T : Finset V,T.card<({p,q}:Finset V).card →
      (G.induce {u : V | u∉T}).Connected := by
    intro T small
    rw [card_pair ne] at small
    exact Graph189CutSides.connected_after_smaller_deletion T (by omega)
  have qz := Graph189BoundaryDebit.even_quota hc sides smaller cap (Subset.refl B) za
  have qc := Graph189BoundaryDebit.even_quota hc sides smaller cap (Subset.refl B) ca
  have zero : (Graph189PortLabels.support G {p,q} z).card=0 := by
    simp [Graph189PortLabels.support,zp,zq]
  have atmost : (Graph189PortLabels.support G {p,q} c).card≤2 := by
    exact (card_filter_le _ _).trans (by simp [ne])
  rw [card_pair ne,zero] at qz
  rw [card_pair ne] at qc
  omega

theorem single_private_profile (sides : Graph189CutSides.CutSides G A B {p,q})
    (ne : p≠q) (pair : ∀x y,x≠y → k≤G.degree x ∨ k≤G.degree y)
    (lower : k≤A.card+1) (boundP : (A.filter (G.Adj p)).card+1≤k)
    (ports : ∀x∈A,G.Adj x p ∨ G.Adj x q)
    (onlyP : ∀x∈A,G.Adj x q → G.Adj x p)
    (privateP : ∃x∈A,G.Adj x p ∧ ¬G.Adj x q) :
    A.card+1=k ∧ ∃x∈A,G.Adj x p ∧ ¬G.Adj x q ∧ G.degree x<k ∧
      (∀y,y≠x → k≤G.degree y) ∧
      (∀y∈A,y≠x → G.Adj y p ∧ G.Adj y q) ∧
      (∀u∈A,∀v∈A,u≠v → G.Adj u v) := by
  classical
  have allP (x : V) (xa : x∈A) : G.Adj x p := by
    rcases ports x xa with h|h
    · exact h
    · exact onlyP x xa h
  have P_eq : A.filter (G.Adj p)=A := filter_eq_self.mpr (fun x xa => (allP x xa).symm)
  rw [P_eq] at boundP
  have size : A.card+1=k := by omega
  obtain ⟨x,xa,xp,xq⟩ := privateP
  have low : G.degree x<k := by have h := private_degree sides xa xq; omega
  have high := low_unique pair low
  have common (y : V) (ya : y∈A) (yx : y≠x) : G.Adj y p ∧ G.Adj y q := by
    refine ⟨allP y ya,?_⟩
    by_contra no
    have h := private_degree sides ya no
    have hy := high y yx
    omega
  have full (u : V) (ua : u∈A) (ux : u≠x) (v : V) (va : v∈A) (uv : u≠v) : G.Adj u v := by
    have incl : insert u (G.neighborFinset u)⊆A∪({p,q}:Finset V) := by
      intro w hw
      rcases mem_insert.mp hw with rfl|wn
      · exact mem_union_left _ ua
      have uw := (G.mem_neighborFinset _ _).mp wn
      rcases sides.cover w with wa|wb|ws
      · exact mem_union_left _ wa
      · exact (sides.no_cross u ua w wb uw).elim
      · exact mem_union_right _ ws
    have equality : insert u (G.neighborFinset u)=A∪({p,q}:Finset V) := by
      apply eq_of_subset_of_card_le incl
      rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,
        card_union_of_disjoint sides.left_cut,card_pair ne]
      have hu := high u ux
      omega
    have vi : v∈insert u (G.neighborFinset u) := by rw [equality]; exact mem_union_left _ va
    exact (G.mem_neighborFinset _ _).mp ((mem_insert.mp vi).resolve_left uv.symm)
  refine ⟨size,x,xa,xp,xq,low,high,common,?_⟩
  intro u ua v va uv
  by_cases ux : u=x
  · subst u
    exact (full v va uv.symm x xa uv.symm).symm
  · exact full u ua ux v va uv

theorem opposite_ports_two (sides : Graph189CutSides.CutSides G A B {p,q})
    (ne : p≠q) (cap : ∀v,G.distEven v≤k+1)
    (free : ∀v∈B,¬(G.Adj v p ∧ G.Adj v q))
    (pq : G.dist q p=2) {x : V} (xa : x∈A) (xp : G.Adj x p)
    (qx : G.dist q x=2) (highB : ∀y∈B,k≤G.degree y)
    (contact : ∃y∈B,G.Adj y q) : 2≤(B.filter (G.Adj q)).card := by
  classical
  by_contra! few
  obtain ⟨v,vb,vq⟩ := contact
  have unique (u : V) (ub : u∈B) (uq : G.Adj q u) : u=v :=
    card_le_one.mp (by omega : (B.filter (G.Adj q)).card≤1) u
      (mem_filter.mpr ⟨ub,uq⟩) v (mem_filter.mpr ⟨vb,vq.symm⟩)
  have pB : p∉B := fun h => Finset.disjoint_left.mp sides.right_cut h (by simp)
  have qB : q∉B := fun h => Finset.disjoint_left.mp sides.right_cut h (by simp)
  have xB : x∉B := fun h => Finset.disjoint_left.mp sides.apart xa h
  have qxne : q≠x := fun h => Finset.disjoint_left.mp sides.left_cut xa (by simp [h])
  have pxne : p≠x := xp.ne.symm
  have ex : Even (G.dist q x) := by rw [qx]; decide
  have budget := Graph189AdjacentCut.quota_bonus cap (insert x B) q p
    (by simp [qxne,qB]) (by simp [pxne,pB]) ne.symm (by rw [pq]; decide)
  rw [filter_insert,if_pos ex,card_insert_of_notMem (fun h => xB (mem_filter.mp h).1)] at budget
  have sub : G.neighborFinset v⊆insert q (B.filter (fun y => Even (G.dist q y))) := by
    intro u hu
    have vu := (G.mem_neighborFinset _ _).mp hu
    rcases sides.cover u with ua|ub|us
    · exact (sides.no_cross u ua v vb vu.symm).elim
    · have qune : q≠u := fun h => qB (h ▸ ub)
      have no : ¬G.Adj q u := fun h => vu.ne (unique u ub h).symm
      have two := Graph189LowDegreeTwo.two_edges vq.symm vu qune no
      exact mem_insert_of_mem (mem_filter.mpr ⟨ub,by rw [two]; decide⟩)
    · rcases (show u=p ∨ u=q by simpa using us) with rfl|rfl
      · exact (free v vb ⟨vu,vq⟩).elim
      · exact mem_insert_self _ _
  have degree := card_le_card sub
  rw [G.card_neighborFinset_eq_degree,
    card_insert_of_notMem (fun h => qB (mem_filter.mp h).1)] at degree
  have high := highB v vb
  omega

end Graph189H3Shallow

open SimpleGraph Finset

namespace Graph189H3Saturated

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q y t : V} {k : ℕ}

private lemma three_path (hc : G.Connected) {u v : V} (h : G.dist u v = 3) :
    ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v := by
  obtain ⟨r, hr⟩ := (hc u v).exists_walk_length_eq_dist
  rw [h] at hr
  cases r with
  | nil => simp at hr
  | @cons _ a _ e₁ r =>
    cases r with
    | nil => simp at hr
    | @cons _ b _ e₂ r =>
      cases r with
      | nil => simp at hr
      | @cons _ c _ e₃ r =>
        cases r with
        | nil => exact ⟨a, b, e₁, e₂, e₃⟩
        | cons e₄ r => simp only [Walk.length_cons] at hr; omega

private lemma two_le {u v w : V} (uv : G.Adj u v) (vw : G.Adj v w) :
    G.dist u w ≤ 2 := by
  simpa using G.dist_le (Walk.cons uv (Walk.cons vw Walk.nil))

private lemma port_ne (long : G.dist q y = 3) {z : V} (qz : G.Adj q z) : y ≠ z := by
  rintro rfl
  have h := dist_eq_one_iff_adj.mpr qz
  omega

private lemma port_no_edge (long : G.dist q y = 3) {z : V} (qz : G.Adj q z) :
    ¬ G.Adj y z := by
  intro yz
  have h := two_le qz yz.symm
  omega

structure Gate (G : SimpleGraph V) (B : Finset V) (y t : V) : Prop where
  member : t ∈ B
  distance : G.dist y t = 2
  only_even : ∀ v ∈ B, Even (G.dist y v) → v = y ∨ v = t
  radius : ∀ v ∈ B, G.dist y v ≤ 3

lemma Gate.only_two (gate : Gate G B y t) {v : V} (vb : v ∈ B)
    (two : G.dist y v = 2) : v = t := by
  rcases gate.only_even v vb (by rw [two]; decide) with rfl | h
  · simp at two
  · exact h

lemma Gate.boundary (gate : Gate G B y t) {u v : V}
    (near : u = y ∨ G.Adj y u) (vb : v ∈ B)
    (far : ¬ (v = y ∨ G.Adj y v)) (uv : G.Adj u v) : v = t := by
  rcases near with rfl | yu
  · exact (far (Or.inr uv)).elim
  apply gate.only_two vb
  exact Graph189LowDegreeTwo.two_edges yu uv
    (fun e => far (Or.inl e.symm)) (fun e => far (Or.inr e))

lemma gate_exists (hc : G.Connected) (conB : (G.induce (B : Set V)).Connected)
    (yb : y ∈ B) (long : G.dist q y = 3)
    (other : ∃ z ∈ B, G.Adj q z)
    (sat : (B.filter (fun v => Even (G.dist y v))).card ≤ 2) :
    ∃ t, Gate G B y t := by
  classical
  obtain ⟨t, tb, ht⟩ : ∃ t ∈ B, G.dist y t = 2 := by
    by_contra! none
    obtain ⟨z, zb, qz⟩ := other
    have yz := Graph189AdjacentCut.universal_of_no_two conB yb none z zb
      (port_ne long qz).symm
    exact port_no_edge long qz yz
  have ne : y ≠ t := by rintro rfl; simp at ht
  let E := B.filter (fun v => Even (G.dist y v))
  have sub : ({y, t} : Finset V) ⊆ E := by
    intro v hv
    rcases (show v = y ∨ v = t by simpa using hv) with rfl | rfl
    · simp [E, yb]
    · simp [E, tb, ht]
  have eq : E = {y, t} := by
    symm
    apply Finset.eq_of_subset_of_card_le sub
    change E.card ≤ ({y, t} : Finset V).card
    simpa [Finset.card_pair ne] using sat
  have only : ∀ v ∈ B, Even (G.dist y v) → v = y ∨ v = t := by
    intro v vb even
    have mem : v ∈ E := mem_filter.mpr ⟨vb, even⟩
    simpa [eq] using mem
  refine ⟨t, tb, ht, only, ?_⟩
  intro v vb
  by_contra! far
  obtain ⟨r⟩ := conB (⟨y, yb⟩ : B) (⟨v, vb⟩ : B)
  obtain ⟨a, b, ha, hb, ab, _⟩ := Graph189CutSides.walk_exits
    (fun w : B => G.dist y w.val ≤ 3) r (by simp) (by simpa using far)
  have edge : G.Adj a.val b.val := ab
  have step := edge.diff_dist_adj (u := y)
  have four : G.dist y b.val = 4 := by omega
  rcases only b.val b.property (by rw [four]; decide) with h | h
  · rw [h] at four; simp at four
  · rw [h, ht] at four; omega

private lemma port_near (gate : Gate G B y t) (yp : G.Adj p y)
    {u : V} (ub : u ∈ B) (pu : G.Adj p u) :
    (u = y ∨ G.Adj y u) ∨ u = t := by
  by_cases h : u = y ∨ G.Adj y u
  · exact Or.inl h
  right
  apply gate.only_two ub
  exact Graph189LowDegreeTwo.two_edges yp.symm pu
    (fun e => h (Or.inl e.symm)) (fun e => h (Or.inr e))

lemma gate_outside_adj (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p, q})
    (npq : ¬ G.Adj p q) (yb : y ∈ B) (yp : G.Adj p y)
    (long : G.dist q y = 3) (gate : Gate G B y t)
    {w : V} (wb : w ∈ B) (outside : ¬ (w = y ∨ G.Adj y w)) (wt : w ≠ t) :
    G.Adj t w := by
  have zero : G.dist y w ≠ 0 := by
    intro h
    exact outside (Or.inl (hc.dist_eq_zero_iff.mp h).symm)
  have one : G.dist y w ≠ 1 := fun h => outside (Or.inr (dist_eq_one_iff_adj.mp h))
  have two : G.dist y w ≠ 2 := fun h => wt (gate.only_two wb h)
  have three : G.dist y w = 3 := by have h := gate.radius w wb; omega
  obtain ⟨u, v, yu, uv, vw⟩ := three_path hc three
  rcases sides.cover u with ua | ub | us
  · exact (sides.no_cross u ua y yb yu.symm).elim
  · rcases sides.cover v with va | vb | vs
    · exact (sides.no_cross v va u ub uv.symm).elim
    · by_cases near : v = y ∨ G.Adj y v
      · exact (wt (gate.boundary near wb outside vw)).elim
      · have vt := gate.boundary (Or.inr yu) vb near uv
        exact vt ▸ vw
    · rcases (show v = p ∨ v = q by simpa using vs) with rfl | rfl
      · rcases port_near gate yp wb vw with h | h
        · exact (outside h).elim
        · exact (wt h).elim
      · have h := two_le uv.symm yu.symm
        omega
  · rcases (show u = p ∨ u = q by simpa using us) with up | uq
    · subst u
      rcases sides.cover v with va | vb | vs
      · exact (sides.no_cross v va w wb vw).elim
      · rcases port_near gate yp vb uv with near | vt
        · exact (wt (gate.boundary near wb outside vw)).elim
        · exact vt ▸ vw
      · rcases (show v = p ∨ v = q by simpa using vs) with vp | vq
        · subst v
          exact (G.loopless.irrefl p uv).elim
        · subst v
          exact (npq uv).elim
    · subst u
      have h := dist_eq_one_iff_adj.mpr yu.symm
      omega

lemma gate_not_port (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p, q})
    (npq : ¬ G.Adj p q) (yb : y ∈ B) (yp : G.Adj p y)
    (long : ∀ u ∈ B, G.Adj p u → G.dist q u = 3)
    (other : ∃ z ∈ B, G.Adj q z) (gate : Gate G B y t) : ¬ G.Adj p t := by
  intro pt
  obtain ⟨z, zb, qz⟩ := other
  have outside : ¬ (z = y ∨ G.Adj y z) := by
    rintro (zy | h)
    · exact port_ne (long y yb yp) qz zy.symm
    · exact port_no_edge (long y yb yp) qz h
  have zt : z ≠ t := (port_ne (long t gate.member pt) qz).symm
  have tz := gate_outside_adj hc sides npq yb yp (long y yb yp) gate zb outside zt
  exact port_no_edge (long t gate.member pt) qz tz

lemma ports_in_closed (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p, q})
    (npq : ¬ G.Adj p q) (yb : y ∈ B) (yp : G.Adj p y)
    (long : ∀ u ∈ B, G.Adj p u → G.dist q u = 3)
    (other : ∃ z ∈ B, G.Adj q z) (gate : Gate G B y t)
    {u : V} (ub : u ∈ B) (pu : G.Adj p u) : u = y ∨ G.Adj y u := by
  rcases port_near gate yp ub pu with h | rfl
  · exact h
  · exact (gate_not_port hc sides npq yb yp long other gate pu).elim

lemma nonport_even (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p, q})
    (npq : ¬ G.Adj p q) (yb : y ∈ B) (yp : G.Adj p y)
    (long : ∀ u ∈ B, G.Adj p u → G.dist q u = 3)
    (other : ∃ z ∈ B, G.Adj q z) (gate : Gate G B y t)
    (absent : ∀ u ∈ B, G.Adj p u → ¬ G.Adj u t)
    {w : V} (wb : w ∈ B) (pw : ¬ G.Adj p w) (qw : ¬ G.Adj q w) (wt : w ≠ t) :
    Even (G.dist p w) := by
  have pne : p ≠ w := fun e => Finset.disjoint_left.mp sides.right_cut wb (by simp [e])
  by_cases near : w = y ∨ G.Adj y w
  · rcases near with rfl | yw
    · exact (pw yp).elim
    · rw [Graph189LowDegreeTwo.two_edges yp yw pne pw]
      decide
  have lo := hc.one_lt_dist_of_ne_of_not_adj pne pw
  have upper := hc.dist_triangle (u := p) (v := y) (w := w)
  rw [dist_eq_one_iff_adj.mpr yp] at upper
  have radius := gate.radius w wb
  have not_three : G.dist p w ≠ 3 := by
    intro three
    obtain ⟨u, v, pu, uv, vw⟩ := three_path hc three
    rcases sides.cover u with ua | ub | us
    · rcases sides.cover v with va | vb | vs
      · exact sides.no_cross v va w wb vw
      · exact sides.no_cross u ua v vb uv
      · rcases (show v = p ∨ v = q by simpa using vs) with rfl | rfl
        · exact pw vw
        · exact qw vw
    · have unear := ports_in_closed hc sides npq yb yp long other gate ub pu
      rcases sides.cover v with va | vb | vs
      · exact sides.no_cross v va u ub uv.symm
      · by_cases vnear : v = y ∨ G.Adj y v
        · exact wt (gate.boundary vnear wb near vw)
        · have vt := gate.boundary unear vb vnear uv
          exact absent u ub pu (vt ▸ uv)
      · rcases (show v = p ∨ v = q by simpa using vs) with rfl | rfl
        · exact pw vw
        · exact qw vw
    · rcases (show u = p ∨ u = q by simpa using us) with up | uq
      · subst u
        exact G.loopless.irrefl p pu
      · subst u
        exact npq pu
  have h : G.dist p w = 2 ∨ G.dist p w = 4 := by omega
  rcases h with h | h <;> rw [h] <;> decide

lemma nonports_from_gate (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p, q})
    (cap : ∀ v, G.distEven v ≤ k + 1) (pq : G.dist p q = 2)
    (yb : y ∈ B) (yp : G.Adj p y)
    (long : ∀ u ∈ B, G.Adj p u → G.dist q u = 3)
    (other : ∃ z ∈ B, G.Adj q z) (gate : Gate G B y t)
    (absent : ∀ u ∈ B, G.Adj p u → ¬ G.Adj u t) :
    (B.filter (fun v => ¬ G.Adj p v ∧ ¬ G.Adj q v)).card ≤ k := by
  classical
  have npq : ¬ G.Adj p q := by intro h; have := dist_eq_one_iff_adj.mpr h; omega
  have ne : p ≠ q := by intro e; simp [e] at pq
  have pout : p ∉ B := fun h => Finset.disjoint_left.mp sides.right_cut h (by simp)
  have qout : q ∉ B := fun h => Finset.disjoint_left.mp sides.right_cut h (by simp)
  have quota := Graph189AdjacentCut.quota_bonus cap B p q pout qout ne (by rw [pq]; decide)
  let E := B.filter (fun v => Even (G.dist p v))
  have sub : B.filter (fun v => ¬ G.Adj p v ∧ ¬ G.Adj q v) ⊆ insert t E := by
    intro v hv
    obtain ⟨vb, pv, qv⟩ := mem_filter.mp hv
    by_cases vt : v = t
    · exact mem_insert.mpr (Or.inl vt)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨vb,
        nonport_even hc sides npq yb yp long other gate absent vb pv qv vt⟩))
  have bound := (card_le_card sub).trans (card_insert_le t E)
  change E.card + 1 ≤ k at quota
  omega

lemma one_side (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p, q})
    (conB : (G.induce (B : Set V)).Connected)
    (cap : ∀ v, G.distEven v ≤ k + 1) (pq : G.dist p q = 2)
    (left : ∃ y ∈ B, G.Adj p y) (right : ∃ z ∈ B, G.Adj q z)
    (long : ∀ y ∈ B, G.Adj p y → G.dist q y = 3)
    (sat : ∀ y ∈ B, G.Adj p y → (B.filter (fun v => Even (G.dist y v))).card ≤ 2)
    (sizes : 2 ≤ (B.filter (fun v => G.Adj q v)).card ∨
      (B.filter (fun v => G.Adj p v)).card ≤ 1) :
    (B.filter (fun v => ¬ G.Adj p v ∧ ¬ G.Adj q v)).card ≤ k := by
  classical
  obtain ⟨y, yb, py⟩ := left
  obtain ⟨t, gate⟩ := gate_exists hc conB yb (long y yb py) right (sat y yb py)
  have npq : ¬ G.Adj p q := by intro h; have := dist_eq_one_iff_adj.mpr h; omega
  apply nonports_from_gate hc sides cap pq yb py long right gate
  intro u ub pu ut
  rcases sizes with many | few
  · have qt : ¬ G.Adj q t := fun qt => port_no_edge (long u ub pu) qt ut
    obtain ⟨z, hz, w, hw, ne⟩ := Finset.one_lt_card.mp (show
        1 < (B.filter (fun v => G.Adj q v)).card by omega)
    obtain ⟨zb, qz⟩ := mem_filter.mp hz
    obtain ⟨wb, qw⟩ := mem_filter.mp hw
    have touch {v : V} (vb : v ∈ B) (qv : G.Adj q v) : G.Adj t v := by
      apply gate_outside_adj hc sides npq yb py (long y yb py) gate vb
      · rintro (vy | e)
        · exact port_ne (long y yb py) qv vy.symm
        · exact port_no_edge (long y yb py) qv e
      · intro e
        exact qt (e ▸ qv)
    have uz : G.dist u z = 2 := Graph189LowDegreeTwo.two_edges ut (touch zb qz)
      (port_ne (long u ub pu) qz) (port_no_edge (long u ub pu) qz)
    have uw : G.dist u w = 2 := Graph189LowDegreeTwo.two_edges ut (touch wb qw)
      (port_ne (long u ub pu) qw) (port_no_edge (long u ub pu) qw)
    obtain ⟨s, gs⟩ := gate_exists hc conB ub (long u ub pu) right (sat u ub pu)
    exact ne ((gs.only_two zb uz).trans (gs.only_two wb uw).symm)
  · have eq : u = y := Finset.card_le_one.mp few u (mem_filter.mpr ⟨ub, pu⟩)
      y (mem_filter.mpr ⟨yb, py⟩)
    subst u
    have h := dist_eq_one_iff_adj.mpr ut
    have h₂ := gate.distance
    omega

lemma both_sides (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p, q})
    (conB : (G.induce (B : Set V)).Connected)
    (cap : ∀ v, G.distEven v ≤ k + 1) (pq : G.dist p q = 2)
    (left : ∃ y ∈ B, G.Adj p y) (right : ∃ z ∈ B, G.Adj q z)
    (longP : ∀ y ∈ B, G.Adj p y → G.dist q y = 3)
    (longQ : ∀ y ∈ B, G.Adj q y → G.dist p y = 3)
    (satP : ∀ y ∈ B, G.Adj p y → (B.filter (fun v => Even (G.dist y v))).card ≤ 2)
    (satQ : ∀ y ∈ B, G.Adj q y → (B.filter (fun v => Even (G.dist y v))).card ≤ 2) :
    (B.filter (fun v => ¬ G.Adj p v ∧ ¬ G.Adj q v)).card ≤ k := by
  by_cases many : 2 ≤ (B.filter (fun v => G.Adj q v)).card
  · exact one_side hc sides conB cap pq left right longP satP (Or.inl many)
  · have rev : Graph189CutSides.CutSides G A B {q, p} := by simpa [Finset.pair_comm] using sides
    have qp : G.dist q p = 2 := by rw [G.dist_comm]; exact pq
    have h := one_side hc rev conB cap qp right left longQ satQ (Or.inr (by omega))
    simpa [and_comm] using h

end Graph189H3Saturated

open SimpleGraph Finset

namespace Graph189H3Cases

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q : V} {k : ℕ}

theorem private_far_small (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (ne : p≠q) (conn : 2≤G.vertexConnectivity) (cap : ∀v,G.distEven v≤k+1)
    (pq : G.dist p q=2) {x : V} (xa : x∈A) (xp : G.Adj x p)
    (xq : G.dist x q=3) : B.card+2≤2*k := by
  classical
  have metric (v : V) (vb : v∈B) : G.dist x v=G.dist p v+1 := by
    have tri := hc.dist_triangle (u:=p) (v:=q) (w:=v)
    rw [pq] at tri
    rw [Graph189AdjacentCut.cross_metric hc sides xa vb,dist_eq_one_iff_adj.mpr xp,xq]
    omega
  have cover := Graph189AdjacentCut.two_cover B x p (by
    intro v vb
    rw [metric v vb]
    simp only [Nat.even_iff]
    omega)
  have smaller : ∀T : Finset V,T.card<({p,q}:Finset V).card →
      (G.induce {u : V | u∉T}).Connected := by
    intro T small
    rw [card_pair ne] at small
    exact Graph189CutSides.connected_after_smaller_deletion T (by omega)
  have debit := Graph189BoundaryDebit.even_quota hc sides smaller cap (Subset.refl B) xa
  have no : ¬G.Adj x q := by
    intro h
    have one := dist_eq_one_iff_adj.mpr h
    omega
  have support : (Graph189PortLabels.support G {p,q} x).card=1 := by
    simp [Graph189PortLabels.support,Finset.filter_insert,Finset.filter_singleton,xp,no]
  rw [card_pair ne,support] at debit
  have pB : p∉B := fun h => Finset.disjoint_left.mp sides.right_cut h (by simp)
  have qB : q∉B := fun h => Finset.disjoint_left.mp sides.right_cut h (by simp)
  have quota := Graph189AdjacentCut.quota_bonus cap B p q pB qB ne (by rw [pq]; decide)
  omega

theorem gate_saturation (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (cap : ∀v,G.distEven v≤k+1) (size : (A.filter (G.Adj p)).card+1=k)
    {y : V} (yb : y∈B) (py : G.Adj p y) :
    (B.filter (fun v => Even (G.dist y v))).card≤2 := by
  classical
  let P := A.filter (G.Adj p)
  let E := B.filter (fun v => Even (G.dist y v))
  have dis : Disjoint P E := sides.apart.mono (filter_subset _ _) (filter_subset _ _)
  have sub : P∪E⊆univ.filter (fun v => Even (G.dist y v)) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hv with vp|ve
    · obtain ⟨va,pv⟩ := mem_filter.mp vp
      rw [G.dist_comm,Graph189PortDifference.cross_two hc sides va yb pv.symm py]
      decide
    · exact (mem_filter.mp ve).2
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis] at bound
  have quota : (univ.filter (fun v => Even (G.dist y v))).card≤k+1 := cap y
  change P.card+1=k at size
  change E.card≤2
  omega

private theorem two_path (hc : G.Connected) {u v : V} (h : G.dist u v=2) :
    ∃z,G.Adj u z ∧ G.Adj z v := by
  obtain ⟨r,len⟩ := (hc u v).exists_walk_length_eq_dist
  rw [h] at len
  cases r with
  | nil => simp at len
  | @cons _ z _ e₁ r =>
    cases r with
    | nil => simp at len
    | @cons _ w _ e₂ r =>
      cases r with
      | nil => exact ⟨z,e₁,e₂⟩
      | cons e₃ r => simp only [Walk.length_cons] at len; omega

theorem short_iff_cross (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (npq : ¬G.Adj p q) (free : ∀v∈B,¬(G.Adj v p ∧ G.Adj v q))
    {y : V} (yb : y∈B) (py : G.Adj p y) :
    G.dist q y=2 ↔ ∃z∈B,G.Adj q z ∧ G.Adj y z := by
  constructor
  · intro short
    obtain ⟨z,qz,zy⟩ := two_path hc short
    rcases sides.cover z with za|zb|zs
    · exact (sides.no_cross z za y yb zy).elim
    · exact ⟨z,zb,qz,zy.symm⟩
    · rcases (show z=p ∨ z=q by simpa using zs) with rfl|rfl
      · exact (npq qz.symm).elim
      · exact (G.irrefl qz).elim
  · rintro ⟨z,zb,qz,yz⟩
    have ne : q≠y := fun h => Finset.disjoint_left.mp sides.right_cut yb (by simp [h])
    have no : ¬G.Adj q y := fun h => free y yb ⟨py.symm,h.symm⟩
    exact Graph189LowDegreeTwo.two_edges qz yz.symm ne no

theorem no_short_transfer (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (npq : ¬G.Adj p q) (free : ∀v∈B,¬(G.Adj v p ∧ G.Adj v q))
    (none : ∀y∈B,G.Adj p y → G.dist q y≠2) :
    ∀z∈B,G.Adj q z → G.dist p z≠2 := by
  intro z zb qz short
  have rev : Graph189CutSides.CutSides G A B {q,p} := by simpa [Finset.pair_comm] using sides
  have rq : ¬G.Adj q p := fun h => npq h.symm
  have free' : ∀v∈B,¬(G.Adj v q ∧ G.Adj v p) := fun v vb h => free v vb ⟨h.2,h.1⟩
  obtain ⟨y,yb,py,zy⟩ := (short_iff_cross hc rev rq free' zb qz).mp short
  exact none y yb py ((short_iff_cross hc sides npq free yb py).mpr ⟨z,zb,qz,zy.symm⟩)

theorem short_saturated_small (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (ne : p≠q) (cap : ∀v,G.distEven v≤k+1) (conB : (G.induce (B:Set V)).Connected)
    (free : ∀v∈B,¬(G.Adj v p ∧ G.Adj v q)) (pq : G.dist p q=2)
    (size : (A.filter (G.Adj p)).card+1=k)
    (marks : (B.filter (fun v => G.Adj p v ∨ G.Adj q v)).card≤k)
    (right : ∃z∈B,G.Adj q z) {y : V} (yb : y∈B) (py : G.Adj p y)
    (short : G.dist q y=2) : B.card+2≤2*k := by
  classical
  let P := A.filter (G.Adj p)
  have yP : y∉P := fun h => Finset.disjoint_left.mp sides.apart (mem_filter.mp h).1 yb
  have qP : q∉P := fun h => Finset.disjoint_left.mp sides.left_cut (mem_filter.mp h).1 (by simp)
  have yqne : y≠q := fun h => Finset.disjoint_left.mp sides.right_cut yb (by simp [h])
  have eyq : Even (G.dist y q) := by rw [G.dist_comm,short]; decide
  have all (a : V) (ha : a∈P) : Even (G.dist y a) := by
    obtain ⟨aa,pa⟩ := mem_filter.mp ha
    rw [G.dist_comm,Graph189PortDifference.cross_two hc sides aa yb pa.symm py]
    decide
  have none : ∀v∈B,G.dist y v≠2 := by
    intro v vb two
    have vP : v∉P := fun h => Finset.disjoint_left.mp sides.apart (mem_filter.mp h).1 vb
    have yv : y≠v := by intro h; subst v; simp at two
    have qv : q≠v := fun h => Finset.disjoint_left.mp sides.right_cut vb (by simp [h])
    have bound := Graph189AdjacentCut.quota_bonus cap (insert v P) y q
      (by simp [yv,yP]) (by simp [qv,qP]) yqne eyq
    rw [filter_eq_self.mpr (by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · rw [two]; decide
      · exact all a ha),card_insert_of_notMem vP] at bound
    change P.card+1=k at size
    omega
  have universal := Graph189AdjacentCut.universal_of_no_two conB yb none
  let N := B.filter (fun v => ¬G.Adj p v)
  have pB : p∉B := fun h => Finset.disjoint_left.mp sides.right_cut h (by simp)
  have qB : q∉B := fun h => Finset.disjoint_left.mp sides.right_cut h (by simp)
  have covered (v : V) (vn : v∈N) : Even (G.dist p v) := by
    obtain ⟨vb,np⟩ := mem_filter.mp vn
    have vy : v≠y := fun h => np (h ▸ py)
    have pv : p≠v := fun h => pB (h ▸ vb)
    rw [Graph189LowDegreeTwo.two_edges py (universal v vb vy) pv np]
    decide
  have quota := Graph189AdjacentCut.quota_bonus cap N p q
    (fun h => pB (mem_filter.mp h).1) (fun h => qB (mem_filter.mp h).1) ne (by rw [pq]; decide)
  rw [filter_eq_self.mpr covered] at quota
  obtain ⟨z,zb,qz⟩ := right
  have zp : ¬G.Adj p z := fun h => free z zb ⟨h.symm,qz.symm⟩
  have sub : insert z (B.filter (G.Adj p))⊆B.filter (fun v => G.Adj p v ∨ G.Adj q v) := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hp
    · exact mem_filter.mpr ⟨zb,Or.inr qz⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hp).1,Or.inl (mem_filter.mp hp).2⟩
  have port_bound := card_le_card sub
  rw [card_insert_of_notMem (fun h => zp (mem_filter.mp h).2)] at port_bound
  have split := card_filter_add_card_filter_not (s:=B) (G.Adj p)
  change (B.filter (G.Adj p)).card+N.card=B.card at split
  omega

end Graph189H3Cases

open SimpleGraph Finset
open Graph189H3Counts Graph189H3Shallow Graph189H3Cases

namespace Graph189H3ShallowFinal

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q : V} {k : ℕ}

def Budgets (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (p q : V) (k : ℕ) : Prop :=
  Fintype.card V ≤ 5*k-5 ∧
    ((B.card+1≤2*k ∧ A.card<2*(k-1)+(ports G A p q).card) ∨
      (A.card+1≤2*k ∧ B.card<2*(k-1)+(ports G B p q).card)) ∧
    min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3)))+
      (B.card-(2*k-2))+3≤k

private lemma split_ports :
    (B.filter (fun v => ¬G.Adj p v ∧ ¬G.Adj q v)).card+
      (ports G B p q).card=B.card := by
  classical
  have eq : B.filter (fun v => ¬G.Adj p v ∧ ¬G.Adj q v)=B\ports G B p q := by
    ext v
    simp only [ports,mem_filter,mem_sdiff]
    tauto
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

private lemma single_case (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (ne : p≠q)
    (conB : (G.induce (B:Set V)).Connected) (cap : ∀v,G.distEven v≤k+1)
    (pq : G.dist p q=2) (large : 7≤k) (big : 3*k+3≤Fintype.card V)
    (pair : ∀x y,x≠y → k≤G.degree x ∨ k≤G.degree y)
    (lowerA : k≤A.card+1) (boundP : (A.filter (G.Adj p)).card+1≤k)
    (allport : ∀x∈A,G.Adj x p ∨ G.Adj x q)
    (onlyP : ∀x∈A,G.Adj x q → G.Adj x p)
    (privateP : ∃x∈A,G.Adj x p ∧ ¬G.Adj x q)
    (shortP : ∀x∈A,G.Adj x p → ¬G.Adj x q → G.dist x q=2)
    (free : ∀v∈B,¬(G.Adj v p ∧ G.Adj v q))
    (left : ∃y∈B,G.Adj p y) (right : ∃y∈B,G.Adj q y)
    (asize : A.card+2≤2*k)
    (markA : 1≤(ports G A p q).card) (markB : 1≤(ports G B p q).card)
    (marks : (ports G B p q).card≤k) : Budgets G A B p q k := by
  classical
  obtain ⟨sizeA,x,xa,xp,xq,low,high,_,_⟩ := single_private_profile sides ne pair lowerA boundP
    allport onlyP privateP
  have allP (v : V) (va : v∈A) : G.Adj v p := (allport v va).elim id (onlyP v va)
  have filterP : A.filter (G.Adj p)=A := filter_eq_self.mpr (fun v va => (allP v va).symm)
  have sizeP : (A.filter (G.Adj p)).card+1=k := by rw [filterP]; exact sizeA
  by_cases short : ∃y∈B,G.Adj p y ∧ G.dist q y=2
  · obtain ⟨y,yb,py,dy⟩ := short
    have bsmall := short_saturated_small hc sides ne cap conB free pq sizeP marks right yb py dy
    exact small_budgets ne sides large asize (by omega) markA markB
  have long : ∀y∈B,G.Adj p y → G.dist q y=3 := by
    intro y yb py
    rcases short_other hc sides pq free yb py with h|h
    · exact (short ⟨y,yb,py,h⟩).elim
    · exact h
  have qp : G.dist q p=2 := by rw [G.dist_comm]; exact pq
  have qx : G.dist q x=2 := by rw [G.dist_comm]; exact shortP x xa xp xq
  have highB (y : V) (yb : y∈B) : k≤G.degree y :=
    high y (fun e => Finset.disjoint_left.mp sides.apart xa (e ▸ yb))
  have qcontact : ∃y∈B,G.Adj y q := by
    obtain ⟨y,yb,qy⟩ := right
    exact ⟨y,yb,qy.symm⟩
  have many := opposite_ports_two sides ne cap free qp xa xp qx highB qcontact
  have sat : ∀y∈B,G.Adj p y → (B.filter (fun v => Even (G.dist y v))).card≤2 := by
    intro y yb py
    exact gate_saturation hc sides cap sizeP yb py
  have nonports := Graph189H3Saturated.one_side hc sides conB cap pq left right long sat (Or.inl many)
  have split := split_ports (G:=G) (B:=B) (p:=p) (q:=q)
  have total := Graph189AdjacentCut.total sides ne
  omega

theorem solve (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (ne : p≠q)
    (conB : (G.induce (B:Set V)).Connected) (cap : ∀v,G.distEven v≤k+1)
    (large : 7≤k) (big : 3*k+3≤Fintype.card V) (floor : 4*k≤Fintype.card V+5)
    (minimum : 3≤G.minDegree) (conn : 2≤G.vertexConnectivity)
    (pair : ∀x y,x≠y → k≤G.degree x ∨ k≤G.degree y) (lowerA : k≤A.card+1)
    (common : ∃c∈A,G.Adj c p ∧ G.Adj c q)
    (free : ∀v∈B,¬(G.Adj v p ∧ G.Adj v q))
    (shallow : ∀x∈A,k≤G.degree x → G.Adj x p ∨ G.Adj x q)
    (nearP : ∀x∈A,G.Adj x p → G.dist x q≤2)
    (nearQ : ∀x∈A,G.Adj x q → G.dist x p≤2)
    (npq : ¬G.Adj p q) : Budgets G A B p q k := by
  classical
  obtain ⟨c,ca,cp,cq⟩ := common
  have common : ∃c∈A,G.Adj c p ∧ G.Adj c q := ⟨c,ca,cp,cq⟩
  have pq : G.dist p q=2 := Graph189LowDegreeTwo.two_edges cp.symm cq ne npq
  have qp : G.dist q p=2 := by rw [G.dist_comm]; exact pq
  have rev : Graph189CutSides.CutSides G A B {q,p} := by simpa [Finset.pair_comm] using sides
  have free' : ∀v∈B,¬(G.Adj v q ∧ G.Adj v p) := fun v vb h => free v vb ⟨h.2,h.1⟩
  have smaller (T : Finset V) (h : T.card<2) : (G.induce {v : V | v∉T}).Connected :=
    Graph189CutSides.connected_after_smaller_deletion T (h.trans_le conn)
  have smallerS (T : Finset V) (h : T.card<({p,q}:Finset V).card) :
      (G.induce {v : V | v∉T}).Connected := smaller T (by simpa [ne] using h)
  obtain ⟨_,bp⟩ := sides.contacts_of_minimum smallerS (show p∈({p,q}:Finset V) by simp)
  obtain ⟨_,bq⟩ := sides.contacts_of_minimum smallerS (show q∈({p,q}:Finset V) by simp)
  have left : ∃y∈B,G.Adj p y := by obtain ⟨y,yb,yp⟩ := bp; exact ⟨y,yb,yp.symm⟩
  have right : ∃y∈B,G.Adj q y := by obtain ⟨y,yb,yq⟩ := bq; exact ⟨y,yb,yq.symm⟩
  have boundP := gate_bound hc sides cap conB free bp bq
  have boundQ := gate_bound hc rev cap conB free' bq bp
  have asize := shallow_size pair shallow boundP boundQ common
  have markA : 1≤(ports G A p q).card := card_pos.mpr
    ⟨c,mem_filter.mpr ⟨ca,Or.inl cp.symm⟩⟩
  have markB : 1≤(ports G B p q).card := by
    obtain ⟨y,yb,py⟩ := left
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨yb,Or.inl py⟩⟩
  have marks := common_port_bound hc sides cap ca cp cq
  have finish (bsmall : B.card+2≤2*k) : Budgets G A B p q k :=
    small_budgets ne sides large asize (by omega) markA markB
  by_cases nonport : ∃z∈A,¬G.Adj z p ∧ ¬G.Adj z q
  · obtain ⟨z,za,zp,zq⟩ := nonport
    have low := minimum.trans (G.minDegree_le_degree z)
    exact finish (nonport_small hc sides ne conn cap pair shallow nearP nearQ common za zp zq (by omega))
  have allport (v : V) (va : v∈A) : G.Adj v p ∨ G.Adj v q := by
    by_contra! h
    exact nonport ⟨v,va,h⟩
  have shortP (v : V) (va : v∈A) (vp : G.Adj v p) (vq : ¬G.Adj v q) : G.dist v q=2 := by
    have vne : v≠q := fun e => Finset.disjoint_left.mp sides.left_cut va (by simp [e])
    have lo := (hc v q).one_lt_dist_of_ne_of_not_adj vne vq
    have hi := nearP v va vp
    omega
  have shortQ (v : V) (va : v∈A) (vq : G.Adj v q) (vp : ¬G.Adj v p) : G.dist v p=2 := by
    have vne : v≠p := fun e => Finset.disjoint_left.mp sides.left_cut va (by simp [e])
    have lo := (hc v p).one_lt_dist_of_ne_of_not_adj vne vp
    have hi := nearQ v va vq
    omega
  by_cases privateP : ∃x∈A,G.Adj x p ∧ ¬G.Adj x q
  · by_cases privateQ : ∃x∈A,G.Adj x q ∧ ¬G.Adj x p
    · obtain ⟨x,xa,xp,xq⟩ := privateP
      obtain ⟨z,za,zq,zp⟩ := privateQ
      have source_ports (v : V) (va : v∈A) : G.Adj p v ∨ G.Adj q v :=
        (allport v va).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
      have sourceP (v : V) (va : v∈A) (pv : G.Adj p v) (qv : ¬G.Adj q v) : G.dist q v=2 := by
        rw [G.dist_comm]
        exact shortP v va pv.symm (fun h => qv h.symm)
      have sourceQ (v : V) (va : v∈A) (qv : G.Adj q v) (pv : ¬G.Adj p v) : G.dist p v=2 := by
        rw [G.dist_comm]
        exact shortQ v va qv.symm (fun h => pv h.symm)
      have mirror := mirror_bound hc sides smaller ne pq cap ca cp cq xa xp (shortP x xa xp xq)
        za zq (shortQ z za zq zp) source_ports sourceP sourceQ
      have census := port_census (G:=G) (A:=A) (p:=p) (q:=q)
      have noempty : A.filter (fun v => ¬G.Adj v p ∧ ¬G.Adj v q)=∅ := by
        apply filter_eq_empty_iff.mpr
        intro v va h
        exact (allport v va).elim h.1 h.2
      have common_eq : A.filter (fun v => G.Adj v p ∧ G.Adj v q)=commons G A p q := by
        ext v
        simp only [commons,mem_filter]
        have hp := G.adj_comm (u:=v) (v:=p)
        have hq := G.adj_comm (u:=v) (v:=q)
        tauto
      rw [noempty,card_empty,common_eq,Nat.add_zero] at census
      have total := Graph189AdjacentCut.total sides ne
      have rigid : k=8 ∧ Fintype.card V=27 ∧ (shorts G B p q).card=0 ∧
          (A.filter (G.Adj p)).card+1=k ∧ (A.filter (G.Adj q)).card+1=k := by omega
      obtain ⟨k8,n27,zero,sizeP,sizeQ⟩ := rigid
      have noP (y : V) (yb : y∈B) (py : G.Adj p y) : G.dist q y≠2 := by
        intro h
        have member : y∈shorts G B p q := mem_filter.mpr ⟨yb,Or.inl ⟨py,h⟩⟩
        have pos := card_pos.mpr ⟨y,member⟩
        omega
      have noQ (y : V) (yb : y∈B) (qy : G.Adj q y) : G.dist p y≠2 := by
        intro h
        have member : y∈shorts G B p q := mem_filter.mpr ⟨yb,Or.inr ⟨qy,h⟩⟩
        have pos := card_pos.mpr ⟨y,member⟩
        omega
      have longP (y : V) (yb : y∈B) (py : G.Adj p y) : G.dist q y=3 :=
        (short_other hc sides pq free yb py).resolve_left (noP y yb py)
      have longQ (y : V) (yb : y∈B) (qy : G.Adj q y) : G.dist p y=3 :=
        (short_other hc rev qp free' yb qy).resolve_left (noQ y yb qy)
      have satP (y : V) (yb : y∈B) (py : G.Adj p y) :
          (B.filter (fun v => Even (G.dist y v))).card≤2 := gate_saturation hc sides cap sizeP yb py
      have satQ (y : V) (yb : y∈B) (qy : G.Adj q y) :
          (B.filter (fun v => Even (G.dist y v))).card≤2 := gate_saturation hc rev cap sizeQ yb qy
      have nb := Graph189H3Saturated.both_sides hc sides conB cap pq left right longP longQ satP satQ
      have split := split_ports (G:=G) (B:=B) (p:=p) (q:=q)
      unfold Budgets
      omega
    · have onlyP (v : V) (va : v∈A) (vq : G.Adj v q) : G.Adj v p := by
        by_contra vp
        exact privateQ ⟨v,va,vq,vp⟩
      exact single_case hc sides ne conB cap pq large big pair lowerA boundP allport onlyP privateP shortP
        free left right asize markA markB marks
  · by_cases privateQ : ∃x∈A,G.Adj x q ∧ ¬G.Adj x p
    · have onlyQ (v : V) (va : v∈A) (vp : G.Adj v p) : G.Adj v q := by
        by_contra vq
        exact privateP ⟨v,va,vp,vq⟩
      have allport' (v : V) (va : v∈A) : G.Adj v q ∨ G.Adj v p := (allport v va).symm
      have mA : 1≤(ports G A q p).card := by simpa [ports,or_comm] using markA
      have mB : 1≤(ports G B q p).card := by simpa [ports,or_comm] using markB
      have ms : (ports G B q p).card≤k := by simpa [ports,or_comm] using marks
      have h := single_case hc rev ne.symm conB cap qp large big pair lowerA boundQ allport' onlyQ
        privateQ shortQ free' right left asize mA mB ms
      simpa [Budgets,ports,or_comm] using h
    · have all (v : V) (va : v∈A) : G.Adj v p ∧ G.Adj v q := by
        rcases allport v va with vp|vq
        · refine ⟨vp,?_⟩
          by_contra h
          exact privateP ⟨v,va,vp,h⟩
        · refine ⟨?_,vq⟩
          by_contra h
          exact privateQ ⟨v,va,vq,h⟩
      have filterP : A.filter (G.Adj p)=A := filter_eq_self.mpr (fun v va => (all v va).1.symm)
      have filterQ : A.filter (G.Adj q)=A := filter_eq_self.mpr (fun v va => (all v va).2.symm)
      have sizeA : A.card+1=k := by rw [filterP] at boundP; omega
      have sizeP : (A.filter (G.Adj p)).card+1=k := by rw [filterP]; exact sizeA
      have sizeQ : (A.filter (G.Adj q)).card+1=k := by rw [filterQ]; exact sizeA
      by_cases short : ∃y∈B,G.Adj p y ∧ G.dist q y=2
      · obtain ⟨y,yb,py,dy⟩ := short
        exact finish (short_saturated_small hc sides ne cap conB free pq sizeP marks right yb py dy)
      have noP (y : V) (yb : y∈B) (py : G.Adj p y) : G.dist q y≠2 :=
        fun h => short ⟨y,yb,py,h⟩
      have noQ := no_short_transfer hc sides npq free noP
      have longP (y : V) (yb : y∈B) (py : G.Adj p y) : G.dist q y=3 :=
        (short_other hc sides pq free yb py).resolve_left (noP y yb py)
      have longQ (y : V) (yb : y∈B) (qy : G.Adj q y) : G.dist p y=3 :=
        (short_other hc rev qp free' yb qy).resolve_left (noQ y yb qy)
      have satP (y : V) (yb : y∈B) (py : G.Adj p y) :
          (B.filter (fun v => Even (G.dist y v))).card≤2 := gate_saturation hc sides cap sizeP yb py
      have satQ (y : V) (yb : y∈B) (qy : G.Adj q y) :
          (B.filter (fun v => Even (G.dist y v))).card≤2 := gate_saturation hc rev cap sizeQ yb qy
      have nb := Graph189H3Saturated.both_sides hc sides conB cap pq left right longP longQ satP satQ
      have split := split_ports (G:=G) (B:=B) (p:=p) (q:=q)
      have total := Graph189AdjacentCut.total sides ne
      omega

end Graph189H3ShallowFinal

open SimpleGraph Finset
open Graph189H3Counts Graph189H3Cases Graph189H3ShallowFinal

namespace Graph189H3DeepFinal

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q : V}

theorem solve (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (ne : p≠q)
    (cap : ∀v,G.distEven v≤G.secondSmallestDegree+1)
    (seven : 7≤G.secondSmallestDegree)
    (big : 3*G.secondSmallestDegree+3≤Fintype.card V)
    (conn : 2≤G.vertexConnectivity) (pq : G.dist p q=2)
    (common : ∃c∈A,G.Adj c p ∧ G.Adj c q)
    (free : ∀v∈B,¬(G.Adj v p ∧ G.Adj v q))
    (deep : ∃x,Graph189DeepCommonPair.Deep G A {p,q} x) :
    Budgets G A B p q G.secondSmallestDegree := by
  classical
  obtain ⟨c,ca,cp,cq⟩ := common
  obtain ⟨x,dx⟩ := deep
  have smaller (T : Finset V) (h : T.card<2) : (G.induce {v : V | v∉T}).Connected :=
    Graph189CutSides.connected_after_smaller_deletion T (h.trans_le conn)
  have smallerS (T : Finset V) (h : T.card<({p,q}:Finset V).card) :
      (G.induce {v : V | v∉T}).Connected := smaller T (by simpa [ne] using h)
  obtain ⟨_,bp⟩ := sides.contacts_of_minimum smallerS (show p∈({p,q}:Finset V) by simp)
  obtain ⟨_,bq⟩ := sides.contacts_of_minimum smallerS (show q∈({p,q}:Finset V) by simp)
  have markA : 1≤(ports G A p q).card := card_pos.mpr
    ⟨c,mem_filter.mpr ⟨ca,Or.inl cp.symm⟩⟩
  have markB : 1≤(ports G B p q).card := by
    obtain ⟨y,yb,yp⟩ := bp
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨yb,Or.inl yp.symm⟩⟩
  have marks := common_port_bound hc sides cap ca cp cq
  have nonports := Graph189MixedDeepCounts.nonports hc cap sides
    (show ({p,q}:Finset V).card≤G.vertexConnectivity by simpa [ne] using conn) dx
  change (B\B.filter (fun y => ∃i∈({p,q}:Finset V),G.Adj i y)).card+
    ({p,q}:Finset V).card≤G.secondSmallestDegree+1 at nonports
  have debit : (B\ports G B p q).card+2≤G.secondSmallestDegree+1 := by
    simpa [ports,ne] using nonports
  have split := card_sdiff_add_card_eq_card (show ports G B p q⊆B from filter_subset _ _)
  have bsize : B.card+1≤2*G.secondSmallestDegree := by omega
  have finish (asize : A.card+2≤2*G.secondSmallestDegree) :
      Budgets G A B p q G.secondSmallestDegree :=
    small_budgets ne sides seven asize bsize markA markB
  have rev : Graph189CutSides.CutSides G A B {q,p} := by simpa [Finset.pair_comm] using sides
  have qp : G.dist q p=2 := by rw [G.dist_comm]; exact pq
  have free' : ∀v∈B,¬(G.Adj v q ∧ G.Adj v p) := fun v vb h => free v vb ⟨h.2,h.1⟩
  by_cases far : ∃y∈B,(G.Adj p y ∧ G.dist q y=3) ∨ (G.Adj q y ∧ G.dist p y=3)
  · obtain ⟨y,yb,hy⟩ := far
    rcases hy with ⟨py,qy⟩|⟨qy,py⟩
    · exact finish (private_far_small hc sides.swap ne conn cap pq yb py.symm
        (by rw [G.dist_comm]; exact qy))
    · exact finish (private_far_small hc rev.swap ne.symm conn cap qp yb qy.symm
        (by rw [G.dist_comm]; exact py))
  have shortP (y : V) (yb : y∈B) (py : G.Adj p y) : G.dist q y=2 := by
    rcases short_other hc sides pq free yb py with h|h
    · exact h
    · exact (far ⟨y,yb,Or.inl ⟨py,h⟩⟩).elim
  have shortQ (y : V) (yb : y∈B) (qy : G.Adj q y) : G.dist p y=2 := by
    rcases short_other hc rev qp free' yb qy with h|h
    · exact h
    · exact (far ⟨y,yb,Or.inr ⟨qy,h⟩⟩).elim
  have eq : shorts G B p q=ports G B p q := by
    ext y
    simp only [shorts,ports,mem_filter]
    constructor
    · rintro ⟨yb,h|h⟩
      · exact ⟨yb,Or.inl h.1⟩
      · exact ⟨yb,Or.inr h.1⟩
    · rintro ⟨yb,h|h⟩
      · exact ⟨yb,Or.inl ⟨h,shortP y yb h⟩⟩
      · exact ⟨yb,Or.inr ⟨h,shortQ y yb h⟩⟩
  obtain ⟨y,yb,yp⟩ := bp
  obtain ⟨z,zb,zq⟩ := bq
  have yq : G.dist y q=2 := by rw [G.dist_comm]; exact shortP y yb yp.symm
  have zp : G.dist z p=2 := by rw [G.dist_comm]; exact shortQ z zb zq.symm
  have bound := deep_bound hc sides smaller ne pq cap ca cp cq yb yp yq zb zq zp
  rw [eq] at bound
  have total := Graph189AdjacentCut.total sides ne
  omega

end Graph189H3DeepFinal

open SimpleGraph Finset
open Graph189H3Counts Graph189H3Shallow Graph189H3Cases

namespace Graph189H3FinalParts

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q : V}

theorem shallow_all (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (ne : p≠q)
    (conB : (G.induce (B:Set V)).Connected)
    (cap : ∀v,G.distEven v≤G.secondSmallestDegree+1)
    (seven : 7≤G.secondSmallestDegree)
    (big : 3*G.secondSmallestDegree+3≤Fintype.card V)
    (floor : 4*G.secondSmallestDegree≤Fintype.card V+5)
    (minimum : 3≤G.minDegree) (conn : 2≤G.vertexConnectivity)
    (common : ∃c∈A,G.Adj c p ∧ G.Adj c q)
    (free : ∀v∈B,¬(G.Adj v p ∧ G.Adj v q))
    (shallow : ∀x∈A,G.secondSmallestDegree≤G.degree x → G.Adj x p ∨ G.Adj x q)
    (npq : ¬G.Adj p q) :
    Graph189H3ShallowFinal.Budgets G A B p q G.secondSmallestDegree := by
  classical
  obtain ⟨c,ca,cp,cq⟩ := common
  have common : ∃c∈A,G.Adj c p ∧ G.Adj c q := ⟨c,ca,cp,cq⟩
  have pq : G.dist p q=2 := Graph189LowDegreeTwo.two_edges cp.symm cq ne npq
  have qp : G.dist q p=2 := by rw [G.dist_comm]; exact pq
  have rev : Graph189CutSides.CutSides G A B {q,p} := by
    simpa [Finset.pair_comm] using sides
  have free' : ∀v∈B,¬(G.Adj v q ∧ G.Adj v p) :=
    fun v vb h => free v vb ⟨h.2,h.1⟩
  have smaller (T : Finset V) (h : T.card<({p,q}:Finset V).card) :
      (G.induce {v : V | v∉T}).Connected := by
    rw [card_pair ne] at h
    exact Graph189CutSides.connected_after_smaller_deletion T (h.trans_le conn)
  obtain ⟨_,bp⟩ := sides.contacts_of_minimum smaller (show p∈({p,q}:Finset V) by simp)
  obtain ⟨_,bq⟩ := sides.contacts_of_minimum smaller (show q∈({p,q}:Finset V) by simp)
  have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G)
  have boundP := gate_bound hc sides cap conB free bp bq
  have boundQ := gate_bound hc rev cap conB free' bq bp
  have asize := shallow_size pair shallow boundP boundQ common
  have markA : 1≤(ports G A p q).card := card_pos.mpr
    ⟨c,mem_filter.mpr ⟨ca,Or.inl cp.symm⟩⟩
  have markB : 1≤(ports G B p q).card := by
    obtain ⟨b,bb,bp⟩ := bp
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨bb,Or.inl bp.symm⟩⟩
  have finish (bsmall : B.card+2≤2*G.secondSmallestDegree) :
      Graph189H3ShallowFinal.Budgets G A B p q G.secondSmallestDegree :=
    small_budgets ne sides seven asize (by omega) markA markB
  by_cases farP : ∃x∈A,G.Adj x p ∧ G.dist x q=3
  · obtain ⟨x,xa,xp,xq⟩ := farP
    exact finish (private_far_small hc sides ne conn cap pq xa xp xq)
  by_cases farQ : ∃x∈A,G.Adj x q ∧ G.dist x p=3
  · obtain ⟨x,xa,xq,xp⟩ := farQ
    exact finish (private_far_small hc rev ne.symm conn cap qp xa xq xp)
  have nearP (x : V) (xa : x∈A) (xp : G.Adj x p) : G.dist x q≤2 := by
    have tri := hc.dist_triangle (u:=x) (v:=p) (w:=q)
    rw [dist_eq_one_iff_adj.mpr xp,pq] at tri
    have notthree : G.dist x q≠3 := fun h => farP ⟨x,xa,xp,h⟩
    omega
  have nearQ (x : V) (xa : x∈A) (xq : G.Adj x q) : G.dist x p≤2 := by
    have tri := hc.dist_triangle (u:=x) (v:=q) (w:=p)
    rw [dist_eq_one_iff_adj.mpr xq,qp] at tri
    have notthree : G.dist x p≠3 := fun h => farQ ⟨x,xa,xq,h⟩
    omega
  exact Graph189H3ShallowFinal.solve hc sides ne conB cap seven big floor minimum conn
    pair (Graph189AdjacentCut.side_lower sides ne minimum).2 common free shallow nearP nearQ npq

end Graph189H3FinalParts

open SimpleGraph Finset

theorem OMA.solution :
    OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
  unfold OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3
  dsimp only
  intro V _ _ _ G _ hc point seven big floor minimum conn A B p q ne raw _ conB free npq common _
  classical
  obtain ⟨an,bn,ab,as_,bs,cover,cross⟩ := raw
  have sides : Graph189CutSides.CutSides G A B {p,q} :=
    ⟨an,bn,ab,as_,bs,cover,cross⟩
  have cap (v : V) : G.distEven v≤G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm 1] using point v
  obtain ⟨c,ca,hit⟩ := common
  have cp := hit p (by simp)
  have cq := hit q (by simp)
  have common : ∃c∈A,G.Adj c p ∧ G.Adj c q := ⟨c,ca,cp,cq⟩
  have pq : G.dist p q=2 := Graph189LowDegreeTwo.two_edges cp.symm cq ne npq
  have answer : Graph189H3ShallowFinal.Budgets G A B p q G.secondSmallestDegree := by
    by_cases deep : ∃x,Graph189DeepCommonPair.Deep G A {p,q} x
    · exact Graph189H3DeepFinal.solve hc sides ne cap seven big (by omega) pq common free deep
    have shallow (x : V) (xa : x∈A) (high : G.secondSmallestDegree≤G.degree x) :
        G.Adj x p ∨ G.Adj x q := by
      by_contra! h
      apply deep
      refine ⟨x,xa,high,?_⟩
      intro i hi ix
      rcases (show i=p ∨ i=q by simpa using hi) with rfl|rfl
      · exact h.1 ix.symm
      · exact h.2 ix.symm
    exact Graph189H3FinalParts.shallow_all hc sides ne conB cap seven big floor minimum
      (by omega) common free shallow npq
  have marks (X : Finset V) :
      X.filter (fun x => ∃i∈({p,q}:Finset V),G.Adj i x)=Graph189H3Counts.ports G X p q := by
    ext x
    simp [Graph189H3Counts.ports]
  rw [marks A,marks B]
  exact answer
