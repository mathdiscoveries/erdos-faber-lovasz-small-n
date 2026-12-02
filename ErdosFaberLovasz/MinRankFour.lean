/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosFaberLovasz.Basic

import Mathlib.Tactic

/-!
# Minimum-Rank-4 EFL and List-EFL Across All $1 \le n \le 18$

Formalizes the general intersection-degree bound and minimum-rank-4 EFL across all $1 \le n \le 18$:
1. **Generalized Intersection-Degree Bound (`intersecting_edges_through_vertex_le` &
   `intersecting_edges_le`)**:
   For any `H : LinearHypergraph V` on `Fintype.card V = n`, any `e ∈ H.edges`, and any subset
   `S ⊆ H.edges.erase e` with `∀ f ∈ S, k ≤ f.card` (`2 ≤ k`), each `x ∈ e` lies in at most
   `(n - e.card) / (k - 1)` hyperedges of `S`, so `e` meets at most
   `e.card * ((n - e.card) / (k - 1))` hyperedges of `S`.
2. **Greedy Peeling & List-Edge-Coloring (`listEdgeColorable_of_backward_lt` &
   `minRankFour_degeneracy_colorable`)**:
   Ordering hyperedges by non-increasing size gives backward degree `≤ m * ((n - m) / (m - 1))`;
   for every `n ∈ {1..15, 17, 18}`, every linear hypergraph on `n` vertices with
   `∀ e ∈ H.edges, 4 ≤ e.card` satisfies `ListEdgeColorable H n` and `EdgeColorable H n`
   (`chiPrime H ≤ n`).
3. **Full $n = 16$ Resolution (`minRankFour_colorable_16` & `minRankFour_colorable_le_18`)**:
   At `n = 16`, pair-packing on `V \ e` (`intersecting_edges_le_choose_compl_div_three`) eliminates
   every hyperedge of size `≥ 5` from any minimal non-16-colorable core `S ⊆ H.edges`, while
   exact degree saturation on `4`-edges forces `|S| = 20`, global vertex degree `5`, and Playfair
   parallel classes partitioning `S` into `5` matchings of size `4` (`AG(2, 4)`), yielding a
   `5`-coloring of `S` and proving `EdgeColorable H n` (`chiPrime H ≤ n`) unconditionally for
   **all `1 ≤ n ≤ 18`**.

Generated and checked by AI systems.
-/

@[expose] public section

namespace ErdosFaberLovasz

open Finset

section DegreeAndDegeneracy

variable {V : Type*} [DecidableEq V]

theorem card_compl_finset [Fintype V] (e : Finset V) :
    (univ \ e).card = Fintype.card V - e.card := by
  have hdisj : Disjoint (univ \ e) e := disjoint_sdiff_self_left
  have hunion : (univ \ e) ∪ e = (univ : Finset V) := sdiff_union_of_subset (subset_univ e)
  have hcard : ((univ \ e) ∪ e).card = (univ \ e).card + e.card := card_union_of_disjoint hdisj
  rw [hunion, card_univ] at hcard
  omega

/-- Through a fixed vertex `x ∈ e`, every `f ∈ S` (`S ⊆ H.edges.erase e`) containing `x` sends
`f.erase x` into `univ \ e` pairwise disjointly; when `∀ f ∈ S, k ≤ f.card` (`2 ≤ k`), at most
`(Fintype.card V - e.card) / (k - 1)` hyperedges of `S` contain `x`. -/
theorem intersecting_edges_through_vertex_le [Fintype V] (H : LinearHypergraph V)
    {e : Finset V} (he : e ∈ H.edges) {S : Finset (Finset V)} (hS : S ⊆ H.edges.erase e)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : ∀ f ∈ S, k ≤ f.card) {x : V} (hxe : x ∈ e) :
    (S.filter (fun f => x ∈ f)).card ≤ (Fintype.card V - e.card) / (k - 1) := by
  let Sx := S.filter (fun f => x ∈ f)
  have hdisj : (Sx : Set (Finset V)).PairwiseDisjoint (fun f => f.erase x) := by
    intro f₁ hf₁ f₂ hf₂ hne
    rw [mem_coe, mem_filter] at hf₁ hf₂
    have h1 := mem_erase.mp (hS hf₁.1)
    have h2 := mem_erase.mp (hS hf₂.1)
    rw [Function.onFun, disjoint_left]
    intro y hy1 hy2
    rw [mem_erase] at hy1 hy2
    have hsub : ({x, y} : Finset V) ⊆ f₁ ∩ f₂ := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hf₁.2, hf₂.2⟩
      · exact mem_inter.mpr ⟨hy1.2, hy2.2⟩
    have hcard : 2 ≤ (f₁ ∩ f₂).card := by
      calc 2 = ({x, y} : Finset V).card := (card_pair hy1.1.symm).symm
        _ ≤ (f₁ ∩ f₂).card := card_le_card hsub
    have hlin := H.linear f₁ h1.2 f₂ h2.2 hne
    omega
  have hsub : Sx.biUnion (fun f => f.erase x) ⊆ univ \ e := by
    intro y hy
    rcases mem_biUnion.mp hy with ⟨f, hfSx, hyf⟩
    rw [mem_filter] at hfSx
    rw [mem_erase] at hyf
    have hf_er := mem_erase.mp (hS hfSx.1)
    rw [mem_sdiff]
    refine ⟨mem_univ y, fun hye => ?_⟩
    have hxy_sub : ({x, y} : Finset V) ⊆ e ∩ f := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hxe, hfSx.2⟩
      · exact mem_inter.mpr ⟨hye, hyf.2⟩
    have hcard : 2 ≤ (e ∩ f).card := by
      calc 2 = ({x, y} : Finset V).card := (card_pair hyf.1.symm).symm
        _ ≤ (e ∩ f).card := card_le_card hxy_sub
    have hlin := H.linear e he f hf_er.2 hf_er.1.symm
    omega
  have hmul : Sx.card * (k - 1) ≤ Fintype.card V - e.card := by
    calc Sx.card * (k - 1)
        = ∑ _f ∈ Sx, (k - 1) := by simp
      _ ≤ ∑ f ∈ Sx, (f.erase x).card := by
        refine sum_le_sum fun f hfSx => ?_
        rw [mem_filter] at hfSx
        rw [card_erase_of_mem hfSx.2]
        have := hk f hfSx.1
        omega
      _ = (Sx.biUnion (fun f => f.erase x)).card := (card_biUnion hdisj).symm
      _ ≤ (univ \ e).card := card_le_card hsub
      _ = Fintype.card V - e.card := card_compl_finset e
  exact (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mpr hmul

/-- **Generalized Lemma 1.1 (`intersecting_edges_le`)**: Any `e ∈ H.edges` meets at most
`e.card * ((|V| - e.card) / (k - 1))` hyperedges of any `S ⊆ H.edges.erase e` whose members all
have cardinality `≥ k` (`2 ≤ k`). -/
theorem intersecting_edges_le [Fintype V] (H : LinearHypergraph V)
    {e : Finset V} (he : e ∈ H.edges) {S : Finset (Finset V)} (hS : S ⊆ H.edges.erase e)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : ∀ f ∈ S, k ≤ f.card) :
    (S.filter (fun f => (e ∩ f).Nonempty)).card ≤
      e.card * ((Fintype.card V - e.card) / (k - 1)) := by
  have hcov : S.filter (fun f => (e ∩ f).Nonempty) ⊆
      e.biUnion (fun x => S.filter (fun f => x ∈ f)) := by
    intro f hf
    rw [mem_filter] at hf
    rcases hf.2 with ⟨x, hx⟩
    rw [mem_inter] at hx
    exact mem_biUnion.mpr ⟨x, hx.1, mem_filter.mpr ⟨hf.1, hx.2⟩⟩
  calc (S.filter (fun f => (e ∩ f).Nonempty)).card
      ≤ (e.biUnion (fun x => S.filter (fun f => x ∈ f))).card := card_le_card hcov
    _ ≤ ∑ x ∈ e, (S.filter (fun f => x ∈ f)).card := card_biUnion_le
    _ ≤ ∑ _x ∈ e, ((Fintype.card V - e.card) / (k - 1)) :=
      sum_le_sum fun x hxe => intersecting_edges_through_vertex_le H he hS hk2 hk hxe
    _ = e.card * ((Fintype.card V - e.card) / (k - 1)) := by simp

theorem lineDegree_le_of_minRank [Fintype V] (H : LinearHypergraph V)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : ∀ f ∈ H.edges, k ≤ f.card) {e : Finset V} (he : e ∈ H.edges) :
    H.lineDegree e ≤ e.card * ((Fintype.card V - e.card) / (k - 1)) :=
  intersecting_edges_le H he (Subset.refl _) hk2 (fun f hf => hk f (mem_of_mem_erase hf))

/-- Pair-packing bound in `V \ e`: when `∀ f ∈ S, 4 ≤ f.card`, each `f ∈ S` meeting `e` has
`3 ≤ (f \ e).card`, contributing `≥ 3` disjoint pairs inside `univ \ e`, so `e` meets at most
`(|V| - e.card).choose 2 / 3` hyperedges of `S`. -/
theorem intersecting_edges_le_choose_compl_div_three [Fintype V] (H : LinearHypergraph V)
    {e : Finset V} (he : e ∈ H.edges) {S : Finset (Finset V)} (hS : S ⊆ H.edges.erase e)
    (hk4 : ∀ f ∈ S, 4 ≤ f.card) :
    (S.filter (fun f => (e ∩ f).Nonempty)).card ≤
      (Fintype.card V - e.card).choose 2 / 3 := by
  let N := S.filter (fun f => (e ∩ f).Nonempty)
  have hdisj : (N : Set (Finset V)).PairwiseDisjoint (fun f => (f \ e).powersetCard 2) := by
    intro f₁ hf₁ f₂ hf₂ hne
    rw [mem_coe, mem_filter] at hf₁ hf₂
    have h1 := (mem_erase.mp (hS hf₁.1)).2
    have h2 := (mem_erase.mp (hS hf₂.1)).2
    exact Disjoint.mono (powersetCard_mono sdiff_subset) (powersetCard_mono sdiff_subset)
      (H.disjoint_powersetCard_two h1 h2 hne)
  have hsub : N.biUnion (fun f => (f \ e).powersetCard 2) ⊆ (univ \ e).powersetCard 2 := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨f, _, hpf⟩
    rw [mem_powersetCard] at hpf ⊢
    refine ⟨Subset.trans hpf.1 ?_, hpf.2⟩
    exact sdiff_subset_sdiff (subset_univ f) (Subset.refl e)
  have hmul : N.card * 3 ≤ (Fintype.card V - e.card).choose 2 := by
    calc N.card * 3
        = ∑ _f ∈ N, 3 := by simp
      _ ≤ ∑ f ∈ N, ((f \ e).powersetCard 2).card := by
        refine sum_le_sum fun f hfN => ?_
        rw [mem_filter] at hfN
        have hf_er := mem_erase.mp (hS hfN.1)
        have hlin := H.linear e he f hf_er.2 hf_er.1.symm
        have hf4 := hk4 f hfN.1
        have hfe_card : 3 ≤ (f \ e).card := by
          have hsplit : (f \ e).card + (f ∩ e).card = f.card :=
            card_sdiff_add_card_inter f e
          rw [inter_comm] at hsplit
          omega
        rw [card_powersetCard]
        exact le_trans (by decide : 3 ≤ (3 : ℕ).choose 2) (Nat.choose_le_choose 2 hfe_card)
      _ = (N.biUnion (fun f => (f \ e).powersetCard 2)).card := (card_biUnion hdisj).symm
      _ ≤ ((univ \ e).powersetCard 2).card := card_le_card hsub
      _ = (Fintype.card V - e.card).choose 2 := by rw [card_powersetCard, card_compl_finset]
  change N.card ≤ (Fintype.card V - e.card).choose 2 / 3
  omega

/-! ### List-Edge-Colorability and Greedy Peeling -/

theorem ListEdgeColorable.edgeColorable {H : LinearHypergraph V} {k : ℕ}
    (hlist : ListEdgeColorable H k) : EdgeColorable H k := by
  rcases hlist (fun _ => range k) (fun _ _ => by simp) with ⟨c, hmem, hproper⟩
  refine ⟨fun e => ⟨c e, mem_range.mp (hmem e)⟩, fun e f hne hinter heq => ?_⟩
  exact hproper e f hne hinter (congrArg Fin.val heq)

/-- Greedy peeling by minimum hyperedge size: if `m * ((|V| - m) / (m - 1)) < c` for every edge
size `m` occurring in `H`, then `ListEdgeColorable H c`. -/
theorem listEdgeColorable_of_backward_lt [Fintype V] (H : LinearHypergraph V) {c : ℕ}
    (hdeg : ∀ e ∈ H.edges, e.card * ((Fintype.card V - e.card) / (e.card - 1)) < c) :
    ListEdgeColorable H c := by
  intro L hL
  -- Strong induction on the cardinality of subsets `S ⊆ H.edges`:
  suffices hsub : ∀ m : ℕ, ∀ S : Finset (Finset V), S.card = m → ∀ hS : S ⊆ H.edges,
      ∃ col : (H.restrict S hS).edges → ℕ, IsListEdgeColoring (H.restrict S hS) L col by
    exact hsub H.edges.card H.edges rfl (Subset.refl _)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hScard hS
    by_cases hemp : S = ∅
    · subst hemp
      refine ⟨fun ⟨e, he⟩ => (notMem_empty e he).elim,
        ⟨fun ⟨e, he⟩ => (notMem_empty e he).elim, fun ⟨e, he⟩ => (notMem_empty e he).elim⟩⟩
    · have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr hemp
      obtain ⟨e₀, he₀S, hmin⟩ := S.exists_min_image Finset.card hSne
      have he₀H : e₀ ∈ H.edges := hS he₀S
      let S' := S.erase e₀
      have hS'sub : S' ⊆ H.edges := Subset.trans (erase_subset e₀ S) hS
      have hS'card : S'.card < m := by
        rw [← hScard]
        exact card_erase_lt_of_mem he₀S
      obtain ⟨col', hmem', hprop'⟩ := ih S'.card hS'card S' rfl hS'sub
      let N := S'.filter (fun f => (e₀ ∩ f).Nonempty)
      have hN_le : N.card < c := by
        have hle := intersecting_edges_le H he₀H
          (erase_subset_erase e₀ hS) (H.rank_ge_two e₀ he₀H)
          (fun f hf => hmin f (mem_of_mem_erase hf))
        exact lt_of_le_of_lt hle (hdeg e₀ he₀H)
      let used : Finset ℕ := S'.attach.filter (fun f => (e₀ ∩ f.1).Nonempty) |>.image col'
      have hused_le : used.card ≤ N.card := by
        calc used.card
            ≤ (S'.attach.filter (fun f => (e₀ ∩ f.1).Nonempty)).card := card_image_le
          _ = N.card := by
            apply card_bij (fun f _ => f.1)
            · intro f hf; rw [mem_filter] at hf ⊢; exact ⟨f.2, hf.2⟩
            · intro f₁ _ f₂ _ h; exact Subtype.ext h
            · intro f hf; rw [mem_filter] at hf; exact ⟨⟨f, hf.1⟩, mem_filter.mpr ⟨mem_attach _ _, hf.2⟩, rfl⟩
      have havail : (L e₀ \ used).Nonempty := by
        apply card_pos.mp
        have hLc : c ≤ (L e₀).card := hL e₀ he₀H
        have hsub_u : L e₀ ⊆ (L e₀ \ used) ∪ used := by
          intro x hx
          by_cases hxu : x ∈ used
          · exact mem_union_right _ hxu
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxu⟩)
        have hle_u := card_le_card hsub_u
        have hu_le := card_union_le (L e₀ \ used) used
        omega
      obtain ⟨col₀, hcol₀⟩ := havail
      rw [mem_sdiff] at hcol₀
      refine ⟨fun ⟨f, hfS⟩ => if hf0 : f = e₀ then col₀ else col' ⟨f, mem_erase.mpr ⟨hf0, hfS⟩⟩,
        ⟨?_, ?_⟩⟩
      · intro ⟨f, hfS⟩
        dsimp only
        split_ifs with hf0
        · subst hf0; exact hcol₀.1
        · exact hmem' ⟨f, mem_erase.mpr ⟨hf0, hfS⟩⟩
      · intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hne hinter
        dsimp only at hne hinter ⊢
        by_cases h1 : f₁ = e₀ <;> by_cases h2 : f₂ = e₀ <;> simp only [h1, h2, ↓reduceDIte]
        · exfalso; exact hne (h1.trans h2.symm)
        · subst h1
          intro heq
          apply hcol₀.2
          rw [heq]
          exact mem_image.mpr ⟨⟨f₂, mem_erase.mpr ⟨h2, hf₂⟩⟩,
            mem_filter.mpr ⟨mem_attach _ _, hinter⟩, rfl⟩
        · subst h2
          intro heq
          apply hcol₀.2
          rw [← heq]
          rw [inter_comm] at hinter
          exact mem_image.mpr ⟨⟨f₁, mem_erase.mpr ⟨h1, hf₁⟩⟩,
            mem_filter.mpr ⟨mem_attach _ _, hinter⟩, rfl⟩
        · exact hprop' ⟨f₁, mem_erase.mpr ⟨h1, hf₁⟩⟩ ⟨f₂, mem_erase.mpr ⟨h2, hf₂⟩⟩ hne hinter

/-- Exact integer back-degree check: `m * ((n - m) / (m - 1)) < n` for all `1 ≤ n ≤ 18` with
`n ≠ 16` and `4 ≤ m ≤ n`. -/
theorem minRankFour_backDegree_lt_n {n m : ℕ} (hn1 : 1 ≤ n) (hn18 : n ≤ 18) (hne16 : n ≠ 16)
    (hm4 : 4 ≤ m) (hmn : m ≤ n) :
    m * ((n - m) / (m - 1)) < n := by
  have hchk : ((List.range 19).all fun n' =>
      if 1 ≤ n' && n' ≤ 18 && n' != 16 then
        (List.range 19).all fun m' =>
          if 4 ≤ m' && m' ≤ n' then decide (m' * ((n' - m') / (m' - 1)) < n')
          else true
      else true) = true := by decide
  have hn_mem : n ∈ List.range 19 := List.mem_range.mpr (by omega)
  have hm_mem : m ∈ List.range 19 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk n hn_mem
  have hcond_n : (1 ≤ n && n ≤ 18 && n != 16) = true := by
    simp [hn1, hn18, hne16]
  simp only [hcond_n, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp h1 m hm_mem
  have hcond_m : (4 ≤ m && m ≤ n) = true := by simp [hm4, hmn]
  simp only [hcond_m, ↓reduceIte] at h2
  exact of_decide_eq_true h2

/-- **Theorem 1B(1) (`minRankFour_listEdgeColorable` & `minRankFour_degeneracy_colorable`)**:
Every simple linear hypergraph on `n ∈ {1..15, 17, 18}` vertices with `∀ e ∈ H.edges, 4 ≤ e.card`
satisfies `ListEdgeColorable H n` and `EdgeColorable H n` (`chiPrime H ≤ n`). -/
theorem minRankFour_listEdgeColorable [Fintype V] (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn1 : 1 ≤ n) (hn18 : n ≤ 18) (hne16 : n ≠ 16)
    (hrank : ∀ e ∈ H.edges, 4 ≤ e.card) :
    ListEdgeColorable H n := by
  apply listEdgeColorable_of_backward_lt H
  intro e he
  have hle : e.card ≤ n := by
    rw [← hn, ← card_univ]
    exact card_le_card (subset_univ e)
  rw [hn]
  exact minRankFour_backDegree_lt_n hn1 hn18 hne16 (hrank e he) hle

theorem minRankFour_degeneracy_colorable [Fintype V] (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn1 : 1 ≤ n) (hn18 : n ≤ 18) (hne16 : n ≠ 16)
    (hrank : ∀ e ∈ H.edges, 4 ≤ e.card) :
    EdgeColorable H n :=
  (minRankFour_listEdgeColorable H hn hn1 hn18 hne16 hrank).edgeColorable

end DegreeAndDegeneracy

/-! ### Theorem 1B(2): Complete $n = 16$ Resolution via Affine-Plane Parallelism ($AG(2, 4)$) -/

section CaseN16

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `T` is a family of finite sets whose union has cardinality equal to `∑ f ∈ T, f.card`,
then `T` is pairwise disjoint. -/
theorem pairwiseDisjoint_of_card_biUnion_eq_sum {α : Type*} [DecidableEq α]
    {T : Finset (Finset α)} (heq : (T.biUnion id).card = ∑ f ∈ T, f.card) :
    (T : Set (Finset α)).PairwiseDisjoint id := by
  induction T using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    have hdisj_as : Disjoint a (s.biUnion id) := by
      rw [← card_union_eq_card_add_card]
      have hle_s : (s.biUnion id).card ≤ ∑ f ∈ s, f.card := card_biUnion_le
      rw [biUnion_insert, id_eq, sum_insert has] at heq
      have hunion_le : (a ∪ s.biUnion id).card ≤ a.card + (s.biUnion id).card := card_union_le _ _
      omega
    have heq_s : (s.biUnion id).card = ∑ f ∈ s, f.card := by
      rw [biUnion_insert, id_eq, card_union_of_disjoint hdisj_as, sum_insert has] at heq
      omega
    have ih_s := ih heq_s
    rw [coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨ih_s, fun b hbs _ => ?_⟩
    exact disjoint_of_subset_right (subset_biUnion_of_mem id hbs) hdisj_as

/-- At `n = 16`, every simple linear hypergraph with `∀ e ∈ H.edges, 4 ≤ e.card` satisfies
`EdgeColorable H 16` (`Theorem 1B(2)`). -/
theorem minRankFour_colorable_16 (H : LinearHypergraph V)
    (hn16 : Fintype.card V = 16) (hrank : ∀ e ∈ H.edges, 4 ≤ e.card) :
    EdgeColorable H 16 := by
  classical
  by_contra hnot16
  -- Pass to a minimum-cardinality subset `S ⊆ H.edges` that is not 16-edge-colorable:
  let badPred : ℕ → Prop := fun m =>
    ∃ S : Finset (Finset V), ∃ hS : S ⊆ H.edges, S.card = m ∧ ¬ EdgeColorable (H.restrict S hS) 16
  have hex : ∃ m, badPred m := ⟨H.edges.card, H.edges, Subset.refl _, rfl, hnot16⟩
  let m₀ := Nat.find hex
  obtain ⟨S, hS, hScard, hSnot⟩ := Nat.find_spec hex
  have hSmin : ∀ S' : Finset (Finset V), ∀ hS' : S' ⊆ H.edges, S'.card < m₀ →
      EdgeColorable (H.restrict S' hS') 16 := by
    intro S' hS' hlt
    by_contra hbad'
    exact Nat.find_min hex hlt ⟨S', hS', rfl, hbad'⟩
  have hSne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    apply hSnot
    exact edgeColorable_mono (by omega : 0 ≤ 16)
      ((edgeColorable_zero_iff (H.restrict ∅ hS)).mpr rfl)
  -- Step 1: Every `e ∈ S` meets at least `16` other edges of `S`:
  let NS : Finset V → Finset (Finset V) := fun e => (S.erase e).filter (fun f => (e ∩ f).Nonempty)
  have hdeg_ge_16 : ∀ e ∈ S, 16 ≤ (NS e).card := by
    intro e heS
    by_contra hlt16
    have hS'_sub : S.erase e ⊆ H.edges := Subset.trans (erase_subset e S) hS
    have hS'_lt : (S.erase e).card < m₀ := by
      change (S.erase e).card < Nat.find hex
      rw [← hScard]
      exact card_erase_lt_of_mem heS
    obtain ⟨c', hc'⟩ := hSmin (S.erase e) hS'_sub hS'_lt
    let used : Finset (Fin 16) :=
      (S.erase e).attach.filter (fun f => (e ∩ f.1).Nonempty) |>.image c'
    have hused_le : used.card ≤ (NS e).card := by
      calc used.card
          ≤ ((S.erase e).attach.filter (fun f => (e ∩ f.1).Nonempty)).card := card_image_le
        _ = (NS e).card := by
          apply card_bij (fun f _ => f.1)
          · intro f hf; rw [mem_filter] at hf ⊢; exact ⟨f.2, hf.2⟩
          · intro f₁ _ f₂ _ h; exact Subtype.ext h
          · intro f hf; rw [mem_filter] at hf
            exact ⟨⟨f, hf.1⟩, mem_filter.mpr ⟨mem_attach _ _, hf.2⟩, rfl⟩
    have havail : ((univ : Finset (Fin 16)) \ used).Nonempty := by
      apply card_pos.mp
      have hcard_u : (univ : Finset (Fin 16)).card = 16 := by simp
      have hle_add : (univ : Finset (Fin 16)).card ≤ ((univ \ used) ∪ used).card :=
        card_le_card (by intro x _; simp)
      have hunion_le := card_union_le (univ \ used) used
      omega
    obtain ⟨col₀, hcol₀⟩ := havail
    rw [mem_sdiff] at hcol₀
    apply hSnot
    refine ⟨fun ⟨f, hfS⟩ => if hf0 : f = e then col₀ else c' ⟨f, mem_erase.mpr ⟨hf0, hfS⟩⟩, ?_⟩
    intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hne hinter
    dsimp only at hne hinter ⊢
    by_cases h1 : f₁ = e <;> by_cases h2 : f₂ = e <;> simp only [h1, h2, ↓reduceDIte]
    · exfalso; exact hne (h1.trans h2.symm)
    · subst h1; intro heq; apply hcol₀.2; rw [heq]
      exact mem_image.mpr ⟨⟨f₂, mem_erase.mpr ⟨h2, hf₂⟩⟩,
        mem_filter.mpr ⟨mem_attach _ _, hinter⟩, rfl⟩
    · subst h2; intro heq; apply hcol₀.2; rw [← heq]; rw [inter_comm] at hinter
      exact mem_image.mpr ⟨⟨f₁, mem_erase.mpr ⟨h1, hf₁⟩⟩,
        mem_filter.mpr ⟨mem_attach _ _, hinter⟩, rfl⟩
    · exact hc' ⟨f₁, mem_erase.mpr ⟨h1, hf₁⟩⟩ ⟨f₂, mem_erase.mpr ⟨h2, hf₂⟩⟩ hne hinter
  -- Step 2: Every `e ∈ S` has `e.card = 4` (sizes `5` and `≥ 6` have `< 16` neighbors):
  have hS_four : ∀ e ∈ S, e.card = 4 := by
    intro e heS
    have he4 : 4 ≤ e.card := hrank e (hS heS)
    have hge16 : 16 ≤ ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card := hdeg_ge_16 e heS
    have her_sub : S.erase e ⊆ H.edges.erase e := erase_subset_erase e hS
    have hS4 : ∀ f ∈ S.erase e, 4 ≤ f.card := fun f hf => hrank f (hS (mem_of_mem_erase hf))
    by_contra hne4
    by_cases he5 : e.card = 5
    · have hle := intersecting_edges_le H (hS heS) her_sub (by decide : 2 ≤ 4) hS4
      rw [hn16, he5] at hle
      omega
    · have he6 : 6 ≤ e.card := by omega
      have hle := intersecting_edges_le_choose_compl_div_three H (hS heS) her_sub hS4
      rw [hn16] at hle
      have hsub10 : 16 - e.card ≤ 10 := by omega
      have hch : (16 - e.card).choose 2 ≤ (10 : ℕ).choose 2 := Nat.choose_le_choose 2 hsub10
      have h10 : (10 : ℕ).choose 2 = 45 := by decide
      omega
  -- Step 3: Exact degree saturation (`(NS e).card = 16`, vertex degree `5`, and pair coverage):
  have hNS_eq_16 : ∀ e ∈ S, (NS e).card = 16 := by
    intro e heS
    have hge : 16 ≤ ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card := hdeg_ge_16 e heS
    have hle := intersecting_edges_le H (hS heS) (erase_subset_erase e hS) (by decide : 2 ≤ 4)
      (fun f hf => by rw [hS_four f (mem_of_mem_erase hf)])
    rw [hn16, hS_four e heS] at hle
    change ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card = 16
    omega
  have hv_deg_and_cov : ∀ e ∈ S, ∀ x ∈ e,
      (S.filter (fun f => x ∈ f)).card = 5 ∧
      ∀ y : V, y ≠ x → ∃ f ∈ S, x ∈ f ∧ y ∈ f := by
    intro e heS x hxe
    let S' := S.erase e
    have hcov_N : NS e ⊆ e.biUnion (fun z => S'.filter (fun f => z ∈ f)) := by
      intro f hf
      rw [mem_filter] at hf
      rcases hf.2 with ⟨z, hz⟩
      rw [mem_inter] at hz
      exact mem_biUnion.mpr ⟨z, hz.1, mem_filter.mpr ⟨hf.1, hz.2⟩⟩
    have hper_z : ∀ z ∈ e, (S'.filter (fun f => z ∈ f)).card ≤ 4 := by
      intro z hze
      have hle := intersecting_edges_through_vertex_le H (hS heS) (erase_subset_erase e hS)
        (by decide : 2 ≤ 4) (fun f hf => by rw [hS_four f (mem_of_mem_erase hf)]) hze
      rw [hn16, hS_four e heS] at hle
      exact hle
    have hsum16 : 16 ≤ ∑ z ∈ e, (S'.filter (fun f => z ∈ f)).card := by
      calc 16 = (NS e).card := (hNS_eq_16 e heS).symm
        _ ≤ (e.biUnion (fun z => S'.filter (fun f => z ∈ f))).card := card_le_card hcov_N
        _ ≤ ∑ z ∈ e, (S'.filter (fun f => z ∈ f)).card := card_biUnion_le
    have hsum_le_16 : ∑ z ∈ e, (S'.filter (fun f => z ∈ f)).card ≤ ∑ _z ∈ e, 4 :=
      sum_le_sum fun z hz => hper_z z hz
    have he4 : ∑ _z ∈ e, (4 : ℕ) = 16 := by simp [hS_four e heS]
    have hx4 : (S'.filter (fun f => x ∈ f)).card = 4 := by
      by_contra hne4
      have hlt4 : (S'.filter (fun f => x ∈ f)).card < 4 :=
        lt_of_le_of_ne (hper_z x hxe) hne4
      have hstrict : ∑ z ∈ e, (S'.filter (fun f => z ∈ f)).card < ∑ _z ∈ e, 4 :=
        sum_lt_sum (fun z hz => hper_z z hz) ⟨x, hxe, hlt4⟩
      omega
    have hSx5 : (S.filter (fun f => x ∈ f)).card = 5 := by
      have hins : S.filter (fun f => x ∈ f) = insert e (S'.filter (fun f => x ∈ f)) := by
        ext f
        simp only [S', mem_filter, mem_insert, mem_erase]
        constructor
        · intro ⟨hfS, hxf⟩
          by_cases hfe : f = e
          · exact Or.inl hfe
          · exact Or.inr ⟨⟨hfe, hfS⟩, hxf⟩
        · rintro (rfl | ⟨⟨_, hfS⟩, hxf⟩)
          · exact ⟨heS, hxe⟩
          · exact ⟨hfS, hxf⟩
      have hnot : e ∉ S'.filter (fun f => x ∈ f) := by simp [S']
      rw [hins, card_insert_of_notMem hnot, hx4]
    refine ⟨hSx5, fun y hyx => ?_⟩
    -- The 5 petals `{f.erase x | f ∈ S, x ∈ f}` are pairwise disjoint 3-sets inside `univ.erase x` (`card = 15`):
    let Star := S.filter (fun f => x ∈ f)
    have hdisj_petals : (Star : Set (Finset V)).PairwiseDisjoint (fun f => f.erase x) := by
      intro f₁ hf₁ f₂ hf₂ hne
      rw [mem_coe, mem_filter] at hf₁ hf₂
      rw [Function.onFun, disjoint_left]
      intro z hz1 hz2
      rw [mem_erase] at hz1 hz2
      have := H.unique_edge_of_pair hz1.1.symm (hS hf₁.1) (hS hf₂.1) hf₁.2 hz1.2 hf₂.2 hz2.2
      exact hne this
    have hsub_petals : Star.biUnion (fun f => f.erase x) ⊆ univ.erase x := by
      intro z hz
      rcases mem_biUnion.mp hz with ⟨f, _, hzf⟩
      rw [mem_erase] at hzf ⊢
      exact ⟨hzf.1, mem_univ z⟩
    have hcard_petals : (Star.biUnion (fun f => f.erase x)).card = 15 := by
      rw [card_biUnion hdisj_petals]
      calc ∑ f ∈ Star, (f.erase x).card
          = ∑ _f ∈ Star, 3 := by
            refine sum_congr rfl fun f hf => ?_
            rw [mem_filter] at hf
            rw [card_erase_of_mem hf.2, hS_four f hf.1]
        _ = 15 := by simp [Star, hSx5]
    have hcard_ux : (univ.erase x : Finset V).card = 15 := by
      rw [card_erase_of_mem (mem_univ x), card_univ, hn16]
    have heq_ux : Star.biUnion (fun f => f.erase x) = univ.erase x :=
      eq_of_subset_of_card_le hsub_petals (by omega)
    have hy_in : y ∈ Star.biUnion (fun f => f.erase x) := by
      rw [heq_ux]
      exact mem_erase.mpr ⟨hyx, mem_univ y⟩
    rcases mem_biUnion.mp hy_in with ⟨f, hfStar, hyf⟩
    rw [mem_filter] at hfStar
    exact ⟨f, hfStar.1, hfStar.2, mem_of_mem_erase hyf⟩
  -- Step 4: Every vertex in `V` has degree `5` in `S`, every pair is covered, and `S.card = 20`:
  obtain ⟨e₀, he₀S⟩ := hSne
  have he₀_ne : e₀.Nonempty := card_pos.mp (by rw [hS_four e₀ he₀S]; omega)
  obtain ⟨x₀, hx₀e₀⟩ := he₀_ne
  have hall_v : ∀ v : V, (S.filter (fun f => v ∈ f)).card = 5 ∧
      ∀ y : V, y ≠ v → ∃ f ∈ S, v ∈ f ∧ y ∈ f := by
    intro v
    by_cases hv0 : v = x₀
    · rw [hv0]; exact hv_deg_and_cov e₀ he₀S x₀ hx₀e₀
    · obtain ⟨f_v, hf_vS, _, hvf_v⟩ := (hv_deg_and_cov e₀ he₀S x₀ hx₀e₀).2 v hv0
      exact hv_deg_and_cov f_v hf_vS v hvf_v
  have hScard_20 : S.card = 20 := by
    have h1 : ∑ f ∈ S, f.card = 4 * S.card := by
      calc ∑ f ∈ S, f.card = ∑ _f ∈ S, 4 := sum_congr rfl fun f hf => hS_four f hf
        _ = S.card * 4 := by simp
        _ = 4 * S.card := Nat.mul_comm _ _
    have h2 : ∑ f ∈ S, f.card = ∑ v : V, (S.filter (fun f => v ∈ f)).card := by
      have hf_eq : ∀ f : Finset V, f.card = ∑ v : V, if v ∈ f then 1 else 0 := by
        intro f
        calc f.card = (univ.filter (fun v => v ∈ f)).card := by
              congr 1; ext v; simp
          _ = ∑ v : V, if v ∈ f then 1 else 0 := by
              rw [card_eq_sum_ones, sum_filter]
      calc ∑ f ∈ S, f.card
          = ∑ f ∈ S, ∑ v : V, if v ∈ f then 1 else 0 := sum_congr rfl fun f _ => hf_eq f
        _ = ∑ v : V, ∑ f ∈ S, if v ∈ f then 1 else 0 := sum_comm
        _ = ∑ v : V, (S.filter (fun f => v ∈ f)).card := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, card_eq_sum_ones]
    have h3 : ∑ v : V, (S.filter (fun f => v ∈ f)).card = 80 := by
      calc ∑ v : V, (S.filter (fun f => v ∈ f)).card
          = ∑ _v : V, 5 := sum_congr rfl fun v _ => (hall_v v).1
        _ = 80 := by simp [hn16]
    omega
  -- Step 5: Parallel classes `par e := S \ NS e` have size `4`, partition `V` (pairwise disjoint),
  -- and yield a proper 5-coloring (hence 16-coloring) of `S`!
  let par : Finset V → Finset (Finset V) := fun e => S \ NS e
  have hpar_card : ∀ e ∈ S, (par e).card = 4 := by
    intro e heS
    have hsub_NS : NS e ⊆ S := Subset.trans (filter_subset _ _) (erase_subset e S)
    have hsplit := card_sdiff_add_card_eq_card hsub_NS
    have h16 := hNS_eq_16 e heS
    change (S \ NS e).card = 4
    omega
  have hpar_self : ∀ e ∈ S, e ∈ par e := by
    intro e heS
    exact mem_sdiff.mpr ⟨heS, by simp [NS]⟩
  have hpar_disj_self : ∀ e ∈ S, ∀ f ∈ (par e).erase e, Disjoint e f := by
    intro e _ f hf
    rcases mem_erase.mp hf with ⟨hfe, hfpar⟩
    rcases mem_sdiff.mp hfpar with ⟨hfS, hfNot⟩
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne_int
    exact hfNot (mem_filter.mpr ⟨mem_erase.mpr ⟨hfe, hfS⟩, hne_int⟩)
  have hpar_pairwise : ∀ e ∈ S, (par e : Set (Finset V)).PairwiseDisjoint id := by
    intro e heS
    let P' := (par e).erase e
    have hP'_card : P'.card = 3 := by
      rw [card_erase_of_mem (hpar_self e heS), hpar_card e heS]
    -- Every `y ∈ univ \ e` (`card = 12`) lies in some `f ∈ P'`:
    have hcov_compl : univ \ e ⊆ P'.biUnion id := by
      intro y hy
      rw [mem_sdiff] at hy
      have hy_not_e : y ∉ e := hy.2
      let Sy := S.filter (fun f => y ∈ f)
      have hSy5 : Sy.card = 5 := (hall_v y).1
      -- At most `e.card = 4` edges in `Sy` intersect `e`:
      let Sy_meet := Sy.filter (fun f => (e ∩ f).Nonempty)
      have hmeet_le_4 : Sy_meet.card ≤ 4 := by
        have hcov_x : Sy_meet ⊆ e.biUnion (fun x => Sy.filter (fun f => x ∈ f)) := by
          intro f hf
          rw [mem_filter] at hf
          rcases hf.2 with ⟨x, hx⟩
          rw [mem_inter] at hx
          exact mem_biUnion.mpr ⟨x, hx.1, mem_filter.mpr ⟨hf.1, hx.2⟩⟩
        calc Sy_meet.card
            ≤ (e.biUnion (fun x => Sy.filter (fun f => x ∈ f))).card := card_le_card hcov_x
          _ ≤ ∑ x ∈ e, (Sy.filter (fun f => x ∈ f)).card := card_biUnion_le
          _ ≤ ∑ _x ∈ e, 1 := by
            refine sum_le_sum fun x hxe => ?_
            rw [card_le_one]
            intro f₁ hf₁ f₂ hf₂
            rw [mem_filter, mem_filter] at hf₁ hf₂
            have hxy : y ≠ x := fun h0 => hy_not_e (h0 ▸ hxe)
            exact H.unique_edge_of_pair hxy (hS hf₁.1.1) (hS hf₂.1.1)
              hf₁.1.2 hf₁.2 hf₂.1.2 hf₂.2
          _ = 4 := by simp [hS_four e heS]
      have hdiff_ne : (Sy \ Sy_meet).Nonempty := by
        apply card_pos.mp
        have hsub_m : Sy_meet ⊆ Sy := filter_subset _ _
        have := card_sdiff_add_card_eq_card hsub_m
        omega
      obtain ⟨f, hf_diff⟩ := hdiff_ne
      rw [mem_sdiff] at hf_diff
      have hfSy := mem_filter.mp hf_diff.1
      have hf_not_meet : ¬ (e ∩ f).Nonempty := fun hm =>
        hf_diff.2 (mem_filter.mpr ⟨hf_diff.1, hm⟩)
      have hf_ne_e : f ≠ e := fun h0 => hy_not_e (h0 ▸ hfSy.2)
      refine mem_biUnion.mpr ⟨f, ?_, hfSy.2⟩
      exact mem_erase.mpr ⟨hf_ne_e, mem_sdiff.mpr ⟨hfSy.1, fun hNS => hf_not_meet (mem_filter.mp hNS).2⟩⟩
    have hP'_sub_compl : P'.biUnion id ⊆ univ \ e := by
      intro z hz
      rcases mem_biUnion.mp hz with ⟨f, hfP', hzf⟩
      have hdisj := hpar_disj_self e heS f hfP'
      exact mem_sdiff.mpr ⟨mem_univ z, disjoint_right.mp hdisj hzf⟩
    have hbi_eq : P'.biUnion id = univ \ e := Subset.antisymm hP'_sub_compl hcov_compl
    have hcard_compl12 : (univ \ e).card = 12 := by
      rw [card_compl_finset, hn16, hS_four e heS]
    have hsum_P' : ∑ f ∈ P', f.card = 12 := by
      calc ∑ f ∈ P', f.card
          = ∑ _f ∈ P', 4 := sum_congr rfl fun f hf => hS_four f (mem_sdiff.mp (mem_of_mem_erase hf)).1
        _ = 12 := by simp [P', hP'_card]
    have hP'_pw : (P' : Set (Finset V)).PairwiseDisjoint id :=
      pairwiseDisjoint_of_card_biUnion_eq_sum (by rw [hbi_eq, hcard_compl12, hsum_P'])
    have hins_par : par e = insert e P' := (insert_erase (hpar_self e heS)).symm
    rw [hins_par, coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨hP'_pw, fun f hfP' _ => hpar_disj_self e heS f hfP'⟩
  -- Equivalence relation property: if `f ∈ par e`, then `par f = par e`:
  have hpar_eq : ∀ e ∈ S, ∀ f ∈ par e, par f = par e := by
    intro e heS f hfpar
    have hfS : f ∈ S := (mem_sdiff.mp hfpar).1
    have hsub_pe_pf : par e ⊆ par f := by
      intro g hgpar
      have hgS : g ∈ S := (mem_sdiff.mp hgpar).1
      rw [mem_sdiff]
      refine ⟨hgS, fun hgNS => ?_⟩
      rcases mem_filter.mp hgNS with ⟨hg_er, ⟨z, hz⟩⟩
      have hgf_ne : g ≠ f := (mem_erase.mp hg_er).1
      have hdisj_fg := hpar_pairwise e heS hfpar hgpar hgf_ne.symm
      rw [mem_inter] at hz
      exact disjoint_left.mp hdisj_fg hz.1 hz.2
    exact (eq_of_subset_of_card_le hsub_pe_pf (by rw [hpar_card e heS, hpar_card f hfS])).symm
  -- Count parallel classes: `S.image par` has cardinality `5` (`5 * 4 = 20`)!
  let classes := S.image par
  have hclasses_disj : (classes : Set (Finset (Finset V))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [mem_coe, mem_image] at hC₁ hC₂
    rcases hC₁ with ⟨e₁, he₁S, rfl⟩
    rcases hC₂ with ⟨e₂, he₂S, rfl⟩
    rw [Function.onFun, id_eq, id_eq, disjoint_left]
    intro g hg1 hg2
    exact hne ((hpar_eq e₁ he₁S g hg1).symm.trans (hpar_eq e₂ he₂S g hg2))
  have hclasses_union : classes.biUnion id = S := by
    ext e
    simp only [classes, mem_biUnion, mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨a, _, rfl⟩, hea⟩
      exact (mem_sdiff.mp hea).1
    · intro heS
      exact ⟨par e, ⟨e, heS, rfl⟩, hpar_self e heS⟩
  have hclasses_card : classes.card = 5 := by
    have h20 : 20 = ∑ C ∈ classes, C.card := by
      calc 20 = S.card := hScard_20.symm
        _ = (classes.biUnion id).card := by rw [hclasses_union]
        _ = ∑ C ∈ classes, C.card := card_biUnion hclasses_disj
    have h4 : ∑ C ∈ classes, C.card = classes.card * 4 := by
      calc ∑ C ∈ classes, C.card
          = ∑ _C ∈ classes, 4 := by
            refine sum_congr rfl fun C hC => ?_
            rcases mem_image.mp hC with ⟨e, heS, rfl⟩
            exact hpar_card e heS
        _ = classes.card * 4 := by simp
    omega
  -- Color each `e ∈ S` by the index of `par e ∈ classes` (`Fin 5 ↪ Fin 16`):
  let equiv5 := classes.equivFin
  apply hSnot
  refine edgeColorable_mono (by rw [hclasses_card]; omega : classes.card ≤ 16) ?_
  refine ⟨fun ⟨e, heS⟩ => equiv5 ⟨par e, mem_image_of_mem par heS⟩, ?_⟩
  intro ⟨e₁, he₁S⟩ ⟨e₂, he₂S⟩ hne ⟨v, hv⟩ heq_c
  dsimp only at hne hv heq_c
  have hpar_same : par e₁ = par e₂ :=
    congrArg Subtype.val (equiv5.injective heq_c)
  have he₂_in_par₁ : e₂ ∈ par e₁ := hpar_same ▸ hpar_self e₂ he₂S
  have hdisj12 := hpar_pairwise e₁ he₁S (hpar_self e₁ he₁S) he₂_in_par₁ hne
  rw [mem_inter] at hv
  exact disjoint_left.mp hdisj12 hv.1 hv.2

/-- **Theorem 1B (`minRankFour_colorable_le_18`)**: Unconditionally for **every** `1 ≤ n ≤ 18`,
every simple linear hypergraph `H` on `n` vertices with `∀ e ∈ H.edges, 4 ≤ e.card` satisfies
`EdgeColorable H n` (`chiPrime H ≤ n`). -/
theorem minRankFour_colorable_le_18 (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn1 : 1 ≤ n) (hn18 : n ≤ 18)
    (hrank : ∀ e ∈ H.edges, 4 ≤ e.card) :
    EdgeColorable H n := by
  by_cases h16 : n = 16
  · subst h16
    exact minRankFour_colorable_16 H hn hrank
  · exact minRankFour_degeneracy_colorable H hn hn1 hn18 h16 hrank

theorem minRankFour_chiPrime_le_18 (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn1 : 1 ≤ n) (hn18 : n ≤ 18)
    (hrank : ∀ e ∈ H.edges, 4 ≤ e.card) :
    chiPrime H ≤ n :=
  (chiPrime_le_iff H n).mpr (minRankFour_colorable_le_18 H hn hn1 hn18 hrank)

end CaseN16

end ErdosFaberLovasz
