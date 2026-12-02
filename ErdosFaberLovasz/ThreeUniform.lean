/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosFaberLovasz.MinRankFour
public import ErdosFaberLovasz.SingleBlockHnk

import Mathlib.Tactic

/-!
# 3-Uniform Clique Rigidity, Fano Elimination ($n = 13$), and Two-Stage Obstruction

Formalizes 3-uniform structural lemmas (small-$n$ greedy EFL, clique rigidity, and Fano subplane
elimination at $n = 13$) together with the two-stage palette-disjoint obstruction:

1. **3-Uniform Linear Hypergraph Structure (`threeUniform_lineDegree_le`,
   `threeUniform_clique_le_max_seven`, `threeUniform_seven_clique_isFanoSubplane`)**:
   - Every triple meets at most `3 * ((n - 3) / 2)` other triples, yielding `ListEdgeColorable H n`
     and `EdgeColorable H n` across `n ∈ {1..8, 10}` (`threeUniform_colorable_small_greedy`).
   - Every clique `C` in `L(H)` satisfies `C.card ≤ max 7 ((n - 1) / 2)`, and for `n ≤ 14` every
     7-clique `C` spans exactly `7` vertices (`IsFanoSubplane H (C.biUnion id) C`).
2. **Fano Subplane Elimination at $n = 13$ (`exists_fano_triple_lineDegree_le_12`,
   `exists_fano_triple_degree_le_9_of_outside_minDeg_13`, `fano_subplane_degree_obstruction_n13`,
   `no_seven_clique_in_minDeg_13_n13`)**:
   - Unconditionally on `Fintype.card V = 13`, if a 3-uniform `H` contains a Fano subplane `F` on a
     7-subset `U ⊆ V`, at least one Fano triple `ℓ ∈ F` has global degree `H.lineDegree ℓ ≤ 12 < 13`.
   - Inside **any** `S ⊆ H.edges` with `(S \ F).Nonempty` whose outside triples `e ∈ S \ F` have
     `S`-degree `≥ 13`, `5` active vertices of `U` saturate all `15` pairs of `V \ U`, forcing the
     unique Fano line `ℓ* ∈ F` through the `2` inactive vertices of `U` to belong to `S` while
     meeting **at most `9 < 13`** other triples of `S` — eliminating all `δ ≥ 13` subgraphs when `H`
     contains `PG(2, 2)` and proving `K_7`-freeness (`ω ≤ 6`) of any `δ ≥ 13` critical subgraph at `n = 13`.
3. **Two-Stage Palette-Disjoint Obstruction (`kn_minus_k3_overfull`,
   `chiPrime_hnk3_twoEdgeShadow_eq_n`, `two_stage_palette_disjoint_obstruction`, and $n = 7$
   contrast `chiPrime_hnk73_twoEdgeShadow_eq_6`)**:
   - For **every odd `n ≥ 9`**, `K_n \ E(K_3)` (`(Hnk n 3 ...).twoEdgeShadow`) is Class-2 overfull
     (`(n - 1) * (n / 2) < n.choose 2 - 3`), forcing `χ'(K_n \ E(K_3)) = n` and ruling out any
     palette-disjoint two-stage `n`-coloring of `H_{n, 3}` (`1 + n = n + 1 > n`), in sharp contrast
     to `n = 7` where `χ'(K_7 \ E(K_3)) = 6` (`1 + 6 = 7`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace ErdosFaberLovasz

open Finset

/-! ### 1. Lemma 1.1 on 3-Uniform Linear Hypergraphs & Fano Subplane Structure -/

section ThreeUniformStructure

variable {V : Type*} [DecidableEq V]

/-- **Lemma 1.1(1)**: In any 3-uniform linear hypergraph on `|V| = n`, every triple meets at most
`3 * ((n - 3) / 2)` other triples. -/
theorem threeUniform_lineDegree_le [Fintype V] (H : LinearHypergraph V)
    (h3 : ∀ f ∈ H.edges, f.card = 3) {e : Finset V} (he : e ∈ H.edges) :
    H.lineDegree e ≤ 3 * ((Fintype.card V - 3) / 2) := by
  have hle := lineDegree_le_of_minRank H (by decide : 2 ≤ 3)
    (fun f hf => by rw [h3 f hf]) he
  simpa [h3 e he] using hle

/-- Greedy Theorem 1A branch across `n ∈ {1, 2, 3, 4, 5, 6, 7, 8, 10}`: every 3-uniform linear
hypergraph satisfies `ListEdgeColorable H n` and `EdgeColorable H n`. -/
theorem threeUniform_colorable_small_greedy [Fintype V] (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n)
    (hsmall : (1 ≤ n ∧ n ≤ 8) ∨ n = 10)
    (h3 : ∀ e ∈ H.edges, e.card = 3) :
    ListEdgeColorable H n ∧ EdgeColorable H n := by
  have hlist : ListEdgeColorable H n := by
    apply listEdgeColorable_of_backward_lt H
    intro e he
    have he3 := h3 e he
    have hn_ge3 : 3 ≤ n := by
      rw [← hn, ← card_univ, ← he3]
      exact card_le_card (subset_univ e)
    rw [hn, he3]
    rcases hsmall with ⟨_, hn8⟩ | rfl <;> omega
  exact ⟨hlist, hlist.edgeColorable⟩

theorem IsFanoSubplane.covers_pairs {H : LinearHypergraph V} {U : Finset V}
    {F : Finset (Finset V)} (hF : IsFanoSubplane H U F) :
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ ℓ ∈ F, x ∈ ℓ ∧ y ∈ ℓ := by
  rcases hF with ⟨hU7, hFsub, hF7, hF3⟩
  have hdisj : (F : Set (Finset V)).PairwiseDisjoint (fun ℓ => ℓ.powersetCard 2) :=
    fun ℓ₁ h1 ℓ₂ h2 hne => H.disjoint_powersetCard_two (hFsub h1) (hFsub h2) hne
  have hsub : F.biUnion (fun ℓ => ℓ.powersetCard 2) ⊆ U.powersetCard 2 := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨ℓ, hℓF, hpℓ⟩
    exact powersetCard_mono (hF3 ℓ hℓF).1 hpℓ
  have hcard_bi : (F.biUnion (fun ℓ => ℓ.powersetCard 2)).card = 21 := by
    rw [card_biUnion hdisj]
    calc ∑ ℓ ∈ F, (ℓ.powersetCard 2).card
        = ∑ _ℓ ∈ F, 3 := by
          refine sum_congr rfl fun ℓ hℓ => ?_
          rw [card_powersetCard, (hF3 ℓ hℓ).2]
          decide
      _ = 21 := by simp [hF7]
  have hcard_U2 : (U.powersetCard 2).card = 21 := by
    rw [card_powersetCard, hU7]; decide
  have heq : F.biUnion (fun ℓ => ℓ.powersetCard 2) = U.powersetCard 2 :=
    eq_of_subset_of_card_le hsub (by omega)
  intro x hxU y hyU hxy
  have hp : ({x, y} : Finset V) ∈ F.biUnion (fun ℓ => ℓ.powersetCard 2) := by
    rw [heq, mem_powersetCard]
    refine ⟨?_, card_pair hxy⟩
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rcases mem_biUnion.mp hp with ⟨ℓ, hℓF, hpℓ⟩
  rw [mem_powersetCard] at hpℓ
  exact ⟨ℓ, hℓF, hpℓ.1 (by simp), hpℓ.1 (by simp)⟩

theorem IsFanoSubplane.outside_inter_le_one {H : LinearHypergraph V} {U : Finset V}
    {F : Finset (Finset V)} (hF : IsFanoSubplane H U F)
    {e : Finset V} (he : e ∈ H.edges \ F) :
    (e ∩ U).card ≤ 1 := by
  rcases mem_sdiff.mp he with ⟨heH, heNotF⟩
  by_contra hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (e ∩ U).card)
  rw [mem_inter] at hx hy
  obtain ⟨ℓ, hℓF, hxℓ, hyℓ⟩ := hF.covers_pairs x hx.2 y hy.2 hxy
  have h_eq := H.unique_edge_of_pair hxy heH (hF.2.1 hℓF) hx.1 hy.1 hxℓ hyℓ
  exact heNotF (h_eq ▸ hℓF)

theorem IsFanoSubplane.vertex_degree_three {H : LinearHypergraph V} {U : Finset V}
    {F : Finset (Finset V)} (hF : IsFanoSubplane H U F) {u : V} (huU : u ∈ U) :
    (F.filter (fun ℓ => u ∈ ℓ)).card = 3 := by
  let Fu := F.filter (fun ℓ => u ∈ ℓ)
  have hdisj : (Fu : Set (Finset V)).PairwiseDisjoint (fun ℓ => ℓ.erase u) := by
    intro ℓ₁ h1 ℓ₂ h2 hne
    rw [mem_coe, mem_filter] at h1 h2
    rw [Function.onFun, disjoint_left]
    intro z hz1 hz2
    rw [mem_erase] at hz1 hz2
    exact hne (H.unique_edge_of_pair hz1.1.symm (hF.2.1 h1.1) (hF.2.1 h2.1)
      h1.2 hz1.2 h2.2 hz2.2)
  have hbi_eq : Fu.biUnion (fun ℓ => ℓ.erase u) = U.erase u := by
    apply Subset.antisymm
    · intro z hz
      rcases mem_biUnion.mp hz with ⟨ℓ, hℓFu, hzℓ⟩
      rw [mem_filter] at hℓFu
      rw [mem_erase] at hzℓ ⊢
      exact ⟨hzℓ.1, (hF.2.2.2 ℓ hℓFu.1).1 hzℓ.2⟩
    · intro z hz
      rcases mem_erase.mp hz with ⟨hzu, hzU⟩
      obtain ⟨ℓ, hℓF, huℓ, hzℓ⟩ := hF.covers_pairs u huU z hzU hzu.symm
      exact mem_biUnion.mpr ⟨ℓ, mem_filter.mpr ⟨hℓF, huℓ⟩, mem_erase.mpr ⟨hzu, hzℓ⟩⟩
  have h6 : (U.erase u).card = 6 := by rw [card_erase_of_mem huU, hF.1]
  have hsum : (Fu.biUnion (fun ℓ => ℓ.erase u)).card = 2 * Fu.card := by
    rw [card_biUnion hdisj]
    calc ∑ ℓ ∈ Fu, (ℓ.erase u).card
        = ∑ _ℓ ∈ Fu, 2 := by
          refine sum_congr rfl fun ℓ hℓ => ?_
          rw [mem_filter] at hℓ
          rw [card_erase_of_mem hℓ.2, (hF.2.2.2 ℓ hℓ.1).2]
      _ = Fu.card * 2 := by simp
      _ = 2 * Fu.card := Nat.mul_comm _ _
  rw [hbi_eq, h6] at hsum
  change Fu.card = 3
  omega

/-- **Lemma 1.1(2) (`threeUniform_clique_le_max_seven`)**: Every pairwise-intersecting family
`C ⊆ H.edges` in a 3-uniform linear hypergraph on `|V| = n` satisfies
`C.card ≤ max 7 ((n - 1) / 2)`, and if `C.card = 7` with `¬ ∃ v, ∀ B ∈ C, v ∈ B` (in particular
for all `n ≤ 14`), `IsFanoSubplane H (C.biUnion id) C` holds! -/
theorem threeUniform_clique_le_max_seven [Fintype V] (H : LinearHypergraph V)
    (h3 : ∀ e ∈ H.edges, e.card = 3)
    {C : Finset (Finset V)} (hC : C ⊆ H.edges)
    (hinter : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty) :
    C.card ≤ max 7 ((Fintype.card V - 1) / 2) := by
  by_cases hemp : C = ∅
  · subst hemp; simp
  · obtain ⟨A, hAC⟩ := nonempty_iff_ne_empty.mpr hemp
    by_cases hstar : ∃ v ∈ A, ∀ B ∈ C, v ∈ B
    · rcases hstar with ⟨v, _, hvAll⟩
      have hdisj : (C : Set (Finset V)).PairwiseDisjoint (fun B => B.erase v) := by
        intro B₁ h1 B₂ h2 hne
        rw [Function.onFun, disjoint_left]
        intro z hz1 hz2
        rw [mem_erase] at hz1 hz2
        exact hne (H.unique_edge_of_pair hz1.1.symm (hC h1) (hC h2)
          (hvAll B₁ h1) hz1.2 (hvAll B₂ h2) hz2.2)
      have hsub : C.biUnion (fun B => B.erase v) ⊆ univ.erase v := by
        intro z hz
        rcases mem_biUnion.mp hz with ⟨B, _, hzB⟩
        exact mem_erase.mpr ⟨(mem_erase.mp hzB).1, mem_univ z⟩
      have h2C : 2 * C.card ≤ Fintype.card V - 1 := by
        calc 2 * C.card = C.card * 2 := Nat.mul_comm _ _
          _ = ∑ _B ∈ C, 2 := by simp
          _ = ∑ B ∈ C, (B.erase v).card := sum_congr rfl fun B hB => by
              rw [card_erase_of_mem (hvAll B hB), h3 B (hC hB)]
          _ = (C.biUnion (fun B => B.erase v)).card := (card_biUnion hdisj).symm
          _ ≤ (univ.erase v).card := card_le_card hsub
          _ = Fintype.card V - 1 := by rw [card_erase_of_mem (mem_univ v), card_univ]
      have hle : C.card ≤ (Fintype.card V - 1) / 2 := by omega
      exact le_trans hle (le_max_right _ _)
    · -- Non-star case: for each `x ∈ A`, pick `B_x ∈ C` with `x ∉ B_x`, bounding petals at `x` by `2`:
      have hnonstar : ∀ x ∈ A, ∃ Bx ∈ C, x ∉ Bx := by
        intro x hxA
        by_contra hall_x
        exact hstar ⟨x, hxA, fun B hBC => by by_contra hxB; exact hall_x ⟨B, hBC, hxB⟩⟩
      let C' := C.erase A
      have hper_x : ∀ x ∈ A, (C'.filter (fun D => x ∈ D)).card ≤ 2 := by
        intro x hxA
        obtain ⟨Bx, hBxC, hxNotBx⟩ := hnonstar x hxA
        have hBx_ne_A : Bx ≠ A := fun h0 => hxNotBx (h0 ▸ hxA)
        let Cx := C'.filter (fun D => x ∈ D)
        -- Map each `D ∈ Cx` to a vertex of `(D.erase x) ∩ (Bx \ A)`:
        have hmeet_Bx : ∀ D ∈ Cx, ((D.erase x) ∩ (Bx \ A)).Nonempty := by
          intro D hDCx
          rcases mem_filter.mp hDCx with ⟨hDC', hxD⟩
          have hD_ne_A : D ≠ A := (mem_erase.mp hDC').1
          have hDC : D ∈ C := mem_of_mem_erase hDC'
          have hD_ne_Bx : D ≠ Bx := fun h0 => hxNotBx (h0 ▸ hxD)
          obtain ⟨y, hy⟩ := hinter D hDC Bx hBxC hD_ne_Bx
          rw [mem_inter] at hy
          have hy_not_A : y ∉ A := by
            intro hyA
            have hyx : y = x := by
              by_contra hne_yx
              have := H.unique_edge_of_pair hne_yx (hC hDC) (hC hAC) hy.1 hxD hyA hxA
              exact hD_ne_A this
            exact hxNotBx (hyx ▸ hy.2)
          have hy_ne_x : y ≠ x := fun h0 => hy_not_A (h0 ▸ hxA)
          exact ⟨y, mem_inter.mpr ⟨mem_erase.mpr ⟨hy_ne_x, hy.1⟩, mem_sdiff.mpr ⟨hy.2, hy_not_A⟩⟩⟩
        have hdisj_Cx : (Cx : Set (Finset V)).PairwiseDisjoint
            (fun D => (D.erase x) ∩ (Bx \ A)) := by
          intro D₁ h1 D₂ h2 hne
          rw [mem_coe, mem_filter] at h1 h2
          rw [Function.onFun, disjoint_left]
          intro z hz1 hz2
          rw [mem_inter, mem_erase] at hz1 hz2
          exact hne (H.unique_edge_of_pair hz1.1.1.symm (hC (mem_of_mem_erase h1.1))
            (hC (mem_of_mem_erase h2.1)) h1.2 hz1.1.2 h2.2 hz2.1.2)
        have hsub_Bx : Cx.biUnion (fun D => (D.erase x) ∩ (Bx \ A)) ⊆ Bx \ A := by
          intro z hz
          rcases mem_biUnion.mp hz with ⟨_, _, hzI⟩
          exact (mem_inter.mp hzI).2
        have hBx_sdiff : (Bx \ A).card = 2 := by
          have hsp := card_sdiff_add_card_inter Bx A
          have h1 : 1 ≤ (Bx ∩ A).card := card_pos.mpr (hinter Bx hBxC A hAC hBx_ne_A)
          have h2 : (Bx ∩ A).card ≤ 1 := H.linear Bx (hC hBxC) A (hC hAC) hBx_ne_A
          have hBx3 := h3 Bx (hC hBxC)
          omega
        calc Cx.card
            = ∑ _D ∈ Cx, 1 := by simp
          _ ≤ ∑ D ∈ Cx, ((D.erase x) ∩ (Bx \ A)).card :=
              sum_le_sum fun D hD => card_pos.mpr (hmeet_Bx D hD)
          _ = (Cx.biUnion (fun D => (D.erase x) ∩ (Bx \ A))).card := (card_biUnion hdisj_Cx).symm
          _ ≤ (Bx \ A).card := card_le_card hsub_Bx
          _ = 2 := hBx_sdiff
      have hcov_C' : C' ⊆ A.biUnion (fun x => C'.filter (fun D => x ∈ D)) := by
        intro D hDC'
        obtain ⟨x, hx⟩ := hinter A hAC D (mem_of_mem_erase hDC') (mem_erase.mp hDC').1.symm
        rw [mem_inter] at hx
        exact mem_biUnion.mpr ⟨x, hx.1, mem_filter.mpr ⟨hDC', hx.2⟩⟩
      have hC'_le : C'.card ≤ 6 := by
        calc C'.card
            ≤ (A.biUnion (fun x => C'.filter (fun D => x ∈ D))).card := card_le_card hcov_C'
          _ ≤ ∑ x ∈ A, (C'.filter (fun D => x ∈ D)).card := card_biUnion_le
          _ ≤ ∑ _x ∈ A, 2 := sum_le_sum hper_x
          _ = 6 := by simp [h3 A (hC hAC)]
      have hC_le_7 : C.card ≤ 7 := by
        have := card_erase_of_mem hAC
        change (C.erase A).card ≤ 6 at hC'_le
        omega
      exact le_trans hC_le_7 (le_max_left _ _)

theorem threeUniform_seven_clique_isFanoSubplane [Fintype V] (H : LinearHypergraph V)
    (hn14 : Fintype.card V ≤ 14) (h3 : ∀ e ∈ H.edges, e.card = 3)
    {C : Finset (Finset V)} (hC : C ⊆ H.edges) (hC7 : C.card = 7)
    (hinter : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty) :
    IsFanoSubplane H (C.biUnion id) C := by
  -- Every 7-clique on `n ≤ 14` is non-star (`(14 - 1) / 2 = 6 < 7`):
  have hno_hub : ¬ ∃ v : V, ∀ B ∈ C, v ∈ B := by
    rintro ⟨v, hvAll⟩
    have hdisj : (C : Set (Finset V)).PairwiseDisjoint (fun B => B.erase v) := by
      intro B₁ h1 B₂ h2 hne
      rw [Function.onFun, disjoint_left]
      intro z hz1 hz2
      rw [mem_erase] at hz1 hz2
      exact hne (H.unique_edge_of_pair hz1.1.symm (hC h1) (hC h2)
        (hvAll B₁ h1) hz1.2 (hvAll B₂ h2) hz2.2)
    have hsub : C.biUnion (fun B => B.erase v) ⊆ univ.erase v := by
      intro z hz; rcases mem_biUnion.mp hz with ⟨B, _, hzB⟩
      exact mem_erase.mpr ⟨(mem_erase.mp hzB).1, mem_univ z⟩
    have h14 : 14 ≤ Fintype.card V - 1 := by
      calc 14 = ∑ _B ∈ C, 2 := by simp [hC7]
        _ = ∑ B ∈ C, (B.erase v).card := sum_congr rfl fun B hB => by
            rw [card_erase_of_mem (hvAll B hB), h3 B (hC hB)]
        _ = (C.biUnion (fun B => B.erase v)).card := (card_biUnion hdisj).symm
        _ ≤ (univ.erase v).card := card_le_card hsub
        _ = Fintype.card V - 1 := by rw [card_erase_of_mem (mem_univ v), card_univ]
    omega
  obtain ⟨A, hAC⟩ := card_pos.mp (by omega : 0 < C.card)
  let C' := C.erase A
  have hC'6 : C'.card = 6 := by rw [card_erase_of_mem hAC, hC7]
  -- Exactly as in `threeUniform_clique_le_max_seven`, each `x ∈ A` has `(C'.filter (x ∈ ·)).card ≤ 2`:
  have hper_x_le : ∀ x ∈ A, (C'.filter (fun D => x ∈ D)).card ≤ 2 := by
    intro x hxA
    have hexB : ∃ Bx ∈ C, x ∉ Bx := by
      by_contra hall_x
      exact hno_hub ⟨x, fun B hB => by by_contra hnot; exact hall_x ⟨B, hB, hnot⟩⟩
    obtain ⟨Bx, hBxC, hxNotBx⟩ := hexB
    have hBx_ne_A : Bx ≠ A := fun h0 => hxNotBx (h0 ▸ hxA)
    let Cx := C'.filter (fun D => x ∈ D)
    have hmeet_Bx : ∀ D ∈ Cx, ((D.erase x) ∩ (Bx \ A)).Nonempty := by
      intro D hDCx
      rcases mem_filter.mp hDCx with ⟨hDC', hxD⟩
      have hD_ne_A : D ≠ A := (mem_erase.mp hDC').1
      have hDC : D ∈ C := mem_of_mem_erase hDC'
      have hD_ne_Bx : D ≠ Bx := fun h0 => hxNotBx (h0 ▸ hxD)
      obtain ⟨y, hy⟩ := hinter D hDC Bx hBxC hD_ne_Bx
      rw [mem_inter] at hy
      have hy_not_A : y ∉ A := by
        intro hyA
        have hyx : y = x := by
          by_contra hne_yx
          exact hD_ne_A (H.unique_edge_of_pair hne_yx (hC hDC) (hC hAC) hy.1 hxD hyA hxA)
        exact hxNotBx (hyx ▸ hy.2)
      exact ⟨y, mem_inter.mpr ⟨mem_erase.mpr ⟨fun h0 => hy_not_A (h0 ▸ hxA), hy.1⟩,
        mem_sdiff.mpr ⟨hy.2, hy_not_A⟩⟩⟩
    have hdisj_Cx : (Cx : Set (Finset V)).PairwiseDisjoint (fun D => (D.erase x) ∩ (Bx \ A)) := by
      intro D₁ h1 D₂ h2 hne
      rw [mem_coe, mem_filter] at h1 h2
      rw [Function.onFun, disjoint_left]
      intro z hz1 hz2; rw [mem_inter, mem_erase] at hz1 hz2
      exact hne (H.unique_edge_of_pair hz1.1.1.symm (hC (mem_of_mem_erase h1.1))
        (hC (mem_of_mem_erase h2.1)) h1.2 hz1.1.2 h2.2 hz2.1.2)
    have hsub_Bx : Cx.biUnion (fun D => (D.erase x) ∩ (Bx \ A)) ⊆ Bx \ A := by
      intro z hz; rcases mem_biUnion.mp hz with ⟨_, _, hzI⟩; exact (mem_inter.mp hzI).2
    have hBx_sdiff : (Bx \ A).card = 2 := by
      have hsp := card_sdiff_add_card_inter Bx A
      have h1 : 1 ≤ (Bx ∩ A).card := card_pos.mpr (hinter Bx hBxC A hAC hBx_ne_A)
      have h2 : (Bx ∩ A).card ≤ 1 := H.linear Bx (hC hBxC) A (hC hAC) hBx_ne_A
      have hBx3 := h3 Bx (hC hBxC)
      omega
    calc Cx.card = ∑ _D ∈ Cx, 1 := by simp
      _ ≤ ∑ D ∈ Cx, ((D.erase x) ∩ (Bx \ A)).card := sum_le_sum fun D hD => card_pos.mpr (hmeet_Bx D hD)
      _ = (Cx.biUnion (fun D => (D.erase x) ∩ (Bx \ A))).card := (card_biUnion hdisj_Cx).symm
      _ ≤ (Bx \ A).card := card_le_card hsub_Bx
      _ = 2 := hBx_sdiff
  have hcov_C' : C' ⊆ A.biUnion (fun x => C'.filter (fun D => x ∈ D)) := by
    intro D hDC'
    obtain ⟨x, hx⟩ := hinter A hAC D (mem_of_mem_erase hDC') (mem_erase.mp hDC').1.symm
    rw [mem_inter] at hx
    exact mem_biUnion.mpr ⟨x, hx.1, mem_filter.mpr ⟨hDC', hx.2⟩⟩
  -- Pick `x₁ ∈ A`: equality `(C'.filter (x₁ ∈ ·)).card = 2` holds!
  obtain ⟨x₁, hx₁A⟩ := card_pos.mp (by rw [h3 A (hC hAC)]; omega)
  have hx₁_eq2 : (C'.filter (fun D => x₁ ∈ D)).card = 2 := by
    by_contra hne2
    have hlt2 : (C'.filter (fun D => x₁ ∈ D)).card < 2 := lt_of_le_of_ne (hper_x_le x₁ hx₁A) hne2
    have hlt6 : C'.card < 6 := by
      calc C'.card
          ≤ (A.biUnion (fun x => C'.filter (fun D => x ∈ D))).card := card_le_card hcov_C'
        _ ≤ ∑ x ∈ A, (C'.filter (fun D => x ∈ D)).card := card_biUnion_le
        _ < ∑ _x ∈ A, 2 := sum_lt_sum hper_x_le ⟨x₁, hx₁A, hlt2⟩
        _ = 6 := by simp [h3 A (hC hAC)]
    omega
  -- Let `P₁` be the 4-element union of the two petals `D.erase x₁` through `x₁`:
  let Cx₁ := C'.filter (fun D => x₁ ∈ D)
  let P₁ := Cx₁.biUnion (fun D => D.erase x₁)
  have hdisj_P₁ : (Cx₁ : Set (Finset V)).PairwiseDisjoint (fun D => D.erase x₁) := by
    intro D₁ h1 D₂ h2 hne
    rw [mem_coe, mem_filter] at h1 h2
    rw [Function.onFun, disjoint_left]
    intro z hz1 hz2; rw [mem_erase] at hz1 hz2
    exact hne (H.unique_edge_of_pair hz1.1.symm (hC (mem_of_mem_erase h1.1))
      (hC (mem_of_mem_erase h2.1)) h1.2 hz1.2 h2.2 hz2.2)
  have hdisj_A_P₁ : Disjoint A P₁ := by
    rw [disjoint_left]
    intro z hzA hzP₁
    rcases mem_biUnion.mp hzP₁ with ⟨D, hDCx₁, hzD⟩
    rcases mem_filter.mp hDCx₁ with ⟨hDC', hx₁D⟩
    rcases mem_erase.mp hzD with ⟨hzx₁, hzD'⟩
    exact (mem_erase.mp hDC').1
      (H.unique_edge_of_pair hzx₁ (hC (mem_of_mem_erase hDC')) (hC hAC) hzD' hx₁D hzA hx₁A)
  have hP₁_card : P₁.card = 4 := by
    rw [card_biUnion hdisj_P₁]
    calc ∑ D ∈ Cx₁, (D.erase x₁).card
        = ∑ _D ∈ Cx₁, 2 := sum_congr rfl fun D hD => by
            rw [mem_filter] at hD
            rw [card_erase_of_mem hD.2, h3 D (hC (mem_of_mem_erase hD.1))]
      _ = 4 := by simp [Cx₁, hx₁_eq2]
  -- Every `B ∈ C` lies inside `A ∪ P₁`:
  have hU_eq : C.biUnion id = A ∪ P₁ := by
    apply Subset.antisymm
    · intro z hz
      rcases mem_biUnion.mp hz with ⟨B, hBC, hzB⟩
      by_cases hBA : B = A
      · subst hBA; exact mem_union_left _ hzB
      · by_cases hx₁B : x₁ ∈ B
        · by_cases hzx₁ : z = x₁
          · subst hzx₁; exact mem_union_left _ hx₁A
          · refine mem_union_right _ (mem_biUnion.mpr ⟨B, ?_, mem_erase.mpr ⟨hzx₁, hzB⟩⟩)
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨hBA, hBC⟩, hx₁B⟩
        · -- `x₁ ∉ B` and `B ≠ A`: `B` meets `A` in `1` vertex AND meets both petals of `Cx₁`!
          have hBA_one : (B ∩ A).card = 1 := by
            apply le_antisymm (H.linear B (hC hBC) A (hC hAC) hBA)
            exact card_pos.mpr (hinter B hBC A hAC hBA)
          have hBP₁_ge2 : 2 ≤ (B ∩ P₁).card := by
            have hmeet_each : ∀ D ∈ Cx₁, (B ∩ D.erase x₁).Nonempty := by
              intro D hDCx₁
              rcases mem_filter.mp hDCx₁ with ⟨hDC', hx₁D⟩
              have hBD_ne : B ≠ D := fun h0 => hx₁B (h0 ▸ hx₁D)
              obtain ⟨y, hy⟩ := hinter B hBC D (mem_of_mem_erase hDC') hBD_ne
              rw [mem_inter] at hy
              exact ⟨y, mem_inter.mpr ⟨hy.1, mem_erase.mpr ⟨fun h0 => hx₁B (h0 ▸ hy.1), hy.2⟩⟩⟩
            have hdisj_BD : (Cx₁ : Set (Finset V)).PairwiseDisjoint (fun D => B ∩ D.erase x₁) :=
              fun D₁ h1 D₂ h2 hne => Disjoint.mono inter_subset_right inter_subset_right
                (hdisj_P₁ h1 h2 hne)
            have hsub_BP₁ : Cx₁.biUnion (fun D => B ∩ D.erase x₁) ⊆ B ∩ P₁ := by
              intro y hy; rcases mem_biUnion.mp hy with ⟨D, hD, hyI⟩
              rw [mem_inter] at hyI
              exact mem_inter.mpr ⟨hyI.1, mem_biUnion.mpr ⟨D, hD, hyI.2⟩⟩
            calc 2 = ∑ _D ∈ Cx₁, 1 := by simp [Cx₁, hx₁_eq2]
              _ ≤ ∑ D ∈ Cx₁, (B ∩ D.erase x₁).card := sum_le_sum fun D hD => card_pos.mpr (hmeet_each D hD)
              _ = (Cx₁.biUnion (fun D => B ∩ D.erase x₁)).card := (card_biUnion hdisj_BD).symm
              _ ≤ (B ∩ P₁).card := card_le_card hsub_BP₁
          have hdisj_B : Disjoint (B ∩ A) (B ∩ P₁) :=
            Disjoint.mono inter_subset_right inter_subset_right hdisj_A_P₁
          have hB_sub_AP₁ : B ⊆ A ∪ P₁ := by
            have hsub_inter : (B ∩ A) ∪ (B ∩ P₁) ⊆ B :=
              union_subset inter_subset_left inter_subset_left
            have hcard_3 : 3 ≤ ((B ∩ A) ∪ (B ∩ P₁)).card := by
              rw [card_union_of_disjoint hdisj_B, hBA_one]; omega
            have hB_eq : (B ∩ A) ∪ (B ∩ P₁) = B :=
              eq_of_subset_of_card_le hsub_inter (by rw [h3 B (hC hBC)]; exact hcard_3)
            rw [← hB_eq]
            exact union_subset (Subset.trans inter_subset_right subset_union_left)
              (Subset.trans inter_subset_right subset_union_right)
          exact hB_sub_AP₁ hzB
    · refine union_subset (subset_biUnion_of_mem id hAC) ?_
      intro z hzP₁
      rcases mem_biUnion.mp hzP₁ with ⟨D, hDCx₁, hzD⟩
      exact mem_biUnion.mpr ⟨D, mem_of_mem_erase (mem_filter.mp hDCx₁).1, mem_of_mem_erase hzD⟩
  have hU_card7 : (C.biUnion id).card = 7 := by
    rw [hU_eq, card_union_of_disjoint hdisj_A_P₁, h3 A (hC hAC), hP₁_card]
  exact ⟨hU_card7, hC, hC7, fun e he => ⟨subset_biUnion_of_mem id he, h3 e (hC he)⟩⟩

end ThreeUniformStructure

/-! ### 2. Lemma 1.2: Fano-Subplane Elimination at $n = 13$ -/

section FanoEliminationN13

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unconditional global Fano degree bound at `n = 13`: in ANY 3-uniform `H : LinearHypergraph V`
on `13` vertices containing a Fano subplane `F` on `U`, at least one Fano triple `ℓ ∈ F` meets
at most `12 < 13` other triples of `H` (`∑_{ℓ ∈ F} d(ℓ) ≤ 42 + 3 * 15 = 87 < 91 = 7 * 13`). -/
theorem exists_fano_triple_lineDegree_le_12 (H : LinearHypergraph V)
    (hn13 : Fintype.card V = 13) (h3 : ∀ e ∈ H.edges, e.card = 3)
    {U : Finset V} {F : Finset (Finset V)} (hF : IsFanoSubplane H U F) :
    ∃ ℓ ∈ F, H.lineDegree ℓ ≤ 12 := by
  let W := (univ : Finset V) \ U
  have hW6 : W.card = 6 := by rw [card_compl_finset, hn13, hF.1]
  let E' := H.edges \ F
  let E'_act := E'.filter (fun e => (e ∩ U).Nonempty)
  -- Every `e ∈ E'_act` has `(e ∩ U).card = 1` and `(e ∩ W).card = 2`, injecting into `W.powersetCard 2`:
  have hE'_act_le_15 : E'_act.card ≤ 15 := by
    have hcard_W2 : (W.powersetCard 2).card = 15 := by rw [card_powersetCard, hW6]; decide
    rw [← hcard_W2]
    have hinj : Set.InjOn (fun e => e ∩ W) E'_act := by
      intro e₁ he₁ e₂ he₂ heq
      rw [mem_coe, mem_filter] at he₁ he₂
      have h1U : (e₁ ∩ U).card = 1 :=
        le_antisymm (hF.outside_inter_le_one he₁.1) (card_pos.mpr he₁.2)
      have h1W : (e₁ ∩ W).card = 2 := by
        have hsp : (e₁ \ U).card + (e₁ ∩ U).card = e₁.card := card_sdiff_add_card_inter e₁ U
        have heq_W : e₁ ∩ W = e₁ \ U := by ext x; simp [W]
        rw [heq_W]; have := h3 e₁ (mem_sdiff.mp he₁.1).1; omega
      rcases card_eq_two.mp h1W with ⟨w₁, w₂, hw12, hw_eq⟩
      have heq' : e₁ ∩ W = e₂ ∩ W := heq
      have hw1_e1 : w₁ ∈ e₁ := (mem_inter.mp (by rw [hw_eq]; simp)).1
      have hw2_e1 : w₂ ∈ e₁ := (mem_inter.mp (by rw [hw_eq]; simp)).1
      have hw1_e2 : w₁ ∈ e₂ := (mem_inter.mp (by rw [← heq', hw_eq]; simp)).1
      have hw2_e2 : w₂ ∈ e₂ := (mem_inter.mp (by rw [← heq', hw_eq]; simp)).1
      exact H.unique_edge_of_pair hw12 (mem_sdiff.mp he₁.1).1 (mem_sdiff.mp he₂.1).1
        hw1_e1 hw2_e1 hw1_e2 hw2_e2
    calc E'_act.card = (E'_act.image (fun e => e ∩ W)).card := (card_image_of_injOn hinj).symm
      _ ≤ (W.powersetCard 2).card := by
        apply card_le_card
        intro p hp; rcases mem_image.mp hp with ⟨e, he, rfl⟩
        rw [mem_filter] at he
        have h1U : (e ∩ U).card = 1 :=
          le_antisymm (hF.outside_inter_le_one he.1) (card_pos.mpr he.2)
        have h1W : (e ∩ W).card = 2 := by
          have hsp : (e \ U).card + (e ∩ U).card = e.card := card_sdiff_add_card_inter e U
          have heq_W : e ∩ W = e \ U := by ext x; simp [W]
          rw [heq_W]; have := h3 e (mem_sdiff.mp he.1).1; omega
        exact mem_powersetCard.mpr ⟨inter_subset_right, h1W⟩
  -- Sum of outside vertex degrees over `U` equals `E'_act.card ≤ 15`:
  have hsum_U : ∑ u ∈ U, (E'.filter (fun e => u ∈ e)).card = E'_act.card := by
    have hdisj_U : (U : Set V).PairwiseDisjoint (fun u => E'.filter (fun e => u ∈ e)) := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [Function.onFun, disjoint_left]
      intro e he1 he2
      rw [mem_filter] at he1 he2
      have hsub : ({u₁, u₂} : Finset V) ⊆ e ∩ U := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨he1.2, hu₁⟩
        · exact mem_inter.mpr ⟨he2.2, hu₂⟩
      have h2 : 2 ≤ (e ∩ U).card := card_pair hne ▸ card_le_card hsub
      have h1 := hF.outside_inter_le_one he1.1
      omega
    rw [← card_biUnion hdisj_U]
    congr 1
    ext e
    simp only [E'_act, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨u, huU, heE', hue⟩; exact ⟨heE', ⟨u, mem_inter.mpr ⟨hue, huU⟩⟩⟩
    · rintro ⟨heE', ⟨u, hu⟩⟩
      rw [mem_inter] at hu; exact ⟨u, hu.2, heE', hu.1⟩
  -- Bound `H.lineDegree ℓ ≤ 6 + ∑ u ∈ ℓ, (E'.filter (u ∈ ·)).card` for each `ℓ ∈ F`:
  have hdeg_ℓ : ∀ ℓ ∈ F, H.lineDegree ℓ ≤ 6 + ∑ u ∈ ℓ, (E'.filter (fun e => u ∈ e)).card := by
    intro ℓ hℓF
    have hsub : (H.edges.erase ℓ).filter (fun f => (ℓ ∩ f).Nonempty) ⊆
        (F.erase ℓ) ∪ ℓ.biUnion (fun u => E'.filter (fun e => u ∈ e)) := by
      intro f hf
      rcases mem_filter.mp hf with ⟨hfer, ⟨u, hu⟩⟩
      rw [mem_erase] at hfer
      rw [mem_inter] at hu
      by_cases hfF : f ∈ F
      · exact mem_union_left _ (mem_erase.mpr ⟨hfer.1, hfF⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu.1,
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨hfer.2, hfF⟩, hu.2⟩⟩)
    calc H.lineDegree ℓ
        ≤ ((F.erase ℓ) ∪ ℓ.biUnion (fun u => E'.filter (fun e => u ∈ e))).card := card_le_card hsub
      _ ≤ (F.erase ℓ).card + (ℓ.biUnion (fun u => E'.filter (fun e => u ∈ e))).card := card_union_le _ _
      _ ≤ 6 + ∑ u ∈ ℓ, (E'.filter (fun e => u ∈ e)).card := by
        rw [card_erase_of_mem hℓF, hF.2.2.1]
        exact Nat.add_le_add_left card_biUnion_le 6
  -- Double count over `ℓ ∈ F`:
  have hdouble : ∑ ℓ ∈ F, ∑ u ∈ ℓ, (E'.filter (fun e => u ∈ e)).card =
      3 * ∑ u ∈ U, (E'.filter (fun e => u ∈ e)).card := by
    have h1 : ∑ ℓ ∈ F, ∑ u ∈ ℓ, (E'.filter (fun e => u ∈ e)).card =
        ∑ ℓ ∈ F, ∑ u ∈ U, if u ∈ ℓ then (E'.filter (fun e => u ∈ e)).card else 0 := by
      refine sum_congr rfl fun ℓ hℓF => ?_
      rw [← sum_filter]
      congr 1; ext u; simp only [mem_filter]
      exact ⟨fun huℓ => ⟨(hF.2.2.2 ℓ hℓF).1 huℓ, huℓ⟩, fun h => h.2⟩
    rw [h1, sum_comm, mul_sum]
    refine sum_congr rfl fun u huU => ?_
    rw [← sum_filter, sum_const, hF.vertex_degree_three huU, smul_eq_mul]
  by_contra hall_gt
  have hge_91 : 91 ≤ ∑ ℓ ∈ F, H.lineDegree ℓ := by
    calc 91 = ∑ _ℓ ∈ F, 13 := by simp [hF.2.2.1]
      _ ≤ ∑ ℓ ∈ F, H.lineDegree ℓ := by
        refine sum_le_sum fun ℓ hℓF => ?_
        by_contra hlt; exact hall_gt ⟨ℓ, hℓF, by omega⟩
  have hle_87 : ∑ ℓ ∈ F, H.lineDegree ℓ ≤ 87 := by
    calc ∑ ℓ ∈ F, H.lineDegree ℓ
        ≤ ∑ ℓ ∈ F, (6 + ∑ u ∈ ℓ, (E'.filter (fun e => u ∈ e)).card) := sum_le_sum hdeg_ℓ
      _ = (∑ _ℓ ∈ F, 6) + ∑ ℓ ∈ F, ∑ u ∈ ℓ, (E'.filter (fun e => u ∈ e)).card := sum_add_distrib
      _ = 42 + 3 * E'_act.card := by simp [hF.2.2.1, hdouble, hsum_U]
      _ ≤ 87 := by omega
  omega

/-- **Sharp `≤ 9 < 13` Fano Obstruction (`exists_fano_triple_degree_le_9_of_outside_minDeg_13`)**:
For a 3-uniform linear hypergraph on 13 vertices containing a Fano subplane `F`, if `S ⊆ H.edges` has `(S \ F).Nonempty` and every outside
triple `e ∈ S \ F` meets `≥ 13` triples of `S.erase e`, then there exists a Fano triple `ℓ* ∈ F ∩ S`
meeting **at most `9 < 13`** triples of `S.erase ℓ*`! -/
theorem exists_fano_triple_degree_le_9_of_outside_minDeg_13 (H : LinearHypergraph V)
    (hn13 : Fintype.card V = 13) (h3 : ∀ e ∈ H.edges, e.card = 3)
    {U : Finset V} {F S : Finset (Finset V)} (hF : IsFanoSubplane H U F)
    (hS : S ⊆ H.edges) (hS_out_ne : (S \ F).Nonempty)
    (hdeg_out : ∀ e ∈ S \ F, 13 ≤ ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card) :
    ∃ ℓ ∈ F ∩ S, ((S.erase ℓ).filter (fun f => (ℓ ∩ f).Nonempty)).card ≤ 9 := by
  let W := (univ : Finset V) \ U
  have hW6 : W.card = 6 := by rw [card_compl_finset, hn13, hF.1]
  let S' := S \ F
  have hS'_sub_E' : S' ⊆ H.edges \ F := sdiff_subset_sdiff hS (Subset.refl F)
  -- Step A: No `e ∈ S'` can lie wholly inside `W` (`3 * 3 = 9 < 13`):
  have hno_pure_W : ∀ e ∈ S', (e ∩ U).card = 1 ∧ (e ∩ W).card = 2 := by
    intro e heS'
    have heH : e ∈ H.edges := hS (mem_sdiff.mp heS').1
    have hle1 : (e ∩ U).card ≤ 1 := hF.outside_inter_le_one (hS'_sub_E' heS')
    have hpart_e : (e ∩ U).card + (e ∩ W).card = 3 := by
      have hsp : (e \ U).card + (e ∩ U).card = e.card := card_sdiff_add_card_inter e U
      have heq_W : e ∩ W = e \ U := by ext x; simp [W]
      rw [heq_W]
      rw [h3 e heH] at hsp
      omega
    by_cases h0 : (e ∩ U).card = 0
    · exfalso
      have heW : e ⊆ W := by
        intro x hxe
        have hxNotU : x ∉ U := by
          intro hxU
          have : 0 < (e ∩ U).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxe, hxU⟩⟩
          omega
        exact mem_sdiff.mpr ⟨mem_univ x, hxNotU⟩
      -- Every neighbor `f ∈ S.erase e` meeting `e` cannot be in `F` (since `e ⊆ W` is disjoint from `U`),
      -- so `f ∈ S'.erase e` shares `w ∈ e` and has `(f \ {w}) ∩ (W \ e)` nonempty!
      have hsub_N : (S.erase e).filter (fun f => (e ∩ f).Nonempty) ⊆
          e.biUnion (fun w => (S'.erase e).filter (fun f => w ∈ f)) := by
        intro f hf
        rcases mem_filter.mp hf with ⟨hfer, ⟨w, hw⟩⟩
        rw [mem_erase] at hfer; rw [mem_inter] at hw
        have hfNotF : f ∉ F := fun hfF =>
          (mem_sdiff.mp (heW hw.1)).2 ((hF.2.2.2 f hfF).1 hw.2)
        exact mem_biUnion.mpr ⟨w, hw.1,
          mem_filter.mpr ⟨mem_erase.mpr ⟨hfer.1, mem_sdiff.mpr ⟨hfer.2, hfNotF⟩⟩, hw.2⟩⟩
      have hper_w : ∀ w ∈ e, ((S'.erase e).filter (fun f => w ∈ f)).card ≤ 3 := by
        intro w hwe
        let Sw := (S'.erase e).filter (fun f => w ∈ f)
        have hmeet_We : ∀ f ∈ Sw, ((f.erase w) ∩ (W \ e)).Nonempty := by
          intro f hfSw
          rcases mem_filter.mp hfSw with ⟨hf_er, hwf⟩
          have hfS' : f ∈ S' := mem_of_mem_erase hf_er
          have hfe_ne : f ≠ e := (mem_erase.mp hf_er).1
          have hfH : f ∈ H.edges := hS (mem_sdiff.mp hfS').1
          have hfU_le1 : (f ∩ U).card ≤ 1 := hF.outside_inter_le_one (hS'_sub_E' hfS')
          have hfW_ge2 : 2 ≤ (f ∩ W).card := by
            have hsp := card_sdiff_add_card_inter f U
            have heq_W : f ∩ W = f \ U := by ext z; simp [W]
            rw [heq_W]; have := h3 f hfH; omega
          have hfw_er : 1 ≤ ((f ∩ W).erase w).card := by
            have h1 := card_erase_le (s := f ∩ W) (a := w)
            by_cases hw_in : w ∈ f ∩ W
            · rw [card_erase_of_mem hw_in]; omega
            · rw [erase_eq_of_notMem hw_in]; omega
          obtain ⟨z, hz⟩ := card_pos.mp hfw_er
          rcases mem_erase.mp hz with ⟨hzw, hzI⟩
          rcases mem_inter.mp hzI with ⟨hzf, hzW⟩
          have hz_not_e : z ∉ e := fun hze =>
            hfe_ne (H.unique_edge_of_pair hzw hfH heH hzf hwf hze hwe)
          exact ⟨z, mem_inter.mpr ⟨mem_erase.mpr ⟨hzw, hzf⟩, mem_sdiff.mpr ⟨hzW, hz_not_e⟩⟩⟩
        have hdisj_Sw : (Sw : Set (Finset V)).PairwiseDisjoint (fun f => (f.erase w) ∩ (W \ e)) := by
          intro f₁ h1 f₂ h2 hne
          rw [mem_coe, mem_filter] at h1 h2
          rw [Function.onFun, disjoint_left]
          intro z hz1 hz2; rw [mem_inter, mem_erase] at hz1 hz2
          exact hne (H.unique_edge_of_pair hz1.1.1.symm
            (hS (mem_sdiff.mp (mem_of_mem_erase h1.1)).1)
            (hS (mem_sdiff.mp (mem_of_mem_erase h2.1)).1)
            h1.2 hz1.1.2 h2.2 hz2.1.2)
        have hsub_We : Sw.biUnion (fun f => (f.erase w) ∩ (W \ e)) ⊆ W \ e := by
          intro z hz; rcases mem_biUnion.mp hz with ⟨_, _, hzI⟩; exact (mem_inter.mp hzI).2
        have hWe3 : (W \ e).card = 3 := by
          have := card_sdiff_add_card_eq_card heW
          have := h3 e heH; omega
        calc Sw.card = ∑ _f ∈ Sw, 1 := by simp
          _ ≤ ∑ f ∈ Sw, ((f.erase w) ∩ (W \ e)).card := sum_le_sum fun f hf => card_pos.mpr (hmeet_We f hf)
          _ = (Sw.biUnion (fun f => (f.erase w) ∩ (W \ e))).card := (card_biUnion hdisj_Sw).symm
          _ ≤ (W \ e).card := card_le_card hsub_We
          _ = 3 := hWe3
      have hle9 : ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ 9 := by
        calc ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card
            ≤ (e.biUnion (fun w => (S'.erase e).filter (fun f => w ∈ f))).card := card_le_card hsub_N
          _ ≤ ∑ w ∈ e, ((S'.erase e).filter (fun f => w ∈ f)).card := card_biUnion_le
          _ ≤ ∑ _w ∈ e, 3 := sum_le_sum hper_w
          _ = 9 := by simp [h3 e heH]
      have hge13 := hdeg_out e heS'
      omega
    · omega
  -- Step B: Exact saturation at every `(1, 2)`-triple `e = {u, w₁, w₂} ∈ S'`:
  -- (1) `F.filter (u ∈ ·) ⊆ S`; (2) `(S'.filter (u ∈ ·)).card = 3`;
  -- (3) for every `w ∈ e ∩ W` and every `w' ∈ W` (`w' ≠ w`), `∃ f ∈ S', w ∈ f ∧ w' ∈ f`!
  have hsaturate : ∀ e ∈ S',
      (∀ u ∈ e ∩ U, F.filter (fun ℓ => u ∈ ℓ) ⊆ S ∧ (S'.filter (fun f => u ∈ f)).card = 3) ∧
      (∀ w ∈ e ∩ W, ∀ w' ∈ W, w' ≠ w → ∃ f ∈ S', w ∈ f ∧ w' ∈ f) := by
    intro e heS'
    have heH : e ∈ H.edges := hS (mem_sdiff.mp heS').1
    have ⟨heU1, heW2⟩ := hno_pure_W e heS'
    rcases card_eq_one.mp heU1 with ⟨u, hu_eq⟩
    rcases card_eq_two.mp heW2 with ⟨w₁, w₂, hw12, hw_eq⟩
    have hu_in_eU : u ∈ e ∩ U := hu_eq ▸ mem_singleton_self u
    have hu_e : u ∈ e := (mem_inter.mp hu_in_eU).1
    have hu_U : u ∈ U := (mem_inter.mp hu_in_eU).2
    have hw1_in_eW : w₁ ∈ e ∩ W := hw_eq ▸ mem_insert_self w₁ {w₂}
    have hw2_in_eW : w₂ ∈ e ∩ W := hw_eq ▸ mem_insert_of_mem (mem_singleton_self w₂)
    have hw1_e : w₁ ∈ e := (mem_inter.mp hw1_in_eW).1
    have hw2_e : w₂ ∈ e := (mem_inter.mp hw2_in_eW).1
    have hw1_W : w₁ ∈ W := (mem_inter.mp hw1_in_eW).2
    have hw2_W : w₂ ∈ W := (mem_inter.mp hw2_in_eW).2
    have he_eq : e = {u, w₁, w₂} := by
      have hdisj_eUW : Disjoint (e ∩ U) (e ∩ W) :=
        Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff_self_right
      have hun_e : (e ∩ U) ∪ (e ∩ W) = e := by
        apply eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left)
        rw [card_union_of_disjoint hdisj_eUW, heU1, heW2, h3 e heH]
      rw [← hun_e, hu_eq, hw_eq]
      ext z; simp; tauto
    -- Partition `NS(e)` into 4 pieces: `NF_u`, `NS'_u`, `NS'_w1`, `NS'_w2`:
    let NS_e := (S.erase e).filter (fun f => (e ∩ f).Nonempty)
    let NF_u := (F.filter (fun ℓ => u ∈ ℓ)) ∩ S
    let NS'_u := (S'.erase e).filter (fun f => u ∈ f)
    let NS'_w1 := (S'.erase e).filter (fun f => w₁ ∈ f)
    let NS'_w2 := (S'.erase e).filter (fun f => w₂ ∈ f)
    have hcov4 : NS_e ⊆ NF_u ∪ NS'_u ∪ NS'_w1 ∪ NS'_w2 := by
      intro f hf
      rcases mem_filter.mp hf with ⟨hfer, ⟨z, hz⟩⟩
      rcases mem_erase.mp hfer with ⟨hfe, hfS⟩
      rw [he_eq, mem_inter] at hz
      by_cases hfF : f ∈ F
      · have hzU : z ∈ U := (hF.2.2.2 f hfF).1 hz.2
        simp only [mem_insert, mem_singleton] at hz
        rcases hz.1 with rfl | rfl | rfl
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_inter.mpr ⟨mem_filter.mpr ⟨hfF, hz.2⟩, hfS⟩)))
        · exact absurd hzU (mem_sdiff.mp hw1_W).2
        · exact absurd hzU (mem_sdiff.mp hw2_W).2
      · have hfS'_er : f ∈ S'.erase e := mem_erase.mpr ⟨hfe, mem_sdiff.mpr ⟨hfS, hfF⟩⟩
        simp only [mem_insert, mem_singleton] at hz
        rcases hz.1 with rfl | rfl | rfl
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hfS'_er, hz.2⟩)))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hfS'_er, hz.2⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hfS'_er, hz.2⟩)
    -- Bounds on each of the 4 pieces: `≤ 3`, `≤ 2`, `≤ 4`, `≤ 4`:
    have hNF_le : NF_u.card ≤ 3 := by
      calc NF_u.card ≤ (F.filter (fun ℓ => u ∈ ℓ)).card := card_le_card inter_subset_left
        _ = 3 := hF.vertex_degree_three hu_U
    have hW_rem_card : (W \ {w₁, w₂}).card = 4 := by
      have hsub_ww : ({w₁, w₂} : Finset V) ⊆ W := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have := card_sdiff_add_card_eq_card hsub_ww
      rw [card_pair hw12, hW6] at this; omega
    have hNS'_u_le : NS'_u.card ≤ 2 := by
      have hdisj_u : (NS'_u : Set (Finset V)).PairwiseDisjoint (fun f => f ∩ W) := by
        intro f₁ h1 f₂ h2 hne
        rw [mem_coe, mem_filter] at h1 h2
        rw [Function.onFun, disjoint_left]
        intro z hz1 hz2; rw [mem_inter] at hz1 hz2
        have hzu : z ≠ u := fun h0 => (mem_sdiff.mp hz1.2).2 (h0 ▸ hu_U)
        exact hne (H.unique_edge_of_pair hzu
          (hS (mem_sdiff.mp (mem_of_mem_erase h1.1)).1)
          (hS (mem_sdiff.mp (mem_of_mem_erase h2.1)).1)
          hz1.1 h1.2 hz2.1 h2.2)
      have hsub_u : NS'_u.biUnion (fun f => f ∩ W) ⊆ W \ {w₁, w₂} := by
        intro z hz; rcases mem_biUnion.mp hz with ⟨f, hf, hzI⟩
        rcases mem_filter.mp hf with ⟨hfer, huf⟩
        rcases mem_inter.mp hzI with ⟨hzf, hzW⟩
        refine mem_sdiff.mpr ⟨hzW, fun hz_ww => ?_⟩
        have hze : z ∈ e := by
          simp only [mem_insert, mem_singleton] at hz_ww
          rcases hz_ww with rfl | rfl <;> assumption
        have hzu : z ≠ u := fun h0 => (mem_sdiff.mp hzW).2 (h0 ▸ hu_U)
        exact (mem_erase.mp hfer).1 (H.unique_edge_of_pair hzu
          (hS (mem_sdiff.mp (mem_of_mem_erase hfer)).1) heH hzf huf hze hu_e)
      have h2_mul : 2 * NS'_u.card ≤ 4 := by
        calc 2 * NS'_u.card = NS'_u.card * 2 := Nat.mul_comm _ _
          _ = ∑ _f ∈ NS'_u, 2 := by simp
          _ = ∑ f ∈ NS'_u, (f ∩ W).card := sum_congr rfl fun f hf =>
              (hno_pure_W f (mem_of_mem_erase (mem_filter.mp hf).1)).2.symm
          _ = (NS'_u.biUnion (fun f => f ∩ W)).card := (card_biUnion hdisj_u).symm
          _ ≤ (W \ {w₁, w₂}).card := card_le_card hsub_u
          _ = 4 := hW_rem_card
      omega
    -- Map `f ∈ NS'_wi` (`i = 1, 2`) to its unique second `W`-vertex `(f ∩ W).erase w_i` inside `W \ {w₁, w₂}`!
    have wi_bound : ∀ wi : V, wi ∈ ({w₁, w₂} : Finset V) →
        ((S'.erase e).filter (fun f => wi ∈ f)).card ≤ 4 ∧
        (((S'.erase e).filter (fun f => wi ∈ f)).card = 4 →
          ∀ w' ∈ W \ {w₁, w₂}, ∃ f ∈ S', wi ∈ f ∧ w' ∈ f) := by
      intro wi hwi_mem
      have hwi_e : wi ∈ e := by
        simp only [mem_insert, mem_singleton] at hwi_mem
        rcases hwi_mem with rfl | rfl <;> assumption
      have hwi_W : wi ∈ W := by
        simp only [mem_insert, mem_singleton] at hwi_mem
        rcases hwi_mem with rfl | rfl <;> assumption
      let Swi := (S'.erase e).filter (fun f => wi ∈ f)
      have hfW_singleton : ∀ f ∈ Swi, ((f ∩ W).erase wi).card = 1 ∧ (f ∩ W).erase wi ⊆ W \ {w₁, w₂} := by
        intro f hf
        rcases mem_filter.mp hf with ⟨hfer, hwif⟩
        have hfS' : f ∈ S' := mem_of_mem_erase hfer
        have hfW2 := (hno_pure_W f hfS').2
        have hc1 : ((f ∩ W).erase wi).card = 1 := by
          rw [card_erase_of_mem (mem_inter.mpr ⟨hwif, hwi_W⟩), hfW2]
        refine ⟨hc1, ?_⟩
        intro z hz
        rcases mem_erase.mp hz with ⟨hzwi, hzI⟩
        rcases mem_inter.mp hzI with ⟨hzf, hzW⟩
        refine mem_sdiff.mpr ⟨hzW, fun hz_ww => ?_⟩
        have hze : z ∈ e := by
          simp only [mem_insert, mem_singleton] at hz_ww
          rcases hz_ww with rfl | rfl <;> assumption
        exact (mem_erase.mp hfer).1 (H.unique_edge_of_pair hzwi
          (hS (mem_sdiff.mp hfS').1) heH hzf hwif hze hwi_e)
      have hdisj_wi : (Swi : Set (Finset V)).PairwiseDisjoint (fun f => (f ∩ W).erase wi) := by
        intro f₁ h1 f₂ h2 hne
        rw [mem_coe, mem_filter] at h1 h2
        rw [Function.onFun, disjoint_left]
        intro z hz1 hz2; rw [mem_erase, mem_inter] at hz1 hz2
        exact hne (H.unique_edge_of_pair hz1.1.symm
          (hS (mem_sdiff.mp (mem_of_mem_erase h1.1)).1)
          (hS (mem_sdiff.mp (mem_of_mem_erase h2.1)).1)
          h1.2 hz1.2.1 h2.2 hz2.2.1)
      have hsub_wi : Swi.biUnion (fun f => (f ∩ W).erase wi) ⊆ W \ {w₁, w₂} := by
        intro z hz; rcases mem_biUnion.mp hz with ⟨f, hf, hzI⟩
        exact (hfW_singleton f hf).2 hzI
      have hbi_card : (Swi.biUnion (fun f => (f ∩ W).erase wi)).card = Swi.card := by
        rw [card_biUnion hdisj_wi]
        calc ∑ f ∈ Swi, ((f ∩ W).erase wi).card
            = ∑ _f ∈ Swi, 1 := sum_congr rfl fun f hf => (hfW_singleton f hf).1
          _ = Swi.card := by simp
      have hle4 : Swi.card ≤ 4 := by
        rw [← hbi_card, ← hW_rem_card]
        exact card_le_card hsub_wi
      refine ⟨hle4, fun heq4 w' hw' => ?_⟩
      change Swi.card = 4 at heq4
      have hbi_eq : Swi.biUnion (fun f => (f ∩ W).erase wi) = W \ {w₁, w₂} :=
        eq_of_subset_of_card_le hsub_wi (by omega)
      rw [← hbi_eq, mem_biUnion] at hw'
      rcases hw' with ⟨f, hfSwi, hw'f⟩
      rcases mem_filter.mp hfSwi with ⟨hfer, hwif⟩
      exact ⟨f, mem_of_mem_erase hfer, hwif, (mem_inter.mp (mem_of_mem_erase hw'f)).1⟩
    have hw1_b := wi_bound w₁ (by simp)
    have hw2_b := wi_bound w₂ (by simp)
    have hsum13 : 13 ≤ NF_u.card + NS'_u.card + NS'_w1.card + NS'_w2.card := by
      have h13 := hdeg_out e heS'
      have hc_cov := card_le_card hcov4
      have hu1 := card_union_le (NF_u ∪ NS'_u ∪ NS'_w1) NS'_w2
      have hu2 := card_union_le (NF_u ∪ NS'_u) NS'_w1
      have hu3 := card_union_le NF_u NS'_u
      change 13 ≤ NS_e.card at h13
      omega
    have h1 := hw1_b.1
    have h2 := hw2_b.1
    change NS'_w1.card ≤ 4 at h1
    change NS'_w2.card ≤ 4 at h2
    have hNF_eq3 : NF_u.card = 3 := by omega
    have hNS'_u_eq2 : NS'_u.card = 2 := by omega
    have hNS'_w1_eq4 : NS'_w1.card = 4 := by omega
    have hNS'_w2_eq4 : NS'_w2.card = 4 := by omega
    refine ⟨?_, ?_⟩
    · intro u' hu'
      have hu'_eq : u' = u := mem_singleton.mp (hu_eq ▸ hu')
      subst u'
      have hF_sub_S : F.filter (fun ℓ => u ∈ ℓ) ⊆ S := by
        have hsub_inter : NF_u ⊆ F.filter (fun ℓ => u ∈ ℓ) := inter_subset_left
        have heq_inter : NF_u = F.filter (fun ℓ => u ∈ ℓ) :=
          eq_of_subset_of_card_le hsub_inter (by rw [hF.vertex_degree_three hu_U, hNF_eq3])
        intro ℓ hℓ; rw [← heq_inter] at hℓ; exact (mem_inter.mp hℓ).2
      have hS'_u_eq3 : (S'.filter (fun f => u ∈ f)).card = 3 := by
        have hins : S'.filter (fun f => u ∈ f) = insert e NS'_u := by
          ext f; simp only [NS'_u, mem_filter, mem_insert, mem_erase]
          constructor
          · intro ⟨hfS', huf⟩
            by_cases hfe : f = e; exact Or.inl hfe; exact Or.inr ⟨⟨hfe, hfS'⟩, huf⟩
          · rintro (rfl | ⟨⟨_, hfS'⟩, huf⟩); exact ⟨heS', hu_e⟩; exact ⟨hfS', huf⟩
        have hnot : e ∉ NS'_u := by simp [NS'_u]
        rw [hins, card_insert_of_notMem hnot, hNS'_u_eq2]
      exact ⟨hF_sub_S, hS'_u_eq3⟩
    · intro w hw w' hw'W hw'_ne
      rw [hw_eq] at hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · by_cases hw'2 : w' = w₂
        · subst hw'2; exact ⟨e, heS', hw1_e, hw2_e⟩
        · exact hw1_b.2 hNS'_w1_eq4 w' (mem_sdiff.mpr ⟨hw'W, by simp [hw'_ne, hw'2]⟩)
      · by_cases hw'1 : w' = w₁
        · subst hw'1; exact ⟨e, heS', hw2_e, hw1_e⟩
        · exact hw2_b.2 hNS'_w2_eq4 w' (mem_sdiff.mpr ⟨hw'W, by simp [hw'1, hw'_ne]⟩)
  -- Step C: Since `S'` is nonempty, ALL `15` pairs of `W` (`W.powersetCard 2`) are covered by `S'`!
  obtain ⟨e₀, he₀S'⟩ := hS_out_ne
  obtain ⟨w₀, hw₀⟩ := card_pos.mp (by rw [(hno_pure_W e₀ he₀S').2]; omega)
  have hw₀_W : w₀ ∈ W := (mem_inter.mp hw₀).2
  have hall_W_pairs : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ∃ f ∈ S', a ∈ f ∧ b ∈ f := by
    intro a haW b hbW hab
    by_cases ha0 : a = w₀
    · subst a
      exact (hsaturate e₀ he₀S').2 w₀ hw₀ b hbW hab.symm
    · obtain ⟨f₁, hf₁S', _, haf₁⟩ := (hsaturate e₀ he₀S').2 w₀ hw₀ a haW ha0
      exact (hsaturate f₁ hf₁S').2 a (mem_inter.mpr ⟨haf₁, haW⟩) b hbW hab.symm
  have hS'_card_15 : S'.card = 15 := by
    have hW2_15 : (W.powersetCard 2).card = 15 := by rw [card_powersetCard, hW6]; decide
    rw [← hW2_15]
    apply card_bij (fun f _ => f ∩ W)
    · intro f hf; exact mem_powersetCard.mpr ⟨inter_subset_right, (hno_pure_W f hf).2⟩
    · intro f₁ h1 f₂ h2 heq
      rcases card_eq_two.mp (hno_pure_W f₁ h1).2 with ⟨a, b, hab, hab_eq⟩
      have heq' : f₁ ∩ W = f₂ ∩ W := heq
      have ha1 : a ∈ f₁ := (mem_inter.mp (by rw [hab_eq]; simp)).1
      have hb1 : b ∈ f₁ := (mem_inter.mp (by rw [hab_eq]; simp)).1
      have ha2 : a ∈ f₂ := (mem_inter.mp (by rw [← heq', hab_eq]; simp)).1
      have hb2 : b ∈ f₂ := (mem_inter.mp (by rw [← heq', hab_eq]; simp)).1
      exact H.unique_edge_of_pair hab (hS (mem_sdiff.mp h1).1) (hS (mem_sdiff.mp h2).1)
        ha1 hb1 ha2 hb2
    · intro p hp
      rw [mem_powersetCard] at hp
      rcases card_eq_two.mp hp.2 with ⟨a, b, hab, rfl⟩
      obtain ⟨f, hfS', haf, hbf⟩ := hall_W_pairs a (hp.1 (by simp)) b (hp.1 (by simp)) hab
      refine ⟨f, hfS', ?_⟩
      symm; apply eq_of_subset_of_card_le
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨haf, hp.1 (by simp)⟩
        · exact mem_inter.mpr ⟨hbf, hp.1 (by simp)⟩
      · rw [(hno_pure_W f hfS').2, card_pair hab]
  -- Step D: Active vertices `A ⊆ U` have `3 * A.card = 15` (`A.card = 5`), leaving `2` inactive
  -- vertices `{u₆, u₇} = U \ A` whose Fano line `ℓ* = {u₆, u₇, u₅}` has `u₅ ∈ A` (`ℓ* ∈ S`) and degree `≤ 9`!
  let A := U.filter (fun u => (S'.filter (fun f => u ∈ f)).Nonempty)
  have hact_deg : ∀ u ∈ A, F.filter (fun ℓ => u ∈ ℓ) ⊆ S ∧ (S'.filter (fun f => u ∈ f)).card = 3 := by
    intro u huA
    rcases mem_filter.mp huA with ⟨huU, ⟨e, he⟩⟩
    rcases mem_filter.mp he with ⟨heS', hue⟩
    exact (hsaturate e heS').1 u (mem_inter.mpr ⟨hue, huU⟩)
  have hA_card5 : A.card = 5 := by
    have hdisj_U : (U : Set V).PairwiseDisjoint (fun u => S'.filter (fun f => u ∈ f)) := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [Function.onFun, disjoint_left]
      intro f hf1 hf2; rw [mem_filter] at hf1 hf2
      have hsub : ({u₁, u₂} : Finset V) ⊆ f ∩ U := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨hf1.2, hu₁⟩
        · exact mem_inter.mpr ⟨hf2.2, hu₂⟩
      have h2 : 2 ≤ (f ∩ U).card := card_pair hne ▸ card_le_card hsub
      have h1 := (hno_pure_W f hf1.1).1
      omega
    have hbi_S' : U.biUnion (fun u => S'.filter (fun f => u ∈ f)) = S' := by
      ext f; simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨_, _, hfS', _⟩; exact hfS'
      · intro hfS'
        obtain ⟨u, hu⟩ := card_pos.mp (by rw [(hno_pure_W f hfS').1]; omega)
        rw [mem_inter] at hu
        exact ⟨u, hu.2, hfS', hu.1⟩
    have h15 : 15 = ∑ u ∈ A, (S'.filter (fun f => u ∈ f)).card := by
      calc 15 = S'.card := hS'_card_15.symm
        _ = (U.biUnion (fun u => S'.filter (fun f => u ∈ f))).card := by rw [hbi_S']
        _ = ∑ u ∈ U, (S'.filter (fun f => u ∈ f)).card := card_biUnion hdisj_U
        _ = ∑ u ∈ A, (S'.filter (fun f => u ∈ f)).card := by
          symm; apply sum_subset (filter_subset _ U)
          intro u huU huNotA
          rw [card_eq_zero, ← not_nonempty_iff_eq_empty]
          exact fun hne => huNotA (mem_filter.mpr ⟨huU, hne⟩)
    have h3A : ∑ u ∈ A, (S'.filter (fun f => u ∈ f)).card = A.card * 3 := by
      calc ∑ u ∈ A, (S'.filter (fun f => u ∈ f)).card
          = ∑ _u ∈ A, 3 := sum_congr rfl fun u huA => (hact_deg u huA).2
        _ = A.card * 3 := by simp
    omega
  have hUA_card2 : (U \ A).card = 2 := by
    have hsubA : A ⊆ U := filter_subset _ U
    have hspA : (U \ A).card + A.card = U.card := card_sdiff_add_card_eq_card hsubA
    rw [hF.1, hA_card5] at hspA
    omega
  rcases card_eq_two.mp hUA_card2 with ⟨u₆, u₇, hu67, hUA_eq⟩
  have hu6_UA : u₆ ∈ U \ A := hUA_eq ▸ mem_insert_self u₆ {u₇}
  have hu7_UA : u₇ ∈ U \ A := hUA_eq ▸ mem_insert_of_mem (mem_singleton_self u₇)
  have hu6_U : u₆ ∈ U := (mem_sdiff.mp hu6_UA).1
  have hu7_U : u₇ ∈ U := (mem_sdiff.mp hu7_UA).1
  obtain ⟨ℓ, hℓF, hu6_ℓ, hu7_ℓ⟩ := hF.covers_pairs u₆ hu6_U u₇ hu7_U hu67
  have hℓ_sdiff : (ℓ \ {u₆, u₇}).card = 1 := by
    have hsub67 : ({u₆, u₇} : Finset V) ⊆ ℓ := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have := card_sdiff_add_card_eq_card hsub67
    rw [card_pair hu67, (hF.2.2.2 ℓ hℓF).2] at this; omega
  rcases card_eq_one.mp hℓ_sdiff with ⟨u₅, hu5_eq⟩
  have hu5_mem : u₅ ∈ ℓ \ {u₆, u₇} := hu5_eq ▸ mem_singleton_self u₅
  have hu5_ℓ : u₅ ∈ ℓ := (mem_sdiff.mp hu5_mem).1
  have hu5_not67 : u₅ ∉ ({u₆, u₇} : Finset V) := (mem_sdiff.mp hu5_mem).2
  have hu5_U : u₅ ∈ U := (hF.2.2.2 ℓ hℓF).1 hu5_ℓ
  have hu5_A : u₅ ∈ A := by
    by_contra hu5_notA
    have : u₅ ∈ U \ A := mem_sdiff.mpr ⟨hu5_U, hu5_notA⟩
    rw [hUA_eq] at this
    exact hu5_not67 this
  have hℓ_in_S : ℓ ∈ S := (hact_deg u₅ hu5_A).1 (mem_filter.mpr ⟨hℓF, hu5_ℓ⟩)
  have hℓ_eq : ℓ = {u₅, u₆, u₇} := by
    have hsub67 : ({u₆, u₇} : Finset V) ⊆ ℓ := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hun : (ℓ \ {u₆, u₇}) ∪ {u₆, u₇} = ℓ := sdiff_union_of_subset hsub67
    rw [← hun, hu5_eq]
    ext z; simp; tauto
  -- Bound `((S.erase ℓ).filter (fun f => (ℓ ∩ f).Nonempty)).card ≤ 6 + 3 = 9`:
  have hdeg_ℓ_le_9 : ((S.erase ℓ).filter (fun f => (ℓ ∩ f).Nonempty)).card ≤ 9 := by
    have hsub9 : (S.erase ℓ).filter (fun f => (ℓ ∩ f).Nonempty) ⊆
        (F.erase ℓ) ∪ (S'.filter (fun f => u₅ ∈ f)) := by
      intro f hf
      rcases mem_filter.mp hf with ⟨hfer, ⟨z, hz⟩⟩
      rcases mem_erase.mp hfer with ⟨hfℓ, hfS⟩
      rw [mem_inter] at hz
      by_cases hfF : f ∈ F
      · exact mem_union_left _ (mem_erase.mpr ⟨hfℓ, hfF⟩)
      · have hfS' : f ∈ S' := mem_sdiff.mpr ⟨hfS, hfF⟩
        rw [hℓ_eq] at hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz.1 with rfl | rfl | rfl
        · exact mem_union_right _ (mem_filter.mpr ⟨hfS', hz.2⟩)
        · exfalso; exact (mem_sdiff.mp hu6_UA).2
            (mem_filter.mpr ⟨hu6_U, ⟨f, mem_filter.mpr ⟨hfS', hz.2⟩⟩⟩)
        · exfalso; exact (mem_sdiff.mp hu7_UA).2
            (mem_filter.mpr ⟨hu7_U, ⟨f, mem_filter.mpr ⟨hfS', hz.2⟩⟩⟩)
    calc ((S.erase ℓ).filter (fun f => (ℓ ∩ f).Nonempty)).card
        ≤ ((F.erase ℓ) ∪ (S'.filter (fun f => u₅ ∈ f))).card := card_le_card hsub9
      _ ≤ (F.erase ℓ).card + (S'.filter (fun f => u₅ ∈ f)).card := card_union_le _ _
      _ = 6 + 3 := by rw [card_erase_of_mem hℓF, hF.2.2.1, (hact_deg u₅ hu5_A).2]
      _ = 9 := rfl
  exact ⟨ℓ, mem_inter.mpr ⟨hℓF, hℓ_in_S⟩, hdeg_ℓ_le_9⟩

/-- **Lemma 1.2 (`fano_subplane_degree_obstruction_n13`)**: On `Fintype.card V = 13`, if a
3-uniform `H : LinearHypergraph V` contains a Fano subplane `F` on a 7-subset `U ⊆ V`, then `L(H)`
contains **no** nonempty subgraph `S ⊆ H.edges` of minimum intersection degree `δ ≥ 13`. -/
theorem fano_subplane_degree_obstruction_n13 (H : LinearHypergraph V)
    (hn13 : Fintype.card V = 13) (h3 : ∀ e ∈ H.edges, e.card = 3)
    {U : Finset V} {F : Finset (Finset V)} (hF : IsFanoSubplane H U F)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges) (hSne : S.Nonempty)
    (hminDeg : ∀ e ∈ S, 13 ≤ ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card) :
    False := by
  -- Since `S` is nonempty, `S.card ≥ 14 > 7 = F.card`, so `(S \ F).Nonempty`:
  obtain ⟨e₀, he₀S⟩ := hSne
  have hScard_ge14 : 14 ≤ S.card := by
    have h13 := hminDeg e₀ he₀S
    have hle : ((S.erase e₀).filter (fun f => (e₀ ∩ f).Nonempty)).card ≤ (S.erase e₀).card :=
      card_le_card (filter_subset _ _)
    have her := card_erase_of_mem he₀S
    omega
  have hS_out_ne : (S \ F).Nonempty := by
    apply card_pos.mp
    have hsp := card_sdiff_add_card_inter S F
    have hinter_le : (S ∩ F).card ≤ 7 := by
      rw [← hF.2.2.1]
      exact card_le_card inter_subset_right
    omega
  obtain ⟨ℓ, hℓFS, hℓ_le9⟩ := exists_fano_triple_degree_le_9_of_outside_minDeg_13 H hn13 h3 hF hS
    hS_out_ne (fun e he => hminDeg e (mem_sdiff.mp he).1)
  have hℓ_ge13 := hminDeg ℓ (mem_inter.mp hℓFS).2
  omega

/-- Corollary of Lemma 1.1(2) + Lemma 1.2 (`no_seven_clique_in_minDeg_13_n13`): If a 3-uniform
`H` on `13` vertices contains a nonempty `δ ≥ 13` critical subgraph `S ⊆ H.edges`, then `H` is
`K_7`-free (`|C| ≤ 6` for every clique `C ⊆ H.edges`). -/
theorem no_seven_clique_in_minDeg_13_n13 (H : LinearHypergraph V)
    (hn13 : Fintype.card V = 13) (h3 : ∀ e ∈ H.edges, e.card = 3)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges) (hSne : S.Nonempty)
    (hminDeg : ∀ e ∈ S, 13 ≤ ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card)
    {C : Finset (Finset V)} (hC : C ⊆ H.edges)
    (hinter : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty) :
    C.card ≤ 6 := by
  have hle7 : C.card ≤ 7 := by
    have hm := threeUniform_clique_le_max_seven H h3 hC hinter
    rw [hn13] at hm
    omega
  by_contra hgt6
  have hC7 : C.card = 7 := by omega
  have hFano := threeUniform_seven_clique_isFanoSubplane H (by omega) h3 hC hC7 hinter
  exact fano_subplane_degree_obstruction_n13 H hn13 h3 hFano hS hSne hminDeg

end FanoEliminationN13

/-! ### 3. Theorem 3(1): Universal Odd-$n \ge 9$ Two-Stage Palette-Disjoint Obstruction -/

section TwoStageObstruction

/-- Overfullness inequality for $K_n \setminus E(K_3)$ (`Odd n`, `9 ≤ n`):
`(n - 1) * (n / 2) < n.choose 2 - 3`. -/
theorem kn_minus_k3_overfull {n : ℕ} (hodd : Odd n) (hn9 : 9 ≤ n) :
    (n - 1) * (n / 2) < n.choose 2 - 3 := by
  rcases hodd with ⟨t, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
  have hdiv : (2 * (s + 4) + 1) / 2 = s + 4 := by omega
  have hch : (2 * (s + 4) + 1).choose 2 = (s + 4) * (2 * s + 9) := by
    have h2 := two_mul_choose_two_eq_bonus_add (m := 2 * (s + 4) + 1) (by omega)
    have hsub : 2 * (s + 4) + 1 - 2 = 2 * s + 7 := by omega
    have hadd : 2 * (s + 4) + 1 = 2 * s + 9 := by omega
    have hring : (2 * s + 9) * (2 * s + 7) + (2 * s + 9) = 2 * ((s + 4) * (2 * s + 9)) := by ring
    rw [hsub, hadd, hring] at h2
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (by rw [hadd]; exact h2)
  have hsub1 : 2 * (s + 4) + 1 - 1 = 2 * s + 8 := by omega
  have hgap : (s + 4) * (2 * s + 9) = (2 * s + 8) * (s + 4) + (s + 4) := by ring
  rw [hsub1, hdiv, hch, hgap]
  omega

/-- In any 2-uniform linear hypergraph `G` (`∀ e ∈ G.edges, e.card = 2`) on `Fintype.card V = n`,
`EdgeColorable G k` forces `G.edges.card ≤ k * (Fintype.card V / 2)`. -/
theorem twoUniform_edgeColorable_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : LinearHypergraph V) (h2 : ∀ e ∈ G.edges, e.card = 2)
    {k : ℕ} (hc : EdgeColorable G k) :
    G.edges.card ≤ k * (Fintype.card V / 2) := by
  rcases hc with ⟨c, hc⟩
  have hpart := biUnion_subtypeColorClass G c
  have hdisj : ∀ j₁ ∈ (univ : Finset (Fin k)), ∀ j₂ ∈ (univ : Finset (Fin k)),
      j₁ ≠ j₂ → Disjoint (subtypeColorClass G c j₁) (subtypeColorClass G c j₂) :=
    fun _ _ _ _ hne => disjoint_subtypeColorClass_of_ne G c hne
  have hper_j : ∀ j : Fin k, (subtypeColorClass G c j).card ≤ Fintype.card V / 2 := by
    intro j
    let M := subtypeColorClass G c j
    have hsum : 2 * M.card ≤ Fintype.card V := by
      calc 2 * M.card = M.card * 2 := Nat.mul_comm _ _
        _ = ∑ _e ∈ M, 2 := by simp
        _ = ∑ e ∈ M, e.card := sum_congr rfl fun e he =>
            (h2 e (subtypeColorClass_subset G c j he)).symm
        _ ≤ Fintype.card V := sum_card_le_fintype_card (pairwiseDisjoint_subtypeColorClass hc j)
    change M.card ≤ Fintype.card V / 2
    omega
  calc G.edges.card
      = ∑ j : Fin k, (subtypeColorClass G c j).card := by rw [← hpart, card_biUnion hdisj]
    _ ≤ ∑ _j : Fin k, (Fintype.card V / 2) := sum_le_sum fun j _ => hper_j j
    _ = k * (Fintype.card V / 2) := by simp

/-- For **every odd `n ≥ 9`**, the 2-edge shadow $K_n \setminus E(K_3)$ of $\mathcal{H}_{n, 3}$
is **not** `(n - 1)`-edge-colorable (recovering Plantholt 1981 / Hoffman–Rodger 1992). -/
theorem not_edgeColorable_hnk3_twoEdgeShadow_pred {n : ℕ} (hodd : Odd n) (hn9 : 9 ≤ n) :
    ¬ EdgeColorable (Hnk n 3 (by omega) (by omega)).twoEdgeShadow (n - 1) := by
  intro hc
  let G₂ := (Hnk n 3 (by omega) (by omega)).twoEdgeShadow
  have hG₂_two : ∀ e ∈ G₂.edges, e.card = 2 := by
    intro e he
    exact (mem_filter.mp he).2
  have hG₂_card : G₂.edges.card = n.choose 2 - 3 := by
    change (Hnk n 3 (by omega) (by omega)).twoEdges.card = n.choose 2 - 3
    rw [hnk_twoEdges_of_ge_three le_rfl (by omega), card_hnkTwoEdges (by omega)]
    rfl
  have hle := twoUniform_edgeColorable_card_le G₂ hG₂_two hc
  rw [hG₂_card, Fintype.card_fin] at hle
  have hov := kn_minus_k3_overfull hodd hn9
  omega

/-- Exact chromatic index `χ'(K_n \ E(K_3)) = n` for **every odd `n ≥ 9`**. -/
theorem chiPrime_hnk3_twoEdgeShadow_eq_n {n : ℕ} (hodd : Odd n) (hn9 : 9 ≤ n) :
    chiPrime (Hnk n 3 (by omega) (by omega)).twoEdgeShadow = n := by
  apply chiPrime_eq_of_upper_and_lower
  · exact edgeColorable_restrict (filter_subset _ _)
      (edgeColorable_hnk_n (by omega) (by omega) (by omega))
  · exact not_edgeColorable_hnk3_twoEdgeShadow_pred hodd hn9
  · omega

/-- Any palette-disjoint two-stage `k`-coloring of `H` forces
`χ'(H.largeSubhypergraph) + χ'(H.twoEdgeShadow) ≤ k`. -/
theorem chiPrime_add_le_of_paletteDisjoint {V : Type*} [DecidableEq V]
    (H : LinearHypergraph V) {k : ℕ} {c : H.edges → Fin k}
    (hpd : IsPaletteDisjointTwoStageColoring H k c) :
    chiPrime H.largeSubhypergraph + chiPrime H.twoEdgeShadow ≤ k := by
  classical
  let PL := (H.edges.attach.filter (fun e => 3 ≤ e.1.card)).image c
  let P2 := (H.edges.attach.filter (fun e => e.1.card = 2)).image c
  have hdisj : Disjoint PL P2 := by
    rw [disjoint_left]
    intro col h1 h2
    rcases mem_image.mp h1 with ⟨e, he, rfl⟩
    rcases mem_image.mp h2 with ⟨f, hf, hcf⟩
    exact hpd.2 e f (mem_filter.mp he).2 (mem_filter.mp hf).2 hcf.symm
  have hPL_2_le_k : PL.card + P2.card ≤ k := by
    rw [← card_union_of_disjoint hdisj]
    calc (PL ∪ P2).card ≤ (univ : Finset (Fin k)).card := card_le_card (subset_univ _)
      _ = k := by simp
  have hcol_L : EdgeColorable H.largeSubhypergraph PL.card := by
    let ePL := PL.equivFin
    refine ⟨fun ⟨e, heL⟩ => ePL ⟨c ⟨e, (mem_filter.mp heL).1⟩, ?_⟩, ?_⟩
    · exact mem_image.mpr ⟨⟨e, (mem_filter.mp heL).1⟩,
        mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp heL).2⟩, rfl⟩
    · intro ⟨e₁, h1⟩ ⟨e₂, h2⟩ hne hinter heq
      have hce : c ⟨e₁, (mem_filter.mp h1).1⟩ = c ⟨e₂, (mem_filter.mp h2).1⟩ :=
        congrArg Subtype.val (ePL.injective heq)
      exact hpd.1 _ _ hne hinter hce
  have hcol_2 : EdgeColorable H.twoEdgeShadow P2.card := by
    let eP2 := P2.equivFin
    refine ⟨fun ⟨e, he2⟩ => eP2 ⟨c ⟨e, (mem_filter.mp he2).1⟩, ?_⟩, ?_⟩
    · exact mem_image.mpr ⟨⟨e, (mem_filter.mp he2).1⟩,
        mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp he2).2⟩, rfl⟩
    · intro ⟨e₁, h1⟩ ⟨e₂, h2⟩ hne hinter heq
      have hce : c ⟨e₁, (mem_filter.mp h1).1⟩ = c ⟨e₂, (mem_filter.mp h2).1⟩ :=
        congrArg Subtype.val (eP2.injective heq)
      exact hpd.1 _ _ hne hinter hce
  have h1 := (chiPrime_le_iff _ PL.card).mpr hcol_L
  have h2 := (chiPrime_le_iff _ P2.card).mpr hcol_2
  omega

/-- **Theorem 3(1) (`two_stage_palette_disjoint_obstruction`)**: For **every odd `n ≥ 9`**:
1. `χ'(E_{≥ 3}) + χ'(G_2) = 1 + n = n + 1 > n` on $\mathcal{H}_{n, 3}$;
2. Any palette-disjoint two-stage `k`-coloring of $\mathcal{H}_{n, 3}$ requires `n + 1 ≤ k`
   (so **no** palette-disjoint two-stage `n`-coloring exists!). -/
theorem two_stage_palette_disjoint_obstruction {n : ℕ} (hodd : Odd n) (hn9 : 9 ≤ n) :
    chiPrime (Hnk n 3 (by omega) (by omega)).largeSubhypergraph +
      chiPrime (Hnk n 3 (by omega) (by omega)).twoEdgeShadow = n + 1 ∧
    (∀ {k : ℕ} (c : (Hnk n 3 (by omega) (by omega)).edges → Fin k),
      IsPaletteDisjointTwoStageColoring (Hnk n 3 (by omega) (by omega)) k c → n + 1 ≤ k) ∧
    ¬ ∃ c : (Hnk n 3 (by omega) (by omega)).edges → Fin n,
      IsPaletteDisjointTwoStageColoring (Hnk n 3 (by omega) (by omega)) n c := by
  have hlarge_1 : chiPrime (Hnk n 3 (by omega) (by omega)).largeSubhypergraph = 1 := by
    have hedges : (Hnk n 3 (by omega) (by omega)).largeSubhypergraph.edges = {blockFinset n 3} :=
      hnk_largeEdges_of_ge_three le_rfl (by omega)
    apply chiPrime_eq_of_upper_and_lower
    · exact edgeColorable_mono (by rw [hedges, card_singleton]) (edgeColorable_card_edges _)
    · rw [Nat.sub_self, edgeColorable_zero_iff, hedges]
      exact singleton_ne_empty _
    · omega
  have htwo_n := chiPrime_hnk3_twoEdgeShadow_eq_n hodd hn9
  refine ⟨by omega, ?_, ?_⟩
  · intro k c hpd
    have hsum := chiPrime_add_le_of_paletteDisjoint _ hpd
    omega
  · rintro ⟨c, hpd⟩
    have hsum := chiPrime_add_le_of_paletteDisjoint _ hpd
    omega

/-! ### 4. Sharp $n = 7$ Contrast: `χ'(K_7 \ E(K_3)) = 6` (`1 + 6 = 7`) -/

def hnk73_blocks : List (List (Fin 7)) := [[0, 1, 2]]

theorem checkLargeBlocks_hnk73 : checkLargeBlocks hnk73_blocks = true := by decide

def hnk73_blockCols : List (Fin 7) := [6]

/-- Explicit 6-coloring (colors `0..5` inside `Fin 7`) on `K_7 \ E(K_3)`, paired with color `6`
on `{0, 1, 2}`. -/
def hnk73_mat : List (List (Fin 7)) :=
  [[0, 0, 0, 0, 2, 1, 3],
   [0, 0, 0, 1, 5, 3, 4],
   [0, 0, 0, 2, 4, 5, 0],
   [0, 1, 2, 0, 3, 4, 5],
   [2, 5, 4, 3, 0, 0, 1],
   [1, 3, 5, 4, 0, 0, 2],
   [3, 4, 0, 5, 1, 2, 0]]

/-- Raw 18-edge list of `K_7 \ E(K_3)` and its explicit 6-coloring (`Fin 6`). -/
def hnk73_twoRaw : List (List (Fin 7)) :=
  [[0, 3], [0, 4], [0, 5], [0, 6],
   [1, 3], [1, 4], [1, 5], [1, 6],
   [2, 3], [2, 4], [2, 5], [2, 6],
   [3, 4], [3, 5], [3, 6],
   [4, 5], [4, 6],
   [5, 6]]

def hnk73_twoCols : List (Fin 6) :=
  [0, 2, 1, 3,
   1, 5, 3, 4,
   2, 4, 5, 0,
   3, 4, 5,
   0, 1,
   2]

theorem checkLinearList_hnk73_twoRaw : checkLinearList hnk73_twoRaw = true := by decide

theorem checkColoringList_hnk73_two :
    checkColoringList hnk73_twoRaw hnk73_twoCols = true := by decide

/-- Sharp $n = 7$ contrast (`chiPrime_hnk73_twoEdgeShadow_eq_6`): unlike all odd `n ≥ 9`,
`K_7 \ E(K_3)` is Class 1 (`χ' = 6`), so palette-disjoint two-stage coloring succeeds (`1 + 6 = 7`)! -/
theorem chiPrime_hnk73_twoEdgeShadow_eq_6 :
    chiPrime (Hnk 7 3 (by decide) (by decide)).twoEdgeShadow = 6 := by
  let G₂ := (Hnk 7 3 (by decide) (by decide)).twoEdgeShadow
  let H_raw := mkOfList hnk73_twoRaw checkLinearList_hnk73_twoRaw
  have hH_col6 : EdgeColorable H_raw 6 :=
    edgeColorable_mkOfList_of_check hnk73_twoRaw checkLinearList_hnk73_twoRaw
      hnk73_twoCols checkColoringList_hnk73_two
  -- Show `G₂.edges = H_raw.edges` (`card = 18` and `H_raw.edges ⊆ G₂.edges`):
  have hsub : H_raw.edges ⊆ G₂.edges := by
    intro e he
    change e ∈ (hnk73_twoRaw.map List.toFinset).toFinset at he
    rw [List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨l, hl, rfl⟩
    have hchk : hnk73_twoRaw.all (fun l =>
        decide l.Nodup && decide (l.length = 2) &&
        l.any (fun v => decide (3 ≤ v.1))) = true := by decide
    have h1 := List.all_eq_true.mp hchk l hl
    simp only [Bool.and_eq_true] at h1
    have hnd : l.Nodup := of_decide_eq_true h1.1.1
    have hlen2 : l.length = 2 := of_decide_eq_true h1.1.2
    rcases List.any_eq_true.mp h1.2 with ⟨v, hvl, hv3⟩
    have hv_ge3 : 3 ≤ v.1 := of_decide_eq_true hv3
    have hcard2 : l.toFinset.card = 2 := by rw [l.toFinset_card_of_nodup hnd, hlen2]
    change l.toFinset ∈ (Hnk 7 3 (by decide) (by decide)).twoEdges
    rw [hnk_twoEdges_of_ge_three (by decide) (by decide), hnkTwoEdges, mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, hcard2⟩, fun hsubB => ?_⟩
    have hvB : v ∈ blockFinset 7 3 := hsubB (List.mem_toFinset.mpr hvl)
    rw [blockFinset, mem_filter] at hvB
    omega
  have hG₂_card : G₂.edges.card = 18 := by
    change (Hnk 7 3 (by decide) (by decide)).twoEdges.card = 18
    rw [hnk_twoEdges_of_ge_three (by decide) (by decide), card_hnkTwoEdges (by decide)]
    decide
  have hH_card : H_raw.edges.card = 18 :=
    mkOfList_card_edges hnk73_twoRaw checkLinearList_hnk73_twoRaw
  have hedges_eq : H_raw.edges = G₂.edges :=
    eq_of_subset_of_card_le hsub (by omega)
  have hG₂_col6 : EdgeColorable G₂ 6 := by
    rcases hH_col6 with ⟨c, hc⟩
    exact ⟨fun ⟨e, he⟩ => c ⟨e, hedges_eq.symm ▸ he⟩,
      fun ⟨e₁, h1⟩ ⟨e₂, h2⟩ hne hinter => hc ⟨e₁, hedges_eq.symm ▸ h1⟩ ⟨e₂, hedges_eq.symm ▸ h2⟩ hne hinter⟩
  -- Lower bound `¬ EdgeColorable G₂ 5` (`18 > 5 * (7 / 2) = 15`):
  have hnot5 : ¬ EdgeColorable G₂ 5 := by
    intro hc5
    have h2 : ∀ e ∈ G₂.edges, e.card = 2 := fun e he => (mem_filter.mp he).2
    have hle := twoUniform_edgeColorable_card_le G₂ h2 hc5
    rw [hG₂_card, Fintype.card_fin] at hle
    omega
  exact chiPrime_eq_of_upper_and_lower hG₂_col6 hnot5 (by omega)

end TwoStageObstruction

end ErdosFaberLovasz
