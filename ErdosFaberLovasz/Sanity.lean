/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosFaberLovasz.FiniteBarriers

import Mathlib.Tactic

/-!
# Sanity Calibration and Non-Vacuity Witnesses for `ErdosFaberLovasz`

Provides:
1. Affirmative and negative named calibration theorems exercising every definition and structure
   in `Defs.lean` / `Challenge.lean`.
2. Canonical `∃ ..., True` non-vacuity witness theorems matching every compared theorem in
   `Challenge.lean` with positive binder count.

Generated and checked by AI systems.
-/

@[expose] public section

namespace ErdosFaberLovasz

open Finset

section SanityHelpers

def emptyH (n : ℕ) : LinearHypergraph (Fin n) where
  edges := ∅
  rank_ge_two _ h := (notMem_empty _ h).elim
  linear _ h := (notMem_empty _ h).elim

def singleEdgeH {n : ℕ} (e : Finset (Fin n)) (he : 2 ≤ e.card) : LinearHypergraph (Fin n) where
  edges := {e}
  rank_ge_two f hf := by rw [mem_singleton.mp hf]; exact he
  linear f hf g hg hne := by
    rw [mem_singleton.mp hf, mem_singleton.mp hg] at hne
    exact (hne rfl).elim

def k3H : LinearHypergraph (Fin 3) where
  edges := {{0, 1}, {0, 2}, {1, 2}}
  rank_ge_two e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide
  linear e he f hf hne := by
    simp only [mem_insert, mem_singleton] at he hf
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide

def k4H : LinearHypergraph (Fin 4) where
  edges := {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}
  rank_ge_two e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  linear e he f hf hne := by
    let raw : List (List (Fin 4)) :=
      [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]
    have hchk : checkLinearList raw = true := by decide
    have heq : (raw.map List.toFinset).toFinset =
        ({{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) := by decide
    exact (mkOfList raw hchk).linear e (by change e ∈ (raw.map List.toFinset).toFinset; rwa [heq])
      f (by change f ∈ (raw.map List.toFinset).toFinset; rwa [heq]) hne

def disj3H6 : LinearHypergraph (Fin 6) where
  edges := {{0, 1}, {2, 3}, {4, 5}}
  rank_ge_two e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide
  linear e he f hf hne := by
    simp only [mem_insert, mem_singleton] at he hf
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide

def fanoLines7 : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}}

def fanoH7 : LinearHypergraph (Fin 7) where
  edges := fanoLines7
  rank_ge_two e he := by
    have heq : (fanoRaw.map List.toFinset).toFinset = fanoLines7 := by decide
    exact fanoHypergraph.rank_ge_two e (by change e ∈ (fanoRaw.map List.toFinset).toFinset; rwa [heq])
  linear e he f hf hne := by
    have heq : (fanoRaw.map List.toFinset).toFinset = fanoLines7 := by decide
    exact fanoHypergraph.linear e (by change e ∈ (fanoRaw.map List.toFinset).toFinset; rwa [heq])
      f (by change f ∈ (fanoRaw.map List.toFinset).toFinset; rwa [heq]) hne

def fanoU13 : Finset (Fin 13) := {0, 1, 2, 3, 4, 5, 6}

def fanoLines13 : Finset (Finset (Fin 13)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}}

def fanoH13 : LinearHypergraph (Fin 13) where
  edges := fanoLines13
  rank_ge_two e he := by
    let raw : List (List (Fin 13)) :=
      [[0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2]]
    have hchk : checkLinearList raw = true := by decide
    have heq : (raw.map List.toFinset).toFinset = fanoLines13 := by decide
    exact (mkOfList raw hchk).rank_ge_two e (by change e ∈ (raw.map List.toFinset).toFinset; rwa [heq])
  linear e he f hf hne := by
    let raw : List (List (Fin 13)) :=
      [[0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2]]
    have hchk : checkLinearList raw = true := by decide
    have heq : (raw.map List.toFinset).toFinset = fanoLines13 := by decide
    exact (mkOfList raw hchk).linear e (by change e ∈ (raw.map List.toFinset).toFinset; rwa [heq])
      f (by change f ∈ (raw.map List.toFinset).toFinset; rwa [heq]) hne

theorem k3H_not_edgeColorable_2 : ¬ EdgeColorable k3H 2 := by
  rintro ⟨c, hc⟩
  let e0 : k3H.edges := ⟨{0, 1}, by decide⟩
  let e1 : k3H.edges := ⟨{0, 2}, by decide⟩
  let e2 : k3H.edges := ⟨{1, 2}, by decide⟩
  have h01 : (c e0).val ≠ (c e1).val := fun h => hc e0 e1 (by decide) (by decide) (Fin.ext h)
  have h02 : (c e0).val ≠ (c e2).val := fun h => hc e0 e2 (by decide) (by decide) (Fin.ext h)
  have h12 : (c e1).val ≠ (c e2).val := fun h => hc e1 e2 (by decide) (by decide) (Fin.ext h)
  have := (c e0).isLt
  have := (c e1).isLt
  have := (c e2).isLt
  omega

theorem k3H_edgeColorable_3 : EdgeColorable k3H 3 := by
  have hc : k3H.edges.card ≤ 3 := by decide
  exact edgeColorable_mono hc (edgeColorable_card_edges k3H)

end SanityHelpers

/-! ### 1. Affirmative and Negative Calibration Tests for All 34 `Defs.lean` Declarations -/

section DefCalibration

-- 1. LinearHypergraph
theorem sanity_LinearHypergraph_pos : ∃ H : LinearHypergraph (Fin 3), H.edges = ∅ :=
  ⟨emptyH 3, rfl⟩

theorem sanity_LinearHypergraph_neg : ¬ ∀ H : LinearHypergraph (Fin 3), H.edges = ∅ := by
  intro hall
  have h := hall k3H
  have hne : k3H.edges ≠ ∅ := by decide
  exact hne h

-- 2. LinearHypergraph.restrict
theorem sanity_restrict_pos :
    (LinearHypergraph.restrict k3H {{0, 1}} (by decide)).edges = {{0, 1}} := rfl

theorem sanity_restrict_neg :
    (LinearHypergraph.restrict k3H ∅ (empty_subset _)).edges ≠ k3H.edges := by decide

-- 3. LinearHypergraph.largeEdges
theorem sanity_largeEdges_pos :
    LinearHypergraph.largeEdges (Hnk 3 3 (by decide) (by decide)) = {{0, 1, 2}} := by decide

theorem sanity_largeEdges_neg :
    LinearHypergraph.largeEdges k3H ≠ k3H.edges := by decide

-- 4. LinearHypergraph.oddLargeEdges
theorem sanity_oddLargeEdges_pos :
    LinearHypergraph.oddLargeEdges (Hnk 3 3 (by decide) (by decide)) = {{0, 1, 2}} := by decide

theorem sanity_oddLargeEdges_neg :
    LinearHypergraph.oddLargeEdges (Hnk 4 4 (by decide) (by decide)) ≠ {{0, 1, 2, 3}} := by decide

-- 5. LinearHypergraph.twoEdges
theorem sanity_twoEdges_pos :
    LinearHypergraph.twoEdges k3H = {{0, 1}, {0, 2}, {1, 2}} := by decide

theorem sanity_twoEdges_neg :
    LinearHypergraph.twoEdges (Hnk 3 3 (by decide) (by decide)) ≠
      (Hnk 3 3 (by decide) (by decide)).edges := by decide

-- 6. LinearHypergraph.twoEdgeShadow
theorem sanity_twoEdgeShadow_pos :
    (LinearHypergraph.twoEdgeShadow k3H).edges = {{0, 1}, {0, 2}, {1, 2}} := by decide

theorem sanity_twoEdgeShadow_neg :
    (LinearHypergraph.twoEdgeShadow (Hnk 3 3 (by decide) (by decide))).edges ≠
      (Hnk 3 3 (by decide) (by decide)).edges := by decide

-- 7. LinearHypergraph.largeSubhypergraph
theorem sanity_largeSubhypergraph_pos :
    (LinearHypergraph.largeSubhypergraph (Hnk 3 3 (by decide) (by decide))).edges = {{0, 1, 2}} := by
  decide

theorem sanity_largeSubhypergraph_neg :
    (LinearHypergraph.largeSubhypergraph k3H).edges ≠ k3H.edges := by decide

-- 8. LinearHypergraph.lineDegree
theorem sanity_lineDegree_pos : LinearHypergraph.lineDegree k3H {0, 1} = 2 := by decide

theorem sanity_lineDegree_neg : LinearHypergraph.lineDegree k3H {0, 1} ≠ 0 := by decide

-- 9. LinearHypergraph.IsPairCovering
theorem sanity_IsPairCovering_pos : LinearHypergraph.IsPairCovering k3H := by
  change ∀ u v : Fin 3, u ≠ v → ∃ e ∈ k3H.edges, u ∈ e ∧ v ∈ e
  decide

theorem sanity_IsPairCovering_neg : ¬ LinearHypergraph.IsPairCovering (emptyH 3) := by
  intro h
  rcases h 0 1 (by decide) with ⟨e, he, _⟩
  exact notMem_empty e he

-- 10. uncoveredPairs
theorem sanity_uncoveredPairs_pos :
    uncoveredPairs (∅ : Finset (Finset (Fin 3))) = {{0, 1}, {0, 2}, {1, 2}} := by decide

theorem sanity_uncoveredPairs_neg :
    uncoveredPairs ({{0, 1, 2}} : Finset (Finset (Fin 3))) ≠ {{0, 1}, {0, 2}, {1, 2}} := by
  decide

-- 11. IsSubtypeEdgeColoring
theorem sanity_IsSubtypeEdgeColoring_pos :
    IsSubtypeEdgeColoring (emptyH 3) 0 (fun e => (notMem_empty _ e.2).elim) :=
  fun e => (notMem_empty _ e.2).elim

theorem sanity_IsSubtypeEdgeColoring_neg :
    ¬ IsSubtypeEdgeColoring k3H 1 (fun _ => 0) := by
  intro hc
  exact hc ⟨{0, 1}, by decide⟩ ⟨{0, 2}, by decide⟩ (by decide) (by decide) rfl

-- 12. EdgeColorable
theorem sanity_EdgeColorable_pos : EdgeColorable k3H 3 := k3H_edgeColorable_3

theorem sanity_EdgeColorable_neg : ¬ EdgeColorable k3H 2 := k3H_not_edgeColorable_2

-- 13. chiPrime
theorem sanity_chiPrime_pos : chiPrime k3H = 3 :=
  chiPrime_eq_of_upper_and_lower k3H_edgeColorable_3 k3H_not_edgeColorable_2 (by omega)

theorem sanity_chiPrime_neg : chiPrime k3H ≠ 2 := by
  rw [sanity_chiPrime_pos]; decide

-- 14. IsListEdgeColoring
theorem sanity_IsListEdgeColoring_pos :
    IsListEdgeColoring (emptyH 3) (fun _ => (∅ : Finset ℕ)) (fun e => (notMem_empty _ e.2).elim) :=
  ⟨fun e => (notMem_empty _ e.2).elim, fun e => (notMem_empty _ e.2).elim⟩

theorem sanity_IsListEdgeColoring_neg :
    ¬ IsListEdgeColoring k3H (fun _ => {0}) (fun _ => 0) := by
  intro hc
  exact hc.2 ⟨{0, 1}, by decide⟩ ⟨{0, 2}, by decide⟩ (by decide) (by decide) rfl

-- 15. ListEdgeColorable
theorem sanity_ListEdgeColorable_pos : ListEdgeColorable (emptyH 3) 0 :=
  fun _ _ => ⟨fun e => (notMem_empty _ e.2).elim,
    fun e => (notMem_empty _ e.2).elim, fun e => (notMem_empty _ e.2).elim⟩

theorem sanity_ListEdgeColorable_neg : ¬ ListEdgeColorable k3H 2 := by
  intro h
  exact k3H_not_edgeColorable_2 h.edgeColorable

-- 16. IsFanoSubplane
theorem sanity_IsFanoSubplane_pos : IsFanoSubplane fanoH7 univ fanoLines7 := by
  refine ⟨by decide, Subset.refl _, by decide, ?_⟩
  intro e he
  simp only [fanoLines7, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem sanity_IsFanoSubplane_neg : ¬ IsFanoSubplane fanoH7 univ ∅ := by
  intro h; have := h.2.2.1; simp at this

-- 17. IsPaletteDisjointTwoStageColoring
theorem sanity_IsPaletteDisjointTwoStageColoring_pos :
    IsPaletteDisjointTwoStageColoring (emptyH 3) 0 (fun e => (notMem_empty _ e.2).elim) :=
  ⟨fun e => (notMem_empty _ e.2).elim, fun e => (notMem_empty _ e.2).elim⟩

theorem sanity_IsPaletteDisjointTwoStageColoring_neg :
    ¬ IsPaletteDisjointTwoStageColoring (Hnk 4 3 (by decide) (by decide)) 1 (fun _ => 0) := by
  intro h
  have h1 : ({0, 1, 2} : Finset (Fin 4)) ∈ (Hnk 4 3 (by decide) (by decide)).edges := by decide
  have h2 : ({0, 3} : Finset (Fin 4)) ∈ (Hnk 4 3 (by decide) (by decide)).edges := by decide
  exact h.2 ⟨{0, 1, 2}, h1⟩ ⟨{0, 3}, h2⟩
    (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 4)).card)
    (by decide : ({0, 3} : Finset (Fin 4)).card = 2) rfl

-- 18. blockFinset
theorem sanity_blockFinset_pos : blockFinset 4 2 = {0, 1} := by decide

theorem sanity_blockFinset_neg : blockFinset 4 2 ≠ {0, 1, 2} := by decide

-- 19. hnkTwoEdges
theorem sanity_hnkTwoEdges_pos : hnkTwoEdges 3 2 = {{0, 2}, {1, 2}} := by decide

theorem sanity_hnkTwoEdges_neg : hnkTwoEdges 3 2 ≠ {{0, 1}, {0, 2}, {1, 2}} := by decide

-- 20. IsHnk
theorem sanity_IsHnk_pos : IsHnk 3 2 (Hnk 3 2 (by decide) (by decide)) := rfl

theorem sanity_IsHnk_neg : ¬ IsHnk 3 2 (emptyH 3) := by
  intro h
  have hne : (∅ : Finset (Finset (Fin 3))) ≠ insert (blockFinset 3 2) (hnkTwoEdges 3 2) := by
    decide
  exact hne h

-- 21. hnkChiPrimeFormula
theorem sanity_hnkChiPrimeFormula_pos : hnkChiPrimeFormula 5 3 = 4 := by decide

theorem sanity_hnkChiPrimeFormula_neg : hnkChiPrimeFormula 5 3 ≠ 5 := by decide

-- 22. disjoint4BlockEdges
theorem sanity_disjoint4BlockEdges_pos : disjoint4BlockEdges 1 4 = {{0, 1, 2, 3}} := by decide

theorem sanity_disjoint4BlockEdges_neg : disjoint4BlockEdges 1 4 ≠ ∅ := by decide

-- 23. IsDisjoint4BlocksSpace
theorem sanity_IsDisjoint4BlocksSpace_pos :
    IsDisjoint4BlocksSpace 1 4 (Hnk 4 4 (by decide) (by decide)) := by
  change insert (blockFinset 4 4) (hnkTwoEdges 4 4) =
    disjoint4BlockEdges 1 4 ∪ uncoveredPairs (disjoint4BlockEdges 1 4)
  have hL : insert (blockFinset 4 4) (hnkTwoEdges 4 4) =
      ({{0, 1, 2, 3}} : Finset (Finset (Fin 4))) := by decide
  have hD : disjoint4BlockEdges 1 4 = ({{0, 1, 2, 3}} : Finset (Finset (Fin 4))) := by decide
  have hU : uncoveredPairs ({{0, 1, 2, 3}} : Finset (Finset (Fin 4))) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_uncoveredPairs] at hp
    exact hp.2 {0, 1, 2, 3} (mem_singleton_self _)
      (fun x _ => (by decide : ∀ y : Fin 4, y ∈ ({0, 1, 2, 3} : Finset (Fin 4))) x)
  rw [hL, hD, hU, union_empty]

theorem sanity_IsDisjoint4BlocksSpace_neg : ¬ IsDisjoint4BlocksSpace 1 4 (emptyH 4) := by
  intro h
  have hmem : ({0, 1, 2, 3} : Finset (Fin 4)) ∈
      disjoint4BlockEdges 1 4 ∪ uncoveredPairs (disjoint4BlockEdges 1 4) := by
    apply mem_union_left; decide
  rw [← h] at hmem
  exact notMem_empty _ hmem

-- 24. h19_4cap4BlockEdges
theorem sanity_h19_4cap4BlockEdges_pos : h19_4cap4BlockEdges.card = 2 := by decide

theorem sanity_h19_4cap4BlockEdges_neg : h19_4cap4BlockEdges ≠ ∅ := by decide

-- 25. IsH19_4cap4
theorem sanity_IsH19_4cap4_pos : IsH19_4cap4 H19_4cap4 := by
  have hblk : (H19_4cap4_blocks.map List.toFinset).toFinset = h19_4cap4BlockEdges := by decide
  change (H19_4cap4_blocks.map List.toFinset).toFinset ∪
      uncoveredPairs (H19_4cap4_blocks.map List.toFinset).toFinset =
    h19_4cap4BlockEdges ∪ uncoveredPairs h19_4cap4BlockEdges
  rw [hblk]

theorem sanity_IsH19_4cap4_neg : ¬ IsH19_4cap4 (emptyH 19) := by
  intro h
  have hmem : ({0, 1, 2, 3} : Finset (Fin 19)) ∈
      h19_4cap4BlockEdges ∪ uncoveredPairs h19_4cap4BlockEdges := by
    apply mem_union_left; decide
  rw [← h] at hmem
  exact notMem_empty _ hmem

-- 26. ag23Blocks
theorem sanity_ag23Blocks_pos : ag23Blocks.card = 12 := by decide

theorem sanity_ag23Blocks_neg : ag23Blocks ≠ ∅ := by decide

-- 27. ag23Color
theorem sanity_ag23Color_pos : ag23Color {0, 1, 2} = 0 := by decide

theorem sanity_ag23Color_neg : ag23Color {0, 3, 6} ≠ 0 := by decide

-- 28. IsH13AG
theorem sanity_IsH13AG_pos : IsH13AG H13_AG := H13_AG_isH13AG

theorem sanity_IsH13AG_neg : ¬ IsH13AG (emptyH 13) := by
  intro h
  have hmem : ({0, 1, 2} : Finset (Fin 13)) ∈ ag23Blocks ∪ uncoveredPairs ag23Blocks := by
    apply mem_union_left; decide
  rw [← h] at hmem
  exact notMem_empty _ hmem

-- 29. ag23AvailColors
theorem sanity_ag23AvailColors_pos : (ag23AvailColors {0, 9}).card = 9 :=
  (H13_AG_cross_lineDegree_and_avail (u := 0) (w := 9) (by decide) (by decide)).2

theorem sanity_ag23AvailColors_neg : ag23AvailColors {0, 9} ≠ univ := by
  intro h
  have hc := congrArg Finset.card h
  rw [sanity_ag23AvailColors_pos, card_univ, Fintype.card_fin] at hc
  omega

-- 30. fournier10Block
theorem sanity_fournier10Block_pos : fournier10Block 0 = {0, 1, 2} := by decide

theorem sanity_fournier10Block_neg : fournier10Block 0 ≠ {0, 3, 4} := by decide

-- 31. fournier10Blocks
theorem sanity_fournier10Blocks_pos : fournier10Blocks.card = 3 := by decide

theorem sanity_fournier10Blocks_neg : fournier10Blocks ≠ ∅ := by decide

-- 32. fournier10Aug
theorem sanity_fournier10Aug_pos : (fournier10Aug 0).card = 3 := by decide

theorem sanity_fournier10Aug_neg : fournier10Aug 0 ≠ fournier10Aug 1 := by decide

-- 33. IsFournier10Space
theorem sanity_IsFournier10Space_pos : IsFournier10Space H10_Fournier := H10_Fournier_isSpace

theorem sanity_IsFournier10Space_neg : ¬ IsFournier10Space (emptyH 10) := by
  intro h
  have hmem : ({0, 1, 2} : Finset (Fin 10)) ∈
      fournier10Blocks ∪ uncoveredPairs fournier10Blocks := by
    apply mem_union_left; decide
  rw [← h] at hmem
  exact notMem_empty _ hmem

-- 34. fournier10ResEdges
theorem sanity_fournier10ResEdges_pos : (fournier10ResEdges H10_Fournier).card = 27 := by
  rw [H10_Fournier_resEdges_eq]; decide

theorem sanity_fournier10ResEdges_neg :
    fournier10ResEdges H10_Fournier ≠ H10_Fournier.twoEdges := by
  intro h
  have hc := congrArg Finset.card h
  rw [sanity_fournier10ResEdges_pos, H10_Fournier_twoEdges_eq] at hc
  have h36 : fournier10TwoEdgesLit.card = 36 := by decide
  omega

end DefCalibration

/-! ### 2. Canonical `∃ ..., True` Non-Vacuity Witnesses for All 16 Parameterized Theorems -/

section NonVacuityWitnesses

theorem nonvac_minRankR_colorable_le :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (H : LinearHypergraph V)
      (r n : ℕ) (_ : 3 ≤ r) (_ : Fintype.card V = n) (_ : 1 ≤ n)
      (_ : n ≤ r * r + r - 2) (_ : ∀ e ∈ H.edges, r ≤ e.card), True :=
  ⟨Fin 3, inferInstance, inferInstance, singleEdgeH {0, 1, 2} (by decide),
    3, 3, by decide, Fintype.card_fin 3, by decide, by decide,
    fun e he => by rw [mem_singleton.mp he]; decide, trivial⟩

theorem nonvac_minRankR_listEdgeColorable_of_ne_sq :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (H : LinearHypergraph V)
      (r n : ℕ) (_ : 3 ≤ r) (_ : Fintype.card V = n) (_ : 1 ≤ n)
      (_ : n ≤ r * r + r - 2) (_ : n ≠ r * r) (_ : ∀ e ∈ H.edges, r ≤ e.card)
      (L : Finset V → Finset ℕ) (_ : ∀ e ∈ H.edges, n ≤ (L e).card), True :=
  ⟨Fin 3, inferInstance, inferInstance, singleEdgeH {0, 1, 2} (by decide),
    3, 3, by decide, Fintype.card_fin 3, by decide, by decide, by decide,
    fun e he => by rw [mem_singleton.mp he]; decide,
    fun _ => ({0, 1, 2} : Finset ℕ),
    fun _ _ => (by decide : 3 ≤ ({0, 1, 2} : Finset ℕ).card), trivial⟩

theorem nonvac_minRankFour_colorable_le_18 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : LinearHypergraph V)
      (n : ℕ) (_ : Fintype.card V = n) (_ : 1 ≤ n) (_ : n ≤ 18)
      (_ : ∀ e ∈ H.edges, 4 ≤ e.card), True :=
  ⟨Fin 4, inferInstance, inferInstance, singleEdgeH {0, 1, 2, 3} (by decide),
    4, Fintype.card_fin 4, by decide, by decide,
    fun e he => by rw [mem_singleton.mp he]; decide, trivial⟩

theorem nonvac_threeUniform_colorable_le_10 :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (H : LinearHypergraph V)
      (n : ℕ) (_ : Fintype.card V = n) (_ : 1 ≤ n) (_ : n ≤ 10)
      (_ : ∀ e ∈ H.edges, e.card = 3), True :=
  ⟨Fin 3, inferInstance, inferInstance, singleEdgeH {0, 1, 2} (by decide),
    3, Fintype.card_fin 3, by decide, by decide,
    fun e he => by rw [mem_singleton.mp he]; decide, trivial⟩

theorem nonvac_threeUniform_colorable_11_to_14 :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (H : LinearHypergraph V)
      (n : ℕ) (_ : Fintype.card V = n) (_ : 11 ≤ n) (_ : n ≤ 14)
      (_ : ∀ e ∈ H.edges, e.card = 3), True :=
  ⟨Fin 11, inferInstance, inferInstance, singleEdgeH {0, 1, 2} (by decide),
    11, Fintype.card_fin 11, by decide, by decide,
    fun e he => by rw [mem_singleton.mp he]; decide, trivial⟩

theorem nonvac_threeUniform_colorable_le_14 :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (H : LinearHypergraph V)
      (n : ℕ) (_ : Fintype.card V = n) (_ : 1 ≤ n) (_ : n ≤ 14)
      (_ : ∀ e ∈ H.edges, e.card = 3), True :=
  ⟨Fin 11, inferInstance, inferInstance, singleEdgeH {0, 1, 2} (by decide),
    11, Fintype.card_fin 11, by decide, by decide,
    fun e he => by rw [mem_singleton.mp he]; decide, trivial⟩

theorem nonvac_chiPrime_Hnk_spec :
    ∃ (n k : ℕ) (_ : 3 ≤ n) (_ : 2 ≤ k) (_ : k ≤ n), True :=
  ⟨5, 3, by decide, by decide, by decide, trivial⟩

theorem nonvac_chiPrime_Hnk_odd_boundary_jump_three_spec :
    ∃ (k : ℕ) (_ : Odd k) (_ : 3 ≤ k), True :=
  ⟨3, ⟨1, rfl⟩, by decide, trivial⟩

theorem nonvac_odd_block_extremality_bound :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (H : LinearHypergraph V)
      (_ : H.IsPairCovering) (n : ℕ) (_ : Fintype.card V = n)
      (_ : Odd n) (_ : 3 ≤ n)
      (_ : (∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.oddLargeEdges.card + 2 ≤ n), True :=
  ⟨Fin 3, inferInstance, inferInstance, k3H, sanity_IsPairCovering_pos, 3, Fintype.card_fin 3,
    ⟨1, rfl⟩, by decide, by decide, trivial⟩

theorem nonvac_disjoint4BlocksSpace_arbitrary_margin_spec :
    ∃ (m : ℕ) (_ : 2 ≤ m), True :=
  ⟨2, by decide, trivial⟩

theorem nonvac_two_stage_palette_disjoint_obstruction_general_spec :
    ∃ (n k : ℕ) (_ : Odd n) (_ : 3 ≤ k) (_ : k * (k - 1) + 2 ≤ n), True :=
  ⟨9, 3, ⟨4, rfl⟩, by decide, by decide, trivial⟩

theorem nonvac_intersecting_edges_lt_sq_of_gt_rank :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (H : LinearHypergraph V)
      (r : ℕ) (_ : 3 ≤ r) (_ : Fintype.card V = r * r)
      (e : Finset V) (_ : e ∈ H.edges) (_ : r + 1 ≤ e.card)
      (S : Finset (Finset V)) (_ : S ⊆ H.edges.erase e)
      (_ : ∀ f ∈ S, r ≤ f.card), True :=
  ⟨Fin 9, inferInstance, inferInstance, singleEdgeH {0, 1, 2, 3} (by decide),
    3, by decide, Fintype.card_fin 9,
    {0, 1, 2, 3}, mem_singleton_self _, by decide,
    ∅, empty_subset _, fun _ h => (notMem_empty _ h).elim, trivial⟩

theorem nonvac_affinePlane_chiPrime :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (H : LinearHypergraph V)
      (r : ℕ) (_ : 2 ≤ r) (_ : Fintype.card V = r * r)
      (_ : H.IsPairCovering) (_ : ∀ e ∈ H.edges, e.card = r), True :=
  ⟨Fin 4, inferInstance, inferInstance, k4H, 2, by decide, Fintype.card_fin 4,
    (by decide : ∀ u v : Fin 4, u ≠ v → ∃ e ∈ k4H.edges, u ∈ e ∧ v ∈ e),
    fun e he => by
      change e ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) at he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
    trivial⟩

theorem nonvac_fano_sum_lineDegree_le :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (H : LinearHypergraph V)
      (_ : ∀ e ∈ H.edges, e.card = 3)
      (U : Finset V) (F : Finset (Finset V)) (_ : IsFanoSubplane H U F), True :=
  ⟨Fin 7, inferInstance, inferInstance, fanoH7,
    fun e he => (sanity_IsFanoSubplane_pos.2.2.2 e he).2,
    univ, fanoLines7, sanity_IsFanoSubplane_pos, trivial⟩

theorem nonvac_fano_subplane_degree_obstruction_n13 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : LinearHypergraph V)
      (_ : Fintype.card V = 13) (_ : ∀ e ∈ H.edges, e.card = 3)
      (U : Finset V) (F : Finset (Finset V)) (_ : IsFanoSubplane H U F)
      (S : Finset (Finset V)) (_ : S ⊆ H.edges) (_ : S.Nonempty), True := by
  have hprops : ∀ e ∈ fanoLines13, e ⊆ fanoU13 ∧ e.card = 3 := by
    intro e he
    simp only [fanoLines13, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨Fin 13, inferInstance, inferInstance, fanoH13, Fintype.card_fin 13,
    fun e he => (hprops e he).2,
    fanoU13, fanoLines13, ⟨by decide, Subset.refl _, by decide, hprops⟩,
    fanoLines13, Subset.refl _, ⟨{0, 1, 3}, by decide⟩, trivial⟩

theorem nonvac_no_critical_hypergraph_on_succ :
    ∃ (V : Type) (_ : DecidableEq V) (H : LinearHypergraph V)
      (S : Finset (Finset V)) (hS : S ⊆ H.edges) (t : ℕ) (_ : 1 ≤ t) (_ : S.card = t + 1)
      (_ : ∀ e ∈ S, EdgeColorable (H.restrict (S.erase e) (Subset.trans (erase_subset e S) hS)) (t - 1)),
      True := by
  refine ⟨Fin 6, inferInstance, disj3H6, disj3H6.edges, Subset.refl _, 2, by decide, by decide, ?_, trivial⟩
  intro e _
  refine ⟨fun _ => ⟨0, by decide⟩, fun a b hne hinter => ?_⟩
  exfalso
  have ha := (mem_erase.mp a.2).2
  have hb := (mem_erase.mp b.2).2
  have hdisj : ∀ x ∈ disj3H6.edges, ∀ y ∈ disj3H6.edges, x ≠ y → (x ∩ y) = ∅ := by
    intro x hx y hy hxy
    change x ∈ ({{0, 1}, {2, 3}, {4, 5}} : Finset (Finset (Fin 6))) at hx
    change y ∈ ({{0, 1}, {2, 3}, {4, 5}} : Finset (Finset (Fin 6))) at hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | decide
  rw [hdisj a.1 ha b.1 hb hne] at hinter
  rcases hinter with ⟨v, hv⟩
  exact notMem_empty v hv

end NonVacuityWitnesses

end ErdosFaberLovasz
