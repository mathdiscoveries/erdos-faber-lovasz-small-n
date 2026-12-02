/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosFaberLovasz.ThreeUniform11to14

import Mathlib.Tactic

/-!
# Finite Two-Stage Barriers (`H_{13, AG}` and `n = 10` Fournier Core) and Pure-Spec Wrappers

Formalizes Proposition 11 unconditionally in pure-kernel Lean 4 (zero `sorry`, zero `native_decide`,
zero external scripts):
- **Proposition 11(a) (`h13_ag_two_stage_barrier`)**: The 54-edge linear space `H_{13, AG}` on
  `Fin 13` (formed by `AG(2, 3)` on `{0..8}` plus `36` cross-edges and `6` outside edges) has list
  deficits `d_{G_2}(e) + 1 - |L(e)| = 6` on all `36` cross-edges (`d = 14, |L| = 9`) and `10` on
  all `6` outside edges (`d = 22, |L| = 13`) after the 4-parallel-class coloring of `AG(2, 3)`,
  while admitting an explicit global `13`-edge-coloring.
- **Proposition 11(b) (`fournier10_cyclic_core_barrier`)**: The 39-edge linear space on `Fin 10`
  with 3 pairwise-intersecting triples admits three pairwise edge-disjoint maximal 2-edge
  augmentations covering `9` of `10` vertices each, leaving a `27`-edge residual graph of maximum
  degree `7` whose maximum-degree vertices `{7, 8, 9}` induce a `K_3` 3-cycle.
- **Pure-spec comparator wrappers** (`chiPrime_Hnk_spec`, `chiPrime_Hnk_odd_boundary_jump_three_spec`,
  `disjoint4BlocksSpace_arbitrary_margin_spec`, `two_stage_palette_disjoint_obstruction_general_spec`,
  `chiPrime_H19_4cap4_spec`, `chiPrime_H19_4disj4_spec`) exposing every theorem using only the
  tactic-free definitions of `Defs.lean` / `Challenge.lean`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace ErdosFaberLovasz

open Finset

/-! ### 1. Proposition 11(a): The `H_{13, AG}` Two-Stage List-Deficit Barrier -/

section H13AGBarrier

def ag23BlocksList : List (List (Fin 13)) :=
  [[0, 1, 2], [3, 4, 5], [6, 7, 8],
   [0, 3, 6], [1, 4, 7], [2, 5, 8],
   [0, 4, 8], [1, 5, 6], [2, 3, 7],
   [0, 5, 7], [1, 3, 8], [2, 4, 6]]

theorem checkLargeBlocks_H13_AG : checkLargeBlocks ag23BlocksList = true := by decide

def H13_AG : LinearHypergraph (Fin 13) :=
  spaceOfLargeBlocks ag23BlocksList checkLargeBlocks_H13_AG

theorem ag23BlocksList_toFinset_eq :
    (ag23BlocksList.map List.toFinset).toFinset = ag23Blocks := by decide

theorem H13_AG_isH13AG : IsH13AG H13_AG := by
  change (ag23BlocksList.map List.toFinset).toFinset ∪
      uncoveredPairs (ag23BlocksList.map List.toFinset).toFinset =
    ag23Blocks ∪ uncoveredPairs ag23Blocks
  rw [ag23BlocksList_toFinset_eq]

def ag23Low : Finset (Fin 13) := univ.filter (fun u : Fin 13 => u.val < 9)
def ag23High : Finset (Fin 13) := univ.filter (fun w : Fin 13 => 9 ≤ w.val)
def ag23CrossPairs : Finset (Finset (Fin 13)) :=
  (ag23Low ×ˢ ag23High).image (fun p => ({p.1, p.2} : Finset (Fin 13)))
def ag23OutPairs : Finset (Finset (Fin 13)) :=
  {{9, 10}, {9, 11}, {9, 12}, {10, 11}, {10, 12}, {11, 12}}

theorem ag23_covers_below9 :
    ∀ u v : Fin 13, u ≠ v → u.val < 9 → v.val < 9 →
      ∃ t ∈ ag23Blocks, u ∈ t ∧ v ∈ t := by decide

theorem ag23_all_below9 : ∀ t ∈ ag23Blocks, ∀ x ∈ t, x.val < 9 := by
  intro t ht x hx
  rw [← ag23BlocksList_toFinset_eq, List.mem_toFinset, List.mem_map] at ht
  rcases ht with ⟨l, hl, rfl⟩
  rw [List.mem_toFinset] at hx
  have hCheck : ag23BlocksList.all (fun b => b.all (fun y => decide (y.val < 9))) = true := by
    decide
  simp only [List.all_eq_true, decide_eq_true_eq] at hCheck
  exact hCheck l hl x hx

theorem ag23_card_blocks : ag23Blocks.card = 12 := by decide

theorem ag23_blocks_card3 : ∀ t ∈ ag23Blocks, t.card = 3 := by
  intro t ht
  rw [← ag23BlocksList_toFinset_eq, List.mem_toFinset, List.mem_map] at ht
  rcases ht with ⟨l, hl, rfl⟩
  have hCheck : ag23BlocksList.all (fun b => decide b.Nodup && decide (b.length = 3)) = true := by
    decide
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hCheck
  have ⟨hnd, h3⟩ := hCheck l hl
  rwa [l.toFinset_card_of_nodup hnd]

theorem ag23_proper_4color :
    ∀ t₁ ∈ ag23Blocks, ∀ t₂ ∈ ag23Blocks, t₁ ≠ t₂ → (t₁ ∩ t₂).Nonempty →
      ag23Color t₁ ≠ ag23Color t₂ := by
  intro t₁ ht₁ t₂ ht₂ hne hinter hcol
  rw [← ag23BlocksList_toFinset_eq, List.mem_toFinset, List.mem_map] at ht₁ ht₂
  rcases ht₁ with ⟨l₁, hl₁, rfl⟩
  rcases ht₂ with ⟨l₂, hl₂, rfl⟩
  rcases hinter with ⟨v, hv⟩
  rw [mem_inter, List.mem_toFinset, List.mem_toFinset] at hv
  have h12 : l₁ ≠ l₂ := fun h => hne (by rw [h])
  let cOf : List (Fin 13) → Fin 4 := fun l =>
    if l ∈ ([[0, 1, 2], [3, 4, 5], [6, 7, 8]] : List (List (Fin 13))) then 0
    else if l ∈ ([[0, 3, 6], [1, 4, 7], [2, 5, 8]] : List (List (Fin 13))) then 1
    else if l ∈ ([[0, 4, 8], [1, 5, 6], [2, 3, 7]] : List (List (Fin 13))) then 2
    else 3
  have hCEq : ag23BlocksList.all (fun a => decide (ag23Color a.toFinset = cOf a)) = true := by
    decide
  have hDisj : ag23BlocksList.all (fun a => ag23BlocksList.all (fun b =>
      if a = b then true
      else if a.any (fun x => decide (x ∈ b)) then decide (cOf a ≠ cOf b)
      else true)) = true := by decide
  have hc1 : ag23Color l₁.toFinset = cOf l₁ := of_decide_eq_true (List.all_eq_true.mp hCEq l₁ hl₁)
  have hc2 : ag23Color l₂.toFinset = cOf l₂ := of_decide_eq_true (List.all_eq_true.mp hCEq l₂ hl₂)
  have hpair : (if l₁ = l₂ then true
      else if (l₁.any (fun x => decide (x ∈ l₂))) = true then decide (cOf l₁ ≠ cOf l₂)
      else true) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hDisj l₁ hl₁) l₂ hl₂
  have hany : l₁.any (fun x => decide (x ∈ l₂)) = true :=
    List.any_eq_true.mpr ⟨v, hv.1, decide_eq_true hv.2⟩
  simp only [h12, hany, ↓reduceIte] at hpair
  exact of_decide_eq_true hpair (hc1.symm.trans (hcol.trans hc2))

theorem ag23_all_colors_at_low :
    ∀ u : Fin 13, u.val < 9 → ∀ c : Fin 4,
      ∃ t ∈ ag23Blocks, u ∈ t ∧ ag23Color t = c := by decide

theorem ag23_outPair_mem :
    ∀ a b : Fin 13, a ≠ b → 9 ≤ a.val → 9 ≤ b.val →
      ({a, b} : Finset (Fin 13)) ∈ ag23OutPairs := by decide

theorem ag23_outPair_props :
    ∀ e ∈ ag23OutPairs, e.card = 2 ∧ ∀ x ∈ e, 9 ≤ x.val := by
  intro e he
  simp only [ag23OutPairs, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> decide⟩

theorem ag23_outPair_deg4 :
    ∀ a b : Fin 13, a ≠ b → 9 ≤ a.val → 9 ≤ b.val →
      ((ag23OutPairs.erase {a, b}).filter (fun f => ({a, b} ∩ f).Nonempty)).card = 4 := by decide

theorem ag23CrossPairs_card : ag23CrossPairs.card = 36 := by
  have hinj : Set.InjOn (fun p : Fin 13 × Fin 13 => ({p.1, p.2} : Finset (Fin 13)))
      ((ag23Low ×ˢ ag23High : Finset (Fin 13 × Fin 13)) : Set (Fin 13 × Fin 13)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    change ({p₁.1, p₁.2} : Finset (Fin 13)) = {p₂.1, p₂.2} at heq
    have h1 := mem_product.mp (mem_coe.mp hp₁)
    have h2 := mem_product.mp (mem_coe.mp hp₂)
    have hu1 : p₁.1.val < 9 := (mem_filter.mp h1.1).2
    have hw1 : 9 ≤ p₁.2.val := (mem_filter.mp h1.2).2
    have hu2 : p₂.1.val < 9 := (mem_filter.mp h2.1).2
    have hw2 : 9 ≤ p₂.2.val := (mem_filter.mp h2.2).2
    have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin 13)) := by rw [← heq]; simp
    have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin 13)) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hm1 hm2
    have he1 : p₁.1 = p₂.1 := by
      rcases hm1 with h | h
      · exact h
      · exfalso; rw [h] at hu1; omega
    have he2 : p₁.2 = p₂.2 := by
      rcases hm2 with h | h
      · exfalso; rw [h] at hw1; omega
      · exact h
    exact Prod.ext he1 he2
  rw [ag23CrossPairs, card_image_of_injOn hinj, card_product]
  have hL : ag23Low.card = 9 := by decide
  have hH : ag23High.card = 4 := by decide
  rw [hL, hH]

theorem ag23OutPairs_card : ag23OutPairs.card = 6 := by decide

@[simp]
theorem mem_ag23AvailColors {e : Finset (Fin 13)} {c : Fin 13} :
    c ∈ ag23AvailColors e ↔
      ∀ t ∈ ag23Blocks, (e ∩ t).Nonempty → (ag23Color t).val ≠ c.val := by
  unfold ag23AvailColors
  rw [@Finset.mem_filter (Fin 13)
    (fun c => ∀ t ∈ ag23Blocks, (e ∩ t).Nonempty → (ag23Color t).val ≠ c.val)
    (fun _ => Finset.decidableDforallFinset)]
  simp only [mem_univ, true_and]

theorem ag23_uncoveredPairs_eq :
    uncoveredPairs ag23Blocks = ag23CrossPairs ∪ ag23OutPairs := by
  ext e
  constructor
  · intro he
    rw [mem_uncoveredPairs] at he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he.1
    by_cases ha : a.val < 9 <;> by_cases hb : b.val < 9
    · exfalso
      obtain ⟨t, ht, hat, hbt⟩ := ag23_covers_below9 a b hab ha hb
      exact he.2 t ht (insert_subset hat (singleton_subset_iff.mpr hbt))
    · have hb9 : 9 ≤ b.val := by omega
      exact mem_union_left _ (mem_image.mpr ⟨(a, b),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ a, ha⟩,
          mem_filter.mpr ⟨mem_univ b, hb9⟩⟩, rfl⟩)
    · have ha9 : 9 ≤ a.val := by omega
      exact mem_union_left _ (mem_image.mpr ⟨(b, a),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ b, hb⟩,
          mem_filter.mpr ⟨mem_univ a, ha9⟩⟩, Finset.pair_comm b a⟩)
    · exact mem_union_right _ (ag23_outPair_mem a b hab (by omega) (by omega))
  · intro he
    rw [mem_uncoveredPairs]
    rcases mem_union.mp he with hC | hO
    · rcases mem_image.mp hC with ⟨⟨u, w⟩, huw, rfl⟩
      have hu : u.val < 9 := (mem_filter.mp (mem_product.mp huw).1).2
      have hw : 9 ≤ w.val := (mem_filter.mp (mem_product.mp huw).2).2
      have hne : u ≠ w := fun h => by rw [h] at hu; omega
      refine ⟨card_pair hne, fun t ht hsub => ?_⟩
      have hlt := ag23_all_below9 t ht w (hsub (by simp))
      omega
    · have hp := ag23_outPair_props e hO
      refine ⟨hp.1, fun t ht hsub => ?_⟩
      obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < e.card)
      have h1 := hp.2 w hw
      have h2 := ag23_all_below9 t ht w (hsub hw)
      omega

theorem ag23_cross_disj_out : Disjoint ag23CrossPairs ag23OutPairs := by
  rw [disjoint_left]
  intro e hC hO
  rcases mem_image.mp hC with ⟨⟨u, w⟩, huw, rfl⟩
  have hu : u.val < 9 := (mem_filter.mp (mem_product.mp huw).1).2
  have hge := (ag23_outPair_props _ hO).2 u (by simp)
  omega

theorem H13_AG_twoEdges_eq : H13_AG.twoEdges = ag23CrossPairs ∪ ag23OutPairs := by
  have hed : H13_AG.edges = ag23Blocks ∪ (ag23CrossPairs ∪ ag23OutPairs) := by
    have h := H13_AG_isH13AG
    rw [IsH13AG, ag23_uncoveredPairs_eq] at h
    exact h
  ext e
  simp only [LinearHypergraph.twoEdges, mem_filter, hed, mem_union]
  constructor
  · rintro ⟨ht | h2, hc2⟩
    · exfalso; have := ag23_blocks_card3 e ht; omega
    · exact h2
  · intro h2
    refine ⟨Or.inr h2, ?_⟩
    rcases h2 with hC | hO
    · rcases mem_image.mp hC with ⟨⟨u, w⟩, huw, rfl⟩
      have hu : u.val < 9 := (mem_filter.mp (mem_product.mp huw).1).2
      have hw : 9 ≤ w.val := (mem_filter.mp (mem_product.mp huw).2).2
      have hne : u ≠ w := fun h => by rw [h] at hu; omega
      exact card_pair hne
    · exact (ag23_outPair_props e hO).1

theorem H13_AG_edges_card : H13_AG.edges.card = 54 := by
  have hed : H13_AG.edges = ag23Blocks ∪ (ag23CrossPairs ∪ ag23OutPairs) := by
    have h := H13_AG_isH13AG
    rw [IsH13AG, ag23_uncoveredPairs_eq] at h
    exact h
  have hd : Disjoint ag23Blocks (ag23CrossPairs ∪ ag23OutPairs) := by
    rw [disjoint_left]
    intro e hB h2
    have h3 := ag23_blocks_card3 e hB
    have h2' : e.card = 2 := by
      have : e ∈ H13_AG.twoEdges := by rw [H13_AG_twoEdges_eq]; exact h2
      exact (mem_filter.mp this).2
    omega
  rw [hed, card_union_of_disjoint hd, card_union_of_disjoint ag23_cross_disj_out,
    ag23_card_blocks, ag23CrossPairs_card, ag23OutPairs_card]

theorem H13_AG_cross_lineDegree_and_avail {u w : Fin 13} (hu : u.val < 9) (hw : 9 ≤ w.val) :
    H13_AG.twoEdgeShadow.lineDegree {u, w} = 14 ∧
    (ag23AvailColors {u, w}).card = 9 := by
  have huw : u ≠ w := fun h => by rw [h] at hu; omega
  have huL : u ∈ ag23Low := mem_filter.mpr ⟨mem_univ u, hu⟩
  have hwH : w ∈ ag23High := mem_filter.mpr ⟨mem_univ w, hw⟩
  -- Line-graph neighbors of `{u, w}` in `H13_AG.twoEdgeShadow`:
  -- `S1 = {{u, w'} | w' ∈ ag23High.erase w}` (3), `S2 = {{u', w} | u' ∈ ag23Low.erase u}` (8),
  -- `S3 = {{w, w'} | w' ∈ ag23High.erase w}` (3).
  let S1 : Finset (Finset (Fin 13)) := (ag23High.erase w).image (fun w' => {u, w'})
  let S2 : Finset (Finset (Fin 13)) := (ag23Low.erase u).image (fun u' => {u', w})
  let S3 : Finset (Finset (Fin 13)) := (ag23High.erase w).image (fun w' => {w, w'})
  have hS1c : S1.card = 3 := by
    have hinj : Set.InjOn (fun w' : Fin 13 => ({u, w'} : Finset (Fin 13)))
        ((ag23High.erase w : Finset (Fin 13)) : Set (Fin 13)) := by
      intro a ha b hb heq
      change ({u, a} : Finset (Fin 13)) = {u, b} at heq
      have ha9 : 9 ≤ a.val := (mem_filter.mp (mem_erase.mp (mem_coe.mp ha)).2).2
      have hm : a ∈ ({u, b} : Finset (Fin 13)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | h
      · omega
      · exact h
    dsimp only [S1]
    rw [card_image_of_injOn hinj, card_erase_of_mem hwH]
    have : ag23High.card = 4 := by decide
    omega
  have hS2c : S2.card = 8 := by
    have hinj : Set.InjOn (fun u' : Fin 13 => ({u', w} : Finset (Fin 13)))
        ((ag23Low.erase u : Finset (Fin 13)) : Set (Fin 13)) := by
      intro a ha b hb heq
      change ({a, w} : Finset (Fin 13)) = {b, w} at heq
      have ha9 : a.val < 9 := (mem_filter.mp (mem_erase.mp (mem_coe.mp ha)).2).2
      have hm : a ∈ ({b, w} : Finset (Fin 13)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | rfl
      · exact h
      · omega
    dsimp only [S2]
    rw [card_image_of_injOn hinj, card_erase_of_mem huL]
    have : ag23Low.card = 9 := by decide
    omega
  have hS3c : S3.card = 3 := by
    have hinj : Set.InjOn (fun w' : Fin 13 => ({w, w'} : Finset (Fin 13)))
        ((ag23High.erase w : Finset (Fin 13)) : Set (Fin 13)) := by
      intro a ha b hb heq
      change ({w, a} : Finset (Fin 13)) = {w, b} at heq
      have haw : a ≠ w := (mem_erase.mp (mem_coe.mp ha)).1
      have hm : a ∈ ({w, b} : Finset (Fin 13)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | h
      · exact (haw rfl).elim
      · exact h
    dsimp only [S3]
    rw [card_image_of_injOn hinj, card_erase_of_mem hwH]
    have : ag23High.card = 4 := by decide
    omega
  have hd12 : Disjoint S1 S2 := by
    rw [disjoint_left]; intro f h1 h2
    rcases mem_image.mp h1 with ⟨w', hw', rfl⟩
    rcases mem_image.mp h2 with ⟨u', hu', heq⟩
    have hm : u' ∈ ({u, w'} : Finset (Fin 13)) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hm
    have hu'ne : u' ≠ u := (mem_erase.mp hu').1
    have hu'9 : u'.val < 9 := (mem_filter.mp (mem_erase.mp hu').2).2
    have hw'9 : 9 ≤ w'.val := (mem_filter.mp (mem_erase.mp hw').2).2
    rcases hm with rfl | rfl
    · exact hu'ne rfl
    · omega
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [disjoint_left]; intro f h12 h3
    rcases mem_image.mp h3 with ⟨w', hw', rfl⟩
    have hw'9 : 9 ≤ w'.val := (mem_filter.mp (mem_erase.mp hw').2).2
    rcases mem_union.mp h12 with h1 | h2
    · rcases mem_image.mp h1 with ⟨_, _, heq⟩
      have hm : u ∈ ({w, w'} : Finset (Fin 13)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl <;> omega
    · rcases mem_image.mp h2 with ⟨u', hu', heq⟩
      have hu'9 : u'.val < 9 := (mem_filter.mp (mem_erase.mp hu').2).2
      have hm : u' ∈ ({w, w'} : Finset (Fin 13)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl <;> omega
  have hnb_eq : ((H13_AG.twoEdgeShadow.edges.erase {u, w}).filter
      (fun f => ({u, w} ∩ f).Nonempty)) = (S1 ∪ S2) ∪ S3 := by
    change ((H13_AG.twoEdges.erase {u, w}).filter (fun f => ({u, w} ∩ f).Nonempty)) = (S1 ∪ S2) ∪ S3
    rw [H13_AG_twoEdges_eq]
    ext f
    simp only [mem_filter, mem_erase, mem_union, S1, S2, S3, mem_image]
    constructor
    · rintro ⟨⟨hne, hmem⟩, ⟨z, hz⟩⟩
      rw [mem_inter] at hz
      rcases hmem with hC | hO
      · rcases mem_image.mp hC with ⟨⟨u', w'⟩, huw', rfl⟩
        have hu'L : u' ∈ ag23Low := (mem_product.mp huw').1
        have hw'H : w' ∈ ag23High := (mem_product.mp huw').2
        have hu'9 : u'.val < 9 := (mem_filter.mp hu'L).2
        have hw'9 : 9 ≤ w'.val := (mem_filter.mp hw'H).2
        have hz1 := hz.1; have hz2 := hz.2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
        · left; left; exact ⟨w', ⟨fun h => hne (by subst h; rfl), hw'H⟩, rfl⟩
        · omega
        · omega
        · left; right; exact ⟨u', ⟨fun h => hne (by subst h; rfl), hu'L⟩, rfl⟩
      · right
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (ag23_outPair_props f hO).1
        have ha9 := (ag23_outPair_props _ hO).2 a (by simp)
        have hb9 := (ag23_outPair_props _ hO).2 b (by simp)
        have haH : a ∈ ag23High := mem_filter.mpr ⟨mem_univ a, ha9⟩
        have hbH : b ∈ ag23High := mem_filter.mpr ⟨mem_univ b, hb9⟩
        have hz1 := hz.1; have hz2 := hz.2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
        · omega
        · omega
        · exact ⟨b, ⟨hab.symm, hbH⟩, rfl⟩
        · exact ⟨a, ⟨hab, haH⟩, Finset.pair_comm _ _⟩
    · rintro ((⟨w', ⟨hw'ne, hw'H⟩, rfl⟩ | ⟨u', ⟨hu'ne, hu'L⟩, rfl⟩) | ⟨w', ⟨hw'ne, hw'H⟩, rfl⟩)
      · have hw'9 : 9 ≤ w'.val := (mem_filter.mp hw'H).2
        refine ⟨⟨fun h => ?_, Or.inl (mem_image.mpr ⟨(u, w'), mem_product.mpr ⟨huL, hw'H⟩, rfl⟩)⟩,
          ⟨u, mem_inter.mpr ⟨by simp, by simp⟩⟩⟩
        have hm : w' ∈ ({u, w} : Finset (Fin 13)) := by rw [← h]; simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        · omega
        · exact hw'ne rfl
      · have hu'9 : u'.val < 9 := (mem_filter.mp hu'L).2
        refine ⟨⟨fun h => ?_, Or.inl (mem_image.mpr ⟨(u', w), mem_product.mpr ⟨hu'L, hwH⟩, rfl⟩)⟩,
          ⟨w, mem_inter.mpr ⟨by simp, by simp⟩⟩⟩
        have hm : u' ∈ ({u, w} : Finset (Fin 13)) := by rw [← h]; simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hu'ne rfl
        · omega
      · have hw'9 : 9 ≤ w'.val := (mem_filter.mp hw'H).2
        refine ⟨⟨fun h => ?_, Or.inr (ag23_outPair_mem w w' hw'ne.symm hw hw'9)⟩,
          ⟨w, mem_inter.mpr ⟨by simp, by simp⟩⟩⟩
        have hm : u ∈ ({w, w'} : Finset (Fin 13)) := by rw [h]; simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl <;> omega
  have hdeg : H13_AG.twoEdgeShadow.lineDegree {u, w} = 14 := by
    change ((H13_AG.twoEdgeShadow.edges.erase {u, w}).filter (fun f => ({u, w} ∩ f).Nonempty)).card = 14
    rw [hnb_eq, card_union_of_disjoint hd12_3, card_union_of_disjoint hd12, hS1c, hS2c, hS3c]
  have havail : ag23AvailColors {u, w} = (univ : Finset (Fin 13)).filter (fun c => 4 ≤ c.val) := by
    ext c
    simp only [mem_ag23AvailColors, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      by_contra hlt
      have hlt' : c.val < 4 := by omega
      obtain ⟨t, ht, hut, hct⟩ := ag23_all_colors_at_low u hu ⟨c.val, hlt'⟩
      exact h t ht ⟨u, mem_inter.mpr ⟨by simp, hut⟩⟩ (by rw [hct])
    · intro hc4 t ht _
      have := (ag23Color t).isLt
      omega
  have havail_c : (ag23AvailColors {u, w}).card = 9 := by
    rw [havail]; decide
  exact ⟨hdeg, havail_c⟩

theorem H13_AG_out_lineDegree_and_avail {w₁ w₂ : Fin 13} (hne : w₁ ≠ w₂)
    (hw₁ : 9 ≤ w₁.val) (hw₂ : 9 ≤ w₂.val) :
    H13_AG.twoEdgeShadow.lineDegree {w₁, w₂} = 22 ∧
    (ag23AvailColors {w₁, w₂}).card = 13 := by
  have hw₁H : w₁ ∈ ag23High := mem_filter.mpr ⟨mem_univ w₁, hw₁⟩
  have hw₂H : w₂ ∈ ag23High := mem_filter.mpr ⟨mem_univ w₂, hw₂⟩
  let S1 : Finset (Finset (Fin 13)) := ag23Low.image (fun u => {u, w₁})
  let S2 : Finset (Finset (Fin 13)) := ag23Low.image (fun u => {u, w₂})
  let S3 : Finset (Finset (Fin 13)) :=
    (ag23OutPairs.erase {w₁, w₂}).filter (fun f => ({w₁, w₂} ∩ f).Nonempty)
  have hS1c : S1.card = 9 := by
    have hinj : Set.InjOn (fun u : Fin 13 => ({u, w₁} : Finset (Fin 13)))
        (ag23Low : Set (Fin 13)) := by
      intro a ha b hb heq
      change ({a, w₁} : Finset (Fin 13)) = {b, w₁} at heq
      have ha9 : a.val < 9 := (mem_filter.mp (mem_coe.mp ha)).2
      have hm : a ∈ ({b, w₁} : Finset (Fin 13)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | rfl
      · exact h
      · omega
    dsimp only [S1]
    rw [card_image_of_injOn hinj]; decide
  have hS2c : S2.card = 9 := by
    have hinj : Set.InjOn (fun u : Fin 13 => ({u, w₂} : Finset (Fin 13)))
        (ag23Low : Set (Fin 13)) := by
      intro a ha b hb heq
      change ({a, w₂} : Finset (Fin 13)) = {b, w₂} at heq
      have ha9 : a.val < 9 := (mem_filter.mp (mem_coe.mp ha)).2
      have hm : a ∈ ({b, w₂} : Finset (Fin 13)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | rfl
      · exact h
      · omega
    dsimp only [S2]
    rw [card_image_of_injOn hinj]; decide
  have hS3c : S3.card = 4 := ag23_outPair_deg4 w₁ w₂ hne hw₁ hw₂
  have hd12 : Disjoint S1 S2 := by
    rw [disjoint_left]; intro f h1 h2
    rcases mem_image.mp h1 with ⟨u₁, hu₁, rfl⟩
    rcases mem_image.mp h2 with ⟨u₂, hu₂, heq⟩
    have hu₂9 : u₂.val < 9 := (mem_filter.mp hu₂).2
    have hm : w₁ ∈ ({u₂, w₂} : Finset (Fin 13)) := by rw [heq]; simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · omega
    · exact hne rfl
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [disjoint_left]; intro f h12 h3
    have hO : f ∈ ag23OutPairs := (mem_erase.mp (mem_filter.mp h3).1).2
    rcases mem_union.mp h12 with h1 | h2
    · rcases mem_image.mp h1 with ⟨u, hu, rfl⟩
      have hu9 : u.val < 9 := (mem_filter.mp hu).2
      have := (ag23_outPair_props _ hO).2 u (by simp)
      omega
    · rcases mem_image.mp h2 with ⟨u, hu, rfl⟩
      have hu9 : u.val < 9 := (mem_filter.mp hu).2
      have := (ag23_outPair_props _ hO).2 u (by simp)
      omega
  have hnb_eq : ((H13_AG.twoEdgeShadow.edges.erase {w₁, w₂}).filter
      (fun f => ({w₁, w₂} ∩ f).Nonempty)) = (S1 ∪ S2) ∪ S3 := by
    change ((H13_AG.twoEdges.erase {w₁, w₂}).filter (fun f => ({w₁, w₂} ∩ f).Nonempty)) = (S1 ∪ S2) ∪ S3
    rw [H13_AG_twoEdges_eq]
    ext f
    simp only [mem_filter, mem_erase, mem_union, S1, S2, S3, mem_image]
    constructor
    · rintro ⟨⟨hfne, hC | hO⟩, hinter⟩
      · rcases mem_image.mp hC with ⟨⟨u, w⟩, huw, rfl⟩
        have huL := (mem_product.mp huw).1
        have hu9 : u.val < 9 := (mem_filter.mp huL).2
        rcases hinter with ⟨z, hz⟩
        rw [mem_inter] at hz
        have hz1 := hz.1; have hz2 := hz.2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
        · omega
        · left; left; exact ⟨u, huL, rfl⟩
        · omega
        · left; right; exact ⟨u, huL, rfl⟩
      · exact Or.inr ⟨⟨hfne, hO⟩, hinter⟩
    · rintro ((⟨u, huL, rfl⟩ | ⟨u, huL, rfl⟩) | ⟨⟨hfne, hO⟩, hinter⟩)
      · have hu9 : u.val < 9 := (mem_filter.mp huL).2
        refine ⟨⟨fun h => ?_, Or.inl (mem_image.mpr ⟨(u, w₁), mem_product.mpr ⟨huL, hw₁H⟩, rfl⟩)⟩,
          ⟨w₁, mem_inter.mpr ⟨by simp, by simp⟩⟩⟩
        have hm : u ∈ ({w₁, w₂} : Finset (Fin 13)) := by rw [← h]; simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl <;> omega
      · have hu9 : u.val < 9 := (mem_filter.mp huL).2
        refine ⟨⟨fun h => ?_, Or.inl (mem_image.mpr ⟨(u, w₂), mem_product.mpr ⟨huL, hw₂H⟩, rfl⟩)⟩,
          ⟨w₂, mem_inter.mpr ⟨by simp, by simp⟩⟩⟩
        have hm : u ∈ ({w₁, w₂} : Finset (Fin 13)) := by rw [← h]; simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl <;> omega
      · exact ⟨⟨hfne, Or.inr hO⟩, hinter⟩
  have hdeg : H13_AG.twoEdgeShadow.lineDegree {w₁, w₂} = 22 := by
    change ((H13_AG.twoEdgeShadow.edges.erase {w₁, w₂}).filter (fun f => ({w₁, w₂} ∩ f).Nonempty)).card = 22
    rw [hnb_eq, card_union_of_disjoint hd12_3, card_union_of_disjoint hd12, hS1c, hS2c, hS3c]
  have havail : ag23AvailColors {w₁, w₂} = univ := by
    ext c
    simp only [mem_ag23AvailColors, mem_univ, iff_true]
    intro t ht ⟨z, hz⟩
    rw [mem_inter] at hz
    have hlt := ag23_all_below9 t ht z hz.2
    have hz1 := hz.1
    simp only [mem_insert, mem_singleton] at hz1
    rcases hz1 with rfl | rfl <;> omega
  have havail_c : (ag23AvailColors {w₁, w₂}).card = 13 := by
    rw [havail, card_univ, Fintype.card_fin]
  exact ⟨hdeg, havail_c⟩

def H13_AG_blockCols : List (Fin 13) :=
  [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3]

def H13_AG_mat : List (List (Fin 13)) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 6, 7],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 7, 8],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 8, 9],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 9, 10],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 10, 11],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 11, 12],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 11, 12, 4],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 12, 4, 5],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 4, 5, 6],
   [4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 0, 1, 2],
   [5, 6, 7, 8, 9, 10, 11, 12, 4, 0, 0, 2, 1],
   [6, 7, 8, 9, 10, 11, 12, 4, 5, 1, 2, 0, 0],
   [7, 8, 9, 10, 11, 12, 4, 5, 6, 2, 1, 0, 0]]

theorem edgeColorable_H13_AG_13 : EdgeColorable H13_AG 13 :=
  edgeColorable_spaceOfLargeBlocks_of_matrix (by decide)
    ag23BlocksList checkLargeBlocks_H13_AG H13_AG_blockCols H13_AG_mat (by decide)

/-- **Proposition 11(a) (`h13_ag_two_stage_barrier`)**: Complete pure-kernel certification of
`H_{13, AG}` (`m = 54`, pair-covering, proper 4-parallel-class coloring of `AG(2, 3)`, exact list
deficits `6` on all `36` cross-edges and `10` on all `6` outside edges, and global `13`-edge-coloring). -/
theorem h13_ag_two_stage_barrier :
    ∃ H : LinearHypergraph (Fin 13),
      IsH13AG H ∧
      H.edges.card = 54 ∧
      H.IsPairCovering ∧
      (∀ t₁ ∈ ag23Blocks, ∀ t₂ ∈ ag23Blocks, t₁ ≠ t₂ → (t₁ ∩ t₂).Nonempty →
        ag23Color t₁ ≠ ag23Color t₂) ∧
      (H.twoEdges.filter (fun e => (∃ u ∈ e, u.val < 9) ∧ (∃ w ∈ e, 9 ≤ w.val))).card = 36 ∧
      (∀ e ∈ H.twoEdges, (∃ u ∈ e, u.val < 9) → (∃ w ∈ e, 9 ≤ w.val) →
        H.twoEdgeShadow.lineDegree e = 14 ∧
        (ag23AvailColors e).card = 9 ∧
        H.twoEdgeShadow.lineDegree e + 1 - (ag23AvailColors e).card = 6) ∧
      (H.twoEdges.filter (fun e => ∀ w ∈ e, 9 ≤ w.val)).card = 6 ∧
      (∀ e ∈ H.twoEdges, (∀ w ∈ e, 9 ≤ w.val) →
        H.twoEdgeShadow.lineDegree e = 22 ∧
        (ag23AvailColors e).card = 13 ∧
        H.twoEdgeShadow.lineDegree e + 1 - (ag23AvailColors e).card = 10) ∧
      EdgeColorable H 13 := by
  refine ⟨H13_AG, H13_AG_isH13AG, H13_AG_edges_card,
    spaceOfLargeBlocks_isPairCovering ag23BlocksList checkLargeBlocks_H13_AG,
    ag23_proper_4color, ?_, ?_, ?_, ?_, edgeColorable_H13_AG_13⟩
  · have hEq : H13_AG.twoEdges.filter (fun e => (∃ u ∈ e, u.val < 9) ∧ (∃ w ∈ e, 9 ≤ w.val)) =
        ag23CrossPairs := by
      rw [H13_AG_twoEdges_eq]
      ext e
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hC | hO, ⟨u, hu, hu9⟩, _⟩
        · exact hC
        · exfalso; have := (ag23_outPair_props e hO).2 u hu; omega
      · intro hC
        rcases mem_image.mp hC with ⟨⟨u, w⟩, huw, rfl⟩
        exact ⟨Or.inl (mem_image.mpr ⟨(u, w), huw, rfl⟩),
          ⟨u, by simp, (mem_filter.mp (mem_product.mp huw).1).2⟩,
          ⟨w, by simp, (mem_filter.mp (mem_product.mp huw).2).2⟩⟩
    rw [hEq, ag23CrossPairs_card]
  · intro e he ⟨u, hue, hu9⟩ ⟨w, hwe, hw9⟩
    have hc2 : e.card = 2 := (mem_filter.mp he).2
    have huw : u ≠ w := fun h => by rw [h] at hu9; omega
    have heEq : e = {u, w} := (eq_of_subset_of_card_le
      (insert_subset hue (singleton_subset_iff.mpr hwe)) (by rw [hc2, card_pair huw])).symm
    rw [heEq]
    obtain ⟨hd, ha⟩ := H13_AG_cross_lineDegree_and_avail hu9 hw9
    exact ⟨hd, ha, by omega⟩
  · have hEq : H13_AG.twoEdges.filter (fun e => ∀ w ∈ e, 9 ≤ w.val) = ag23OutPairs := by
      rw [H13_AG_twoEdges_eq]
      ext e
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hC | hO, hall⟩
        · exfalso
          rcases mem_image.mp hC with ⟨⟨u, w⟩, huw, rfl⟩
          have hu9 : u.val < 9 := (mem_filter.mp (mem_product.mp huw).1).2
          have := hall u (by simp)
          omega
        · exact hO
      · intro hO
        exact ⟨Or.inr hO, (ag23_outPair_props e hO).2⟩
    rw [hEq, ag23OutPairs_card]
  · intro e he hall
    have hc2 : e.card = 2 := (mem_filter.mp he).2
    obtain ⟨w₁, w₂, hne, rfl⟩ := card_eq_two.mp hc2
    obtain ⟨hd, ha⟩ := H13_AG_out_lineDegree_and_avail hne (hall w₁ (by simp)) (hall w₂ (by simp))
    exact ⟨hd, ha, by omega⟩

end H13AGBarrier

/-! ### 2. Proposition 11(b): The `n = 10` Cyclic `K_3` Fournier Residual Core -/

section Fournier10Barrier

def fournier10BlocksList : List (List (Fin 10)) :=
  [[0, 1, 2], [0, 3, 4], [1, 3, 5]]

theorem checkLargeBlocks_fournier10 : checkLargeBlocks fournier10BlocksList = true := by decide

def H10_Fournier : LinearHypergraph (Fin 10) :=
  spaceOfLargeBlocks fournier10BlocksList checkLargeBlocks_fournier10

theorem fournier10BlocksList_eq :
    (fournier10BlocksList.map List.toFinset).toFinset = fournier10Blocks := by decide

theorem H10_Fournier_isSpace : IsFournier10Space H10_Fournier := by
  change (fournier10BlocksList.map List.toFinset).toFinset ∪
      uncoveredPairs (fournier10BlocksList.map List.toFinset).toFinset =
    fournier10Blocks ∪ uncoveredPairs fournier10Blocks
  rw [fournier10BlocksList_eq]

def fournier10TwoEdgesLit : Finset (Finset (Fin 10)) :=
  {{0, 5}, {0, 6}, {0, 7}, {0, 8}, {0, 9}, {1, 4}, {1, 6}, {1, 7}, {1, 8}, {1, 9},
   {2, 3}, {2, 4}, {2, 5}, {2, 6}, {2, 7}, {2, 8}, {2, 9}, {3, 6}, {3, 7}, {3, 8},
   {3, 9}, {4, 5}, {4, 6}, {4, 7}, {4, 8}, {4, 9}, {5, 6}, {5, 7}, {5, 8}, {5, 9},
   {6, 7}, {6, 8}, {6, 9}, {7, 8}, {7, 9}, {8, 9}}

theorem fournier10_uncov_iff :
    ∀ u v : Fin 10, u < v →
      ((∀ b ∈ fournier10Blocks, ¬ (u ∈ b ∧ v ∈ b)) ↔
        ({u, v} : Finset (Fin 10)) ∈ fournier10TwoEdgesLit) := by
  intro u v huv
  let pairs : List (Fin 10 × Fin 10) :=
    [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 6), (1, 7), (1, 8), (1, 9),
     (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8),
     (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 6), (5, 7), (5, 8), (5, 9),
     (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)]
  have hpairs_eq : (pairs.map (fun p => ({p.1, p.2} : Finset (Fin 10)))).toFinset =
      fournier10TwoEdgesLit := by decide
  have hBlock : (∀ b ∈ fournier10Blocks, ¬ (u ∈ b ∧ v ∈ b)) ↔
      fournier10BlocksList.all (fun blk => !(decide (u ∈ blk) && decide (v ∈ blk))) = true := by
    rw [← fournier10BlocksList_eq]
    constructor
    · intro h
      rw [List.all_eq_true]
      intro blk hblk
      have hnb := h blk.toFinset (List.mem_toFinset.mpr (List.mem_map.mpr ⟨blk, hblk, rfl⟩))
      by_cases hu : u ∈ blk <;> by_cases hv : v ∈ blk
      · exfalso; exact hnb ⟨List.mem_toFinset.mpr hu, List.mem_toFinset.mpr hv⟩
      · simp [hu, hv]
      · simp [hu, hv]
      · simp [hu, hv]
    · intro h t ht ⟨hu, hv⟩
      rw [List.mem_toFinset, List.mem_map] at ht
      rcases ht with ⟨blk, hblk, rfl⟩
      rw [List.mem_toFinset] at hu hv
      have hblk' := List.all_eq_true.mp h blk hblk
      simp [hu, hv] at hblk'
  have hMem : ({u, v} : Finset (Fin 10)) ∈ fournier10TwoEdgesLit ↔ (u, v) ∈ pairs := by
    rw [← hpairs_eq, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      change ({a, b} : Finset (Fin 10)) = {u, v} at heq
      have hAll : pairs.all (fun p => decide (p.1.val < p.2.val)) = true := by decide
      have hlt : a.val < b.val := of_decide_eq_true (List.all_eq_true.mp hAll (a, b) hab)
      have huv_val : u.val < v.val := huv
      have ha : a ∈ ({u, v} : Finset (Fin 10)) := by rw [← heq]; simp
      have hb : b ∈ ({u, v} : Finset (Fin 10)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at ha hb
      have hpeq : (a, b) = (u, v) := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · omega
        · rfl
        · omega
        · omega
      rwa [← hpeq]
    · intro h
      exact ⟨(u, v), h, rfl⟩
  rw [hBlock, hMem]
  have hCheck : (List.finRange 10).all (fun a => (List.finRange 10).all (fun b =>
      if a < b then
        decide ((fournier10BlocksList.all (fun blk =>
          !(decide (a ∈ blk) && decide (b ∈ blk))) = true) ↔ (a, b) ∈ pairs)
      else true)) = true := by decide
  have h1 : (if u < v then
      decide ((fournier10BlocksList.all (fun blk =>
        !(decide (u ∈ blk) && decide (v ∈ blk))) = true) ↔ (u, v) ∈ pairs)
    else true) = true :=
    List.all_eq_true.mp
      (List.all_eq_true.mp hCheck u (List.mem_finRange u)) v (List.mem_finRange v)
  simp only [huv, ↓reduceIte] at h1
  exact of_decide_eq_true h1

theorem fournier10TwoEdgesLit_props :
    ∀ e ∈ fournier10TwoEdgesLit, e.card = 2 ∧ ∀ b ∈ fournier10Blocks, ¬ e ⊆ b := by
  intro e he
  let pairs : List (Fin 10 × Fin 10) :=
    [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 6), (1, 7), (1, 8), (1, 9),
     (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8),
     (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 6), (5, 7), (5, 8), (5, 9),
     (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)]
  have hpairs_eq : (pairs.map (fun p => ({p.1, p.2} : Finset (Fin 10)))).toFinset =
      fournier10TwoEdgesLit := by decide
  rw [← hpairs_eq, List.mem_toFinset, List.mem_map] at he
  rcases he with ⟨⟨a, b⟩, hab, rfl⟩
  have hCheck : pairs.all (fun p =>
      decide (p.1 ≠ p.2) &&
      fournier10BlocksList.all (fun blk => !(decide (p.1 ∈ blk) && decide (p.2 ∈ blk)))) = true := by
    decide
  have h1 : (decide (a ≠ b) &&
      fournier10BlocksList.all (fun blk => !(decide (a ∈ blk) && decide (b ∈ blk)))) = true :=
    List.all_eq_true.mp hCheck (a, b) hab
  rw [Bool.and_eq_true] at h1
  refine ⟨card_pair (of_decide_eq_true h1.1), fun t ht hsub => ?_⟩
  rw [← fournier10BlocksList_eq, List.mem_toFinset, List.mem_map] at ht
  rcases ht with ⟨blk, hblk, rfl⟩
  have h2 : !(decide (a ∈ blk) && decide (b ∈ blk)) = true :=
    List.all_eq_true.mp h1.2 blk hblk
  have ha : a ∈ blk := List.mem_toFinset.mp (hsub (by simp))
  have hb' : b ∈ blk := List.mem_toFinset.mp (hsub (by simp))
  simp [ha, hb'] at h2

theorem fournier10_uncoveredPairs_eq :
    uncoveredPairs fournier10Blocks = fournier10TwoEdgesLit := by
  ext e
  constructor
  · intro he
    rw [mem_uncoveredPairs] at he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he.1
    have hnot : ∀ t ∈ fournier10Blocks, ¬ (a ∈ t ∧ b ∈ t) := fun t ht ⟨ha, hb⟩ =>
      he.2 t ht (insert_subset ha (singleton_subset_iff.mpr hb))
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (fournier10_uncov_iff a b hlt).mp hnot
    · rw [Finset.pair_comm]
      exact (fournier10_uncov_iff b a hgt).mp (fun t ht ⟨hb, ha⟩ => hnot t ht ⟨ha, hb⟩)
  · intro he
    have hp := fournier10TwoEdgesLit_props e he
    rw [mem_uncoveredPairs]
    exact ⟨hp.1, hp.2⟩

theorem H10_Fournier_twoEdges_eq : H10_Fournier.twoEdges = fournier10TwoEdgesLit := by
  have hed : H10_Fournier.edges = fournier10Blocks ∪ fournier10TwoEdgesLit := by
    have h := H10_Fournier_isSpace
    rw [IsFournier10Space, fournier10_uncoveredPairs_eq] at h
    exact h
  have hblk3 : ∀ b ∈ fournier10Blocks, b.card = 3 := by
    intro b hb
    simp only [fournier10Blocks, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  ext e
  simp only [LinearHypergraph.twoEdges, mem_filter, hed, mem_union]
  constructor
  · rintro ⟨hb | h2, hc2⟩
    · exfalso; have := hblk3 e hb; omega
    · exact h2
  · intro h2
    exact ⟨Or.inr h2, (fournier10TwoEdgesLit_props e h2).1⟩

theorem H10_Fournier_resEdges_eq :
    fournier10ResEdges H10_Fournier =
      fournier10TwoEdgesLit \ (fournier10Aug 0 ∪ fournier10Aug 1 ∪ fournier10Aug 2) := by
  rw [fournier10ResEdges, H10_Fournier_twoEdges_eq]

/-- **Proposition 11(b) (`fournier10_cyclic_core_barrier`)**: Complete pure-kernel certification of
the 39-edge `n = 10` linear space with three pairwise edge-disjoint maximal 2-edge augmentations
(covering `9` of `10` vertices each), leaving a `27`-edge residual graph of maximum degree `7`
whose maximum-degree vertices `{7, 8, 9}` induce a `K_3` 3-cycle. -/
theorem fournier10_cyclic_core_barrier :
    ∃ H : LinearHypergraph (Fin 10),
      IsFournier10Space H ∧
      H.edges.card = 39 ∧
      H.IsPairCovering ∧
      (∀ i : Fin 3, fournier10Aug i ⊆ H.twoEdges ∧ (fournier10Aug i).card = 3) ∧
      Disjoint (fournier10Aug 0) (fournier10Aug 1) ∧
      Disjoint (fournier10Aug 0) (fournier10Aug 2) ∧
      Disjoint (fournier10Aug 1) (fournier10Aug 2) ∧
      (∀ i : Fin 3,
        ∀ e ∈ insert (fournier10Block i) (fournier10Aug i),
        ∀ f ∈ insert (fournier10Block i) (fournier10Aug i),
        e ≠ f → Disjoint e f) ∧
      (∀ i : Fin 3, ((insert (fournier10Block i) (fournier10Aug i)).biUnion id).card = 9) ∧
      (fournier10ResEdges H).card = 27 ∧
      (∀ v : Fin 10, ((fournier10ResEdges H).filter (fun e => v ∈ e)).card ≤ 7) ∧
      ((fournier10ResEdges H).filter (fun e => (7 : Fin 10) ∈ e)).card = 7 ∧
      ((fournier10ResEdges H).filter (fun e => (8 : Fin 10) ∈ e)).card = 7 ∧
      ((fournier10ResEdges H).filter (fun e => (9 : Fin 10) ∈ e)).card = 7 ∧
      ({7, 8} : Finset (Fin 10)) ∈ fournier10ResEdges H ∧
      ({7, 9} : Finset (Fin 10)) ∈ fournier10ResEdges H ∧
      ({8, 9} : Finset (Fin 10)) ∈ fournier10ResEdges H := by
  have hed : H10_Fournier.edges = fournier10Blocks ∪ fournier10TwoEdgesLit := by
    have h := H10_Fournier_isSpace
    rw [IsFournier10Space, fournier10_uncoveredPairs_eq] at h
    exact h
  let resLit : Finset (Finset (Fin 10)) :=
    {{0, 5}, {0, 7}, {0, 8}, {0, 9}, {1, 4}, {1, 7}, {1, 8}, {1, 9},
     {2, 3}, {2, 4}, {2, 5}, {2, 6}, {2, 9}, {3, 7}, {3, 8}, {3, 9},
     {4, 5}, {4, 6}, {4, 8}, {5, 6}, {5, 7}, {6, 7}, {6, 8}, {6, 9},
     {7, 8}, {7, 9}, {8, 9}}
  have hres_lit : fournier10ResEdges H10_Fournier = resLit := by
    rw [H10_Fournier_resEdges_eq]; decide
  refine ⟨H10_Fournier, H10_Fournier_isSpace, ?_,
    spaceOfLargeBlocks_isPairCovering fournier10BlocksList checkLargeBlocks_fournier10,
    ?_,
    by rw [Finset.disjoint_iff_inter_eq_empty]; decide,
    by rw [Finset.disjoint_iff_inter_eq_empty]; decide,
    by rw [Finset.disjoint_iff_inter_eq_empty]; decide,
    ?_,
    by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hed]; decide
  · rw [H10_Fournier_twoEdges_eq]; decide
  · intro i e he f hf hne
    rw [Finset.disjoint_iff_inter_eq_empty]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    rcases hi with rfl | rfl | rfl
    · have h0 : insert (fournier10Block 0) (fournier10Aug 0) =
          ({{0, 1, 2}, {3, 6}, {4, 7}, {5, 8}} : Finset (Finset (Fin 10))) := by decide
      rw [h0] at he hf
      simp only [mem_insert, mem_singleton] at he hf
      rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide
    · have h1 : insert (fournier10Block 1) (fournier10Aug 1) =
          ({{0, 3, 4}, {1, 6}, {2, 8}, {5, 9}} : Finset (Finset (Fin 10))) := by decide
      rw [h1] at he hf
      simp only [mem_insert, mem_singleton] at he hf
      rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide
    · have h2 : insert (fournier10Block 2) (fournier10Aug 2) =
          ({{1, 3, 5}, {0, 6}, {2, 7}, {4, 9}} : Finset (Finset (Fin 10))) := by decide
      rw [h2] at he hf
      simp only [mem_insert, mem_singleton] at he hf
      rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide
  · rw [hres_lit]; decide
  · rw [hres_lit]; decide
  · rw [hres_lit]; decide
  · rw [hres_lit]; decide
  · rw [hres_lit]; decide
  · rw [hres_lit]; decide
  · rw [hres_lit]; decide
  · rw [hres_lit]; decide

end Fournier10Barrier

/-! ### 3. Pure-Spec Comparator Wrappers (`Defs.lean` / `Challenge.lean` Surface) -/

section PureSpecWrappers

/-- Pure-spec Theorem 6 (`chiPrime_Hnk_spec`): existence and exact closed-form chromatic index
for the single-block linear space `H_{n, k}` (`n ≥ 3`, `2 ≤ k ≤ n`). -/
theorem chiPrime_Hnk_spec {n k : ℕ} (hn3 : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ H : LinearHypergraph (Fin n), IsHnk n k H ∧
      (∀ H' : LinearHypergraph (Fin n), IsHnk n k H' → chiPrime H' = hnkChiPrimeFormula n k) := by
  refine ⟨Hnk n k hk hkn, rfl, fun H' hH' => ?_⟩
  have hEq : H' = Hnk n k hk hkn := LinearHypergraph.ext hH'
  rw [hEq]
  exact chiPrime_Hnk hn3 hk hkn

/-- Pure-spec Corollary 7 (`chiPrime_Hnk_odd_boundary_jump_three_spec`): universal `+3` jump
across consecutive odd orders `n = k(k - 2) + 2 → k(k - 2) + 4` for all odd `k ≥ 3`. -/
theorem chiPrime_Hnk_odd_boundary_jump_three_spec {k : ℕ} (hodd_k : Odd k) (hk3 : 3 ≤ k) :
    ∃ (H₁ : LinearHypergraph (Fin (k * (k - 2) + 2)))
      (H₂ : LinearHypergraph (Fin (k * (k - 2) + 4))),
      IsHnk (k * (k - 2) + 2) k H₁ ∧
      IsHnk (k * (k - 2) + 4) k H₂ ∧
      chiPrime H₁ = k * (k - 2) + 1 ∧
      chiPrime H₂ = k * (k - 2) + 4 ∧
      chiPrime H₂ - chiPrime H₁ = 3 := by
  have hk_lt := k_lt_quad_add_two hk3
  refine ⟨Hnk (k * (k - 2) + 2) k (by omega) (le_of_lt hk_lt),
    Hnk (k * (k - 2) + 4) k (by omega) (by omega),
    rfl, rfl,
    chiPrime_Hnk_odd_gap_max hodd_k hk3,
    chiPrime_Hnk_odd_jump_min hodd_k hk3,
    chiPrime_Hnk_odd_boundary_jump_three hodd_k hk3⟩

theorem disjoint4Blocks_eq_edges {m n : ℕ} (h4m : 4 * m ≤ n) :
    disjoint4Blocks m n h4m = disjoint4BlockEdges m n := by
  unfold disjoint4Blocks disjoint4BlockEdges
  apply Finset.image_congr
  intro i _
  ext v
  simp only [mem_insert, mem_singleton, mem_filter, mem_univ, true_and, Fin.ext_iff]
  constructor <;> intro h <;> omega

/-- Pure-spec Proposition 9 (`disjoint4BlocksSpace_arbitrary_margin_spec`): infinite family
`D_{m, 8m+3}` (`m ≥ 2`) where odd-block extremality proves `8m + 3 ≤ chiPrime H` while KPS
Theorem 18 fails by unbounded margin `m - 1`. -/
theorem disjoint4BlocksSpace_arbitrary_margin_spec {m : ℕ} (hm2 : 2 ≤ m) :
    let n := 8 * m + 3
    ∃ H : LinearHypergraph (Fin n),
      IsDisjoint4BlocksSpace m n H ∧
      H.IsPairCovering ∧
      n ≤ chiPrime H ∧
      (∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.oddLargeEdges.card + 2 = 8 * m + 2 ∧
      (∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.largeEdges.card + 2 = 9 * m + 2 ∧
      ((∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.largeEdges.card + 2) - n = m - 1 := by
  intro n
  have h4m : 4 * m ≤ n := by dsimp only [n]; omega
  have hodd : Odd n := ⟨4 * m + 1, by dsimp only [n]; ring⟩
  let H := disjoint4BlocksSpace m n h4m
  have hIs : IsDisjoint4BlocksSpace m n H := by
    change disjoint4Blocks m n h4m ∪ uncoveredPairs (disjoint4Blocks m n h4m) =
      disjoint4BlockEdges m n ∪ uncoveredPairs (disjoint4BlockEdges m n)
    rw [disjoint4Blocks_eq_edges h4m]
  have hcov : H.IsPairCovering := completeLinearSpace_isPairCovering _ _ _
  have hsep := disjoint4BlocksSpace_thm2B_vs_kps18 (m := m) (n := n) hm2 hodd
    (by dsimp only [n]; omega) (by dsimp only [n]; omega)
  have hmarg := disjoint4BlocksSpace_arbitrary_margin hm2
  exact ⟨H, hIs, hcov, hmarg.1, hsep.1, hsep.2.1, hmarg.2⟩

/-- Pure-spec Theorem 10 (`two_stage_palette_disjoint_obstruction_general_spec`): for every
`k ≥ 3` and every odd `n ≥ k(k - 1) + 2`, the single-block space `H_{n, k}` satisfies
`χ'(E_{≥ 3}) + χ'(G_2) = n + 1` and admits no palette-disjoint two-stage `n`-coloring. -/
theorem two_stage_palette_disjoint_obstruction_general_spec {n k : ℕ}
    (hodd : Odd n) (hk3 : 3 ≤ k) (hbound : k * (k - 1) + 2 ≤ n) :
    ∃ H : LinearHypergraph (Fin n), IsHnk n k H ∧
      chiPrime H.largeSubhypergraph + chiPrime H.twoEdgeShadow = n + 1 ∧
      (∀ {c : ℕ} (col : H.edges → Fin c),
        IsPaletteDisjointTwoStageColoring H c col → n + 1 ≤ c) ∧
      ¬ ∃ col : H.edges → Fin n, IsPaletteDisjointTwoStageColoring H n col := by
  have hk_le := k_le_of_overfull_bound hk3 hbound
  have hobs := two_stage_palette_disjoint_obstruction_general hodd hk3 hbound
  exact ⟨Hnk n k (by omega) hk_le, rfl, hobs.1, hobs.2.1, hobs.2.2⟩

/-- Pure-spec dual certificate for `H_{19, 4 ∩ 4}` (`chiPrime = 19`). -/
theorem chiPrime_H19_4cap4_spec :
    ∃ H : LinearHypergraph (Fin 19), IsH19_4cap4 H ∧ H.IsPairCovering ∧ chiPrime H = 19 := by
  have hblk : (H19_4cap4_blocks.map List.toFinset).toFinset = h19_4cap4BlockEdges := by decide
  refine ⟨H19_4cap4, ?_,
    spaceOfLargeBlocks_isPairCovering H19_4cap4_blocks checkLargeBlocks_H19_4cap4,
    chiPrime_H19_4cap4⟩
  change (H19_4cap4_blocks.map List.toFinset).toFinset ∪
      uncoveredPairs (H19_4cap4_blocks.map List.toFinset).toFinset =
    h19_4cap4BlockEdges ∪ uncoveredPairs h19_4cap4BlockEdges
  rw [hblk]

/-- Pure-spec dual certificate for `H_{19, 4 ⊄ 4}` (`D_{2, 19}`, `chiPrime = 19`). -/
theorem chiPrime_H19_4disj4_spec :
    ∃ H : LinearHypergraph (Fin 19), IsDisjoint4BlocksSpace 2 19 H ∧
      H.IsPairCovering ∧ chiPrime H = 19 := by
  have hblk : (H19_4disj4_blocks.map List.toFinset).toFinset = disjoint4BlockEdges 2 19 := by decide
  refine ⟨H19_4disj4, ?_,
    spaceOfLargeBlocks_isPairCovering H19_4disj4_blocks checkLargeBlocks_H19_4disj4,
    chiPrime_H19_4disj4⟩
  change (H19_4disj4_blocks.map List.toFinset).toFinset ∪
      uncoveredPairs (H19_4disj4_blocks.map List.toFinset).toFinset =
    disjoint4BlockEdges 2 19 ∪ uncoveredPairs (disjoint4BlockEdges 2 19)
  rw [hblk]

end PureSpecWrappers

end ErdosFaberLovasz
