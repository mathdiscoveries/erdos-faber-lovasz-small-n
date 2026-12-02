/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosFaberLovasz.Basic

import Mathlib.Tactic

/-!
# Matching-Partition Capacity, $\mu_{\text{odd}}$ Extremality, and $n = 19$ Certification

Formalizes the matching-partition capacity bound, odd-block extremality threshold, and dual
certification at $n = 19$:
1. **Color-Class Disjointness & Odd-$n$ Parity Gap (`sum_card_le_pred_of_odd_disjoint_oddLarge`)**:
   Inside any single color class `M ⊆ H.edges`, hyperedges are pairwise vertex-disjoint, so
   `∑ e ∈ M, e.card ≤ n`. When `Odd n` and `M` contains NO odd-sized block of size `≥ 3`, every
   `e ∈ M` has even cardinality (`2` or even `≥ 4`), so `∑ e ∈ M, e.card` is even and hence
   `≤ n - 1` (leaving at least `1` uncovered vertex).
2. **Matching-Partition Capacity Bound (`matching_partition_capacity_bound`)**:
   Any proper `(n - 1)`-edge-coloring of a pair-covering linear hypergraph `H` on `n` vertices
   induces a partition `P : Fin (n - 1) → Finset (Finset V)` of `H.largeEdges` into pairwise
   vertex-disjoint matchings whose total pair-coverage capacity is at least `n.choose 2`.
3. **Universal Closed-Form Odd-Block Extremality Law (`odd_block_extremality_bound`)**:
   For **every** pair-covering linear hypergraph `H` on `Fintype.card V = n` (`Odd n`, `3 ≤ n`),
   if `n ≥ (∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.oddLargeEdges.card + 2`, then
   `¬ EdgeColorable H (n - 1)` (hence `n ≤ chiPrime H`), strictly dominating Kirchweger–Peitl–Szeider
   (SAT 2023) Theorem 18 whenever `H` contains at least one even block of size `≥ 4`
   (`odd_block_strictly_dominates_kps18`).
4. **Dual Certification at $n = 19$ (`chiPrime_H19_4cap4` & `chiPrime_H19_4disj4`)**:
   Certifies `χ'(H_{19, 4∩4}) = 19` and `χ'(H_{19, 4⊔4}) = 19` from both below (via
   `odd_block_extremality_bound` with threshold `18 ≤ 19`, whereas KPS Theorem 18 gives `20 > 19`
   and fails) and above (via explicit pure-kernel verified 19-edge-colorings).

Generated and checked by AI systems.
-/

@[expose] public section

namespace ErdosFaberLovasz

open Finset

section MatchingCapacity

variable {V : Type*} [DecidableEq V]

/-- Extract the color class `{e ∈ H.edges | c ⟨e, he⟩ = j}` as a `Finset (Finset V)`. -/
def subtypeColorClass (H : LinearHypergraph V) {k : ℕ} (c : H.edges → Fin k) (j : Fin k) :
    Finset (Finset V) :=
  H.edges.attach.filter (fun e => c e = j) |>.image Subtype.val

theorem subtypeColorClass_subset (H : LinearHypergraph V) {k : ℕ} (c : H.edges → Fin k)
    (j : Fin k) : subtypeColorClass H c j ⊆ H.edges := by
  intro e he
  simp only [subtypeColorClass, mem_image, mem_filter, mem_attach, true_and] at he
  rcases he with ⟨⟨e', he'⟩, _, rfl⟩
  exact he'

theorem mem_subtypeColorClass_iff (H : LinearHypergraph V) {k : ℕ} (c : H.edges → Fin k)
    (j : Fin k) {e : Finset V} :
    e ∈ subtypeColorClass H c j ↔ ∃ he : e ∈ H.edges, c ⟨e, he⟩ = j := by
  simp only [subtypeColorClass, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨e', he', hce, rfl⟩
    exact ⟨he', hce⟩
  · rintro ⟨he, hce⟩
    exact ⟨e, he, hce, rfl⟩

theorem pairwiseDisjoint_subtypeColorClass {H : LinearHypergraph V} {k : ℕ}
    {c : H.edges → Fin k} (hc : IsSubtypeEdgeColoring H k c) (j : Fin k) :
    (subtypeColorClass H c j : Set (Finset V)).PairwiseDisjoint id := by
  intro e₁ he₁ e₂ he₂ hne
  rw [mem_coe, mem_subtypeColorClass_iff] at he₁ he₂
  rcases he₁ with ⟨h1, hc1⟩
  rcases he₂ with ⟨h2, hc2⟩
  rw [Function.onFun, id_eq, id_eq, disjoint_left]
  intro v hv1 hv2
  exact hc ⟨e₁, h1⟩ ⟨e₂, h2⟩ hne ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩ (hc1.trans hc2.symm)

theorem disjoint_subtypeColorClass_of_ne (H : LinearHypergraph V) {k : ℕ}
    (c : H.edges → Fin k) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) :
    Disjoint (subtypeColorClass H c j₁) (subtypeColorClass H c j₂) := by
  rw [disjoint_left]
  intro e he1 he2
  rw [mem_subtypeColorClass_iff] at he1 he2
  rcases he1 with ⟨h1, hc1⟩
  rcases he2 with ⟨_, hc2⟩
  exact hne (hc1.symm.trans hc2)

theorem biUnion_subtypeColorClass (H : LinearHypergraph V) {k : ℕ} (c : H.edges → Fin k) :
    (univ : Finset (Fin k)).biUnion (subtypeColorClass H c) = H.edges := by
  ext e
  simp only [mem_biUnion, mem_univ, true_and, mem_subtypeColorClass_iff]
  exact ⟨fun ⟨_, he, _⟩ => he, fun he => ⟨c ⟨e, he⟩, he, rfl⟩⟩

/-- Vertex-disjoint hyperedges on a finite vertex set `V` have total cardinality `≤ |V|`. -/
theorem sum_card_le_fintype_card [Fintype V] {M : Finset (Finset V)}
    (hdisj : (M : Set (Finset V)).PairwiseDisjoint id) :
    (∑ e ∈ M, e.card) ≤ Fintype.card V := by
  calc ∑ e ∈ M, e.card
      = (M.biUnion id).card := (card_biUnion hdisj).symm
    _ ≤ (univ : Finset V).card := card_le_card (subset_univ _)
    _ = Fintype.card V := card_univ

/-- Every hyperedge in `H.edges` avoiding `H.oddLargeEdges` has even cardinality. -/
theorem even_card_of_mem_edges_of_notMem_oddLarge {H : LinearHypergraph V} {e : Finset V}
    (he : e ∈ H.edges) (hnot : e ∉ H.oddLargeEdges) : Even e.card := by
  have h2 := H.rank_ge_two e he
  by_cases h3 : 3 ≤ e.card
  · rw [← Nat.not_odd_iff_even]
    intro hodd
    exact hnot (mem_filter.mpr ⟨he, h3, hodd⟩)
  · have heq : e.card = 2 := by omega
    rw [heq]
    exact even_two

/-- If `M ⊆ H.edges` contains no odd block of size `≥ 3`, then `∑ e ∈ M, e.card` is even. -/
theorem even_sum_card_of_disjoint_oddLarge {H : LinearHypergraph V} {M : Finset (Finset V)}
    (hM : M ⊆ H.edges) (hdisj : Disjoint M H.oddLargeEdges) :
    Even (∑ e ∈ M, e.card) := by
  induction M using Finset.induction with
  | empty => simp
  | insert e s hes ih =>
    rw [sum_insert hes]
    have heH : e ∈ H.edges := hM (mem_insert_self e s)
    have heNot : e ∉ H.oddLargeEdges :=
      disjoint_left.mp hdisj (mem_insert_self e s)
    have hsSub : s ⊆ H.edges := Subset.trans (subset_insert e s) hM
    have hsDisj : Disjoint s H.oddLargeEdges :=
      disjoint_of_subset_left (subset_insert e s) hdisj
    exact (even_card_of_mem_edges_of_notMem_oddLarge heH heNot).add (ih hsSub hsDisj)

/-- **Odd-$n$ Parity Gap**: on odd `|V| = n`, any pairwise vertex-disjoint family `M ⊆ H.edges`
avoiding `H.oddLargeEdges` satisfies `(∑ e ∈ M, e.card) + 1 ≤ n` (missing `≥ 1` vertex). -/
theorem sum_card_le_pred_of_odd_disjoint_oddLarge [Fintype V] {H : LinearHypergraph V}
    {M : Finset (Finset V)} (hodd : Odd (Fintype.card V))
    (hM : M ⊆ H.edges) (hpw : (M : Set (Finset V)).PairwiseDisjoint id)
    (hno_odd : Disjoint M H.oddLargeEdges) :
    (∑ e ∈ M, e.card) + 1 ≤ Fintype.card V := by
  have hle := sum_card_le_fintype_card hpw
  have heven := even_sum_card_of_disjoint_oddLarge hM hno_odd
  have hne : ∑ e ∈ M, e.card ≠ Fintype.card V := by
    intro heq
    rw [heq] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  omega

/-- Pair-coverage capacity of a `≥ 3`-block matching `B` on `n` vertices. -/
def matchingBlockCap (n : ℕ) (B : Finset (Finset V)) : ℕ :=
  (∑ e ∈ B, e.card.choose 2) + (n - ∑ e ∈ B, e.card) / 2

/-- Single color-class capacity bound: if `M ⊆ H.edges` is pairwise vertex-disjoint on `|V| = n`,
the pairs covered by `M` are bounded by `matchingBlockCap n (M ∩ H.largeEdges)`. -/
theorem single_colorClass_pair_capacity [Fintype V] {H : LinearHypergraph V}
    {M : Finset (Finset V)} (hM : M ⊆ H.edges)
    (hpw : (M : Set (Finset V)).PairwiseDisjoint id) :
    (∑ e ∈ M, e.card.choose 2) ≤ matchingBlockCap (Fintype.card V) (M ∩ H.largeEdges) := by
  let B := M ∩ H.largeEdges
  let T := M \ B
  have hsplit : M = B ∪ T := by
    ext x
    simp only [B, T, mem_union, mem_inter, mem_sdiff]
    tauto
  have hdisjBT : Disjoint B T := disjoint_sdiff_self_right
  have hT_two : ∀ e ∈ T, e.card = 2 := by
    intro e he
    rw [mem_sdiff, mem_inter] at he
    have h2 := H.rank_ge_two e (hM he.1)
    have hnot3 : ¬ (3 ≤ e.card) := fun h3 => he.2 ⟨he.1, mem_filter.mpr ⟨hM he.1, h3⟩⟩
    omega
  have hsum_card : (∑ e ∈ B, e.card) + 2 * T.card ≤ Fintype.card V := by
    have htot := sum_card_le_fintype_card hpw
    rw [hsplit, sum_union hdisjBT] at htot
    have hTsum : ∑ e ∈ T, e.card = 2 * T.card := by
      calc ∑ e ∈ T, e.card = ∑ _e ∈ T, 2 := sum_congr rfl fun e he => hT_two e he
        _ = T.card * 2 := by simp
        _ = 2 * T.card := Nat.mul_comm _ _
    omega
  have hT_choose : ∑ e ∈ T, e.card.choose 2 = T.card := by
    calc ∑ e ∈ T, e.card.choose 2
        = ∑ _e ∈ T, 1 := sum_congr rfl fun e he => by rw [hT_two e he]; decide
      _ = T.card := by simp
  conv_lhs => rw [hsplit, sum_union hdisjBT, hT_choose]
  unfold matchingBlockCap
  change (∑ e ∈ B, e.card.choose 2) + T.card ≤
    (∑ e ∈ B, e.card.choose 2) + (Fintype.card V - ∑ e ∈ B, e.card) / 2
  omega

/-- **Theorem 2B(1) (`matching_partition_capacity_bound`)**: Every proper `(n - 1)`-edge-coloring
of a pair-covering linear hypergraph `H` on `n` vertices partitions `H.largeEdges` into `n - 1`
matchings `P j` (`j : Fin (n - 1)`) whose total capacity is at least `n.choose 2`. -/
theorem matching_partition_capacity_bound [Fintype V] (H : LinearHypergraph V)
    (hcov : H.IsPairCovering) {n : ℕ} (hn : Fintype.card V = n)
    (hcol : EdgeColorable H (n - 1)) :
    ∃ P : Fin (n - 1) → Finset (Finset V),
      (∀ j, P j ⊆ H.largeEdges ∧ (P j : Set (Finset V)).PairwiseDisjoint id) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
      (univ.biUnion P = H.largeEdges) ∧
      n.choose 2 ≤ ∑ j : Fin (n - 1), matchingBlockCap n (P j) := by
  rcases hcol with ⟨c, hc⟩
  let P : Fin (n - 1) → Finset (Finset V) := fun j => subtypeColorClass H c j ∩ H.largeEdges
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨inter_subset_right, ?_⟩
    exact (pairwiseDisjoint_subtypeColorClass hc j).subset inter_subset_left
  · intro j₁ j₂ hne
    exact Disjoint.mono inter_subset_left inter_subset_left
      (disjoint_subtypeColorClass_of_ne H c hne)
  · ext e
    simp only [P, mem_biUnion, mem_univ, true_and, mem_inter]
    constructor
    · rintro ⟨_, _, heL⟩; exact heL
    · intro heL
      have he : e ∈ H.edges := (mem_filter.mp heL).1
      exact ⟨c ⟨e, he⟩, (mem_subtypeColorClass_iff H c _).mpr ⟨he, rfl⟩, heL⟩
  · have hpair := (H.isPairCovering_iff_sum_choose_two_eq.mp hcov)
    rw [hn] at hpair
    rw [← hpair, ← biUnion_subtypeColorClass H c, sum_biUnion]
    · refine sum_le_sum fun j _ => ?_
      have hsub := subtypeColorClass_subset H c j
      have hpw := pairwiseDisjoint_subtypeColorClass hc j
      simpa [P, hn] using single_colorClass_pair_capacity hsub hpw
    · intro j₁ _ j₂ _ hne
      exact disjoint_subtypeColorClass_of_ne H c hne

/-- Exact identity `2 * m.choose 2 = m * (m - 2) + m` for all `m ≥ 2`. -/
theorem two_mul_choose_two_eq_bonus_add {m : ℕ} (hm : 2 ≤ m) :
    2 * m.choose 2 = m * (m - 2) + m := by
  rw [Nat.choose_two_right]
  have hdiv : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]
      ring
  have h1 : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' hdiv
  rw [h1]
  have h2 : m - 1 = (m - 2) + 1 := by omega
  rw [h2, Nat.mul_add, Nat.mul_one]

/-- Unified per-color-class odd-$n$ capacity bound: for any vertex-disjoint `M ⊆ H.edges` on odd
`n ≥ 3`, `2 * ∑ e ∈ M, e.card.choose 2 ≤ (∑ e ∈ M ∩ H.largeEdges, e.card * (e.card - 2)) + (n - 1) + (M ∩ H.oddLargeEdges).card`. -/
theorem two_mul_colorClass_pairs_le [Fintype V] {H : LinearHypergraph V}
    {M : Finset (Finset V)} (hodd : Odd (Fintype.card V)) (hn3 : 3 ≤ Fintype.card V)
    (hM : M ⊆ H.edges) (hpw : (M : Set (Finset V)).PairwiseDisjoint id) :
    2 * (∑ e ∈ M, e.card.choose 2) ≤
      (∑ e ∈ M ∩ H.largeEdges, e.card * (e.card - 2)) +
      (Fintype.card V - 1) + (M ∩ H.oddLargeEdges).card := by
  have hident : 2 * (∑ e ∈ M, e.card.choose 2) =
      (∑ e ∈ M ∩ H.largeEdges, e.card * (e.card - 2)) + (∑ e ∈ M, e.card) := by
    rw [mul_sum]
    have hsplit : ∑ e ∈ M, (e.card * (e.card - 2) + e.card) =
        (∑ e ∈ M, e.card * (e.card - 2)) + (∑ e ∈ M, e.card) := sum_add_distrib
    have hlhs : ∑ e ∈ M, 2 * e.card.choose 2 = ∑ e ∈ M, (e.card * (e.card - 2) + e.card) :=
      sum_congr rfl fun e he => two_mul_choose_two_eq_bonus_add (H.rank_ge_two e (hM he))
    rw [hlhs, hsplit]
    congr 1
    symm
    apply sum_subset inter_subset_left
    intro e heM heNot
    rw [mem_inter] at heNot
    have h2 := H.rank_ge_two e (hM heM)
    have hnot3 : ¬ (3 ≤ e.card) := fun h3 => heNot ⟨heM, mem_filter.mpr ⟨hM heM, h3⟩⟩
    have heq2 : e.card = 2 := by omega
    simp [heq2]
  rw [hident]
  by_cases hemp : (M ∩ H.oddLargeEdges) = ∅
  · have hdisj : Disjoint M H.oddLargeEdges := disjoint_iff_inter_eq_empty.mpr hemp
    have hpred := sum_card_le_pred_of_odd_disjoint_oddLarge hodd hM hpw hdisj
    rw [hemp, card_empty]
    omega
  · have hpos : 1 ≤ (M ∩ H.oddLargeEdges).card :=
      Nat.succ_le_of_lt (card_pos.mpr (nonempty_iff_ne_empty.mpr hemp))
    have hle := sum_card_le_fintype_card hpw
    omega

/-- **Theorem 2B(2) (`odd_block_extremality_bound`)**: Universal all-$n$ closed-form odd-block
parity lower bound. For **any** pair-covering linear hypergraph `H` on `Fintype.card V = n`
(`Odd n`, `3 ≤ n`), if `n ≥ ∑_{e ∈ E_{≥ 3}} |e|(|e| - 2) + |E_{≥ 3, odd}| + 2`, then `H` is
**not** `(n - 1)`-edge-colorable (`χ'(H) ≥ n`). -/
theorem odd_block_extremality_bound [Fintype V] (H : LinearHypergraph V)
    (hcov : H.IsPairCovering) {n : ℕ} (hn : Fintype.card V = n)
    (hodd : Odd n) (hn3 : 3 ≤ n)
    (hbound : (∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.oddLargeEdges.card + 2 ≤ n) :
    ¬ EdgeColorable H (n - 1) := by
  rintro ⟨c, hc⟩
  have hoddV : Odd (Fintype.card V) := hn ▸ hodd
  have hn3V : 3 ≤ Fintype.card V := hn ▸ hn3
  have hpair_eq : 2 * (∑ e ∈ H.edges, e.card.choose 2) = n * (n - 1) := by
    rw [(H.isPairCovering_iff_sum_choose_two_eq.mp hcov), hn,
      two_mul_choose_two_eq_bonus_add (by omega : 2 ≤ n)]
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1, Nat.mul_add, Nat.mul_one]
  have hpart := biUnion_subtypeColorClass H c
  have hdisj_cls : ∀ j₁ ∈ (univ : Finset (Fin (n - 1))), ∀ j₂ ∈ (univ : Finset (Fin (n - 1))),
      j₁ ≠ j₂ → Disjoint (subtypeColorClass H c j₁) (subtypeColorClass H c j₂) :=
    fun _ _ _ _ hne => disjoint_subtypeColorClass_of_ne H c hne
  have hsum_lhs : n * (n - 1) =
      ∑ j : Fin (n - 1), 2 * (∑ e ∈ subtypeColorClass H c j, e.card.choose 2) := by
    rw [← hpair_eq, ← hpart, sum_biUnion hdisj_cls, mul_sum]
  have hsum_le :
      ∑ j : Fin (n - 1), 2 * (∑ e ∈ subtypeColorClass H c j, e.card.choose 2) ≤
      ∑ j : Fin (n - 1),
        ((∑ e ∈ subtypeColorClass H c j ∩ H.largeEdges, e.card * (e.card - 2)) +
         (n - 1) + (subtypeColorClass H c j ∩ H.oddLargeEdges).card) := by
    refine sum_le_sum fun j _ => ?_
    have := two_mul_colorClass_pairs_le hoddV hn3V (subtypeColorClass_subset H c j)
      (pairwiseDisjoint_subtypeColorClass hc j)
    rwa [hn] at this
  have hpart_large :
      (univ : Finset (Fin (n - 1))).biUnion (fun j => subtypeColorClass H c j ∩ H.largeEdges) =
        H.largeEdges := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    refine ⟨fun ⟨_, _, heL⟩ => heL, fun heL => ?_⟩
    have he : e ∈ H.edges := (mem_filter.mp heL).1
    exact ⟨c ⟨e, he⟩, (mem_subtypeColorClass_iff H c _).mpr ⟨he, rfl⟩, heL⟩
  have hpart_odd :
      (univ : Finset (Fin (n - 1))).biUnion (fun j => subtypeColorClass H c j ∩ H.oddLargeEdges) =
        H.oddLargeEdges := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    refine ⟨fun ⟨_, _, heO⟩ => heO, fun heO => ?_⟩
    have he : e ∈ H.edges := (mem_filter.mp heO).1
    exact ⟨c ⟨e, he⟩, (mem_subtypeColorClass_iff H c _).mpr ⟨he, rfl⟩, heO⟩
  have hbonus_eq :
      (∑ j : Fin (n - 1), ∑ e ∈ subtypeColorClass H c j ∩ H.largeEdges, e.card * (e.card - 2)) =
        ∑ e ∈ H.largeEdges, e.card * (e.card - 2) := by
    conv_rhs => rw [← hpart_large]
    symm
    apply sum_biUnion
    intro j₁ _ j₂ _ hne
    exact Disjoint.mono inter_subset_left inter_subset_left
      (disjoint_subtypeColorClass_of_ne H c hne)
  have hodd_eq :
      (∑ j : Fin (n - 1), (subtypeColorClass H c j ∩ H.oddLargeEdges).card) =
        H.oddLargeEdges.card := by
    conv_rhs => rw [← hpart_odd]
    symm
    apply card_biUnion
    intro j₁ _ j₂ _ hne
    exact Disjoint.mono inter_subset_left inter_subset_left
      (disjoint_subtypeColorClass_of_ne H c hne)
  have hrhs :
      (∑ j : Fin (n - 1),
        ((∑ e ∈ subtypeColorClass H c j ∩ H.largeEdges, e.card * (e.card - 2)) +
         (n - 1) + (subtypeColorClass H c j ∩ H.oddLargeEdges).card)) =
      (∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + (n - 1) * (n - 1) + H.oddLargeEdges.card := by
    simp only [sum_add_distrib, hbonus_eq, hodd_eq, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [ ← hsum_lhs, hrhs ] at hsum_le
  have hcancel : n * (n - 1) = (n - 1) * (n - 1) + (n - 1) := by
    have hn_succ : (n - 1) + 1 = n := by omega
    calc n * (n - 1) = ((n - 1) + 1) * (n - 1) := by rw [hn_succ]
      _ = (n - 1) * (n - 1) + (n - 1) := by ring
  omega

/-- Chromatic-index corollary of Theorem 2B(2): `n ≤ chiPrime H`. -/
theorem chiPrime_ge_of_odd_block_bound [Fintype V] (H : LinearHypergraph V)
    (hcov : H.IsPairCovering) {n : ℕ} (hn : Fintype.card V = n)
    (hodd : Odd n) (hn3 : 3 ≤ n)
    (hbound : (∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.oddLargeEdges.card + 2 ≤ n) :
    n ≤ chiPrime H := by
  have hnot := odd_block_extremality_bound H hcov hn hodd hn3 hbound
  have hlt : n - 1 < chiPrime H := (lt_chiPrime_iff H (n - 1)).mpr hnot
  omega

/-- Strict dominance over KPS (SAT 2023) Theorem 18 whenever `H` contains at least one even-sized
block of size `≥ 4` (`e ∈ H.largeEdges` with `Even e.card`). -/
theorem odd_block_strictly_dominates_kps18 (H : LinearHypergraph V)
    {e : Finset V} (he : e ∈ H.largeEdges) (heven : Even e.card) :
    (∑ f ∈ H.largeEdges, f.card * (f.card - 2)) + H.oddLargeEdges.card + 2 <
      (∑ f ∈ H.largeEdges, f.card * (f.card - 2)) + H.largeEdges.card + 2 := by
  have hsub : H.oddLargeEdges ⊆ H.largeEdges := by
    intro f hf
    rw [LinearHypergraph.oddLargeEdges, mem_filter] at hf
    exact mem_filter.mpr ⟨hf.1, hf.2.1⟩
  have hnot : e ∉ H.oddLargeEdges := by
    intro heO
    rw [LinearHypergraph.oddLargeEdges, mem_filter] at heO
    exact (Nat.not_even_iff_odd.mpr heO.2.2) heven
  have hlt : H.oddLargeEdges.card < H.largeEdges.card :=
    card_lt_card ⟨hsub, fun hsup => hnot (hsup he)⟩
  omega

end MatchingCapacity

/-! ### Dual Certification at $n = 19$: `H19_4cap4` and `H19_4disj4` -/

section DualCertN19

/-- Pure `List` check that `blocks` is a linear family of `≥ 3`-blocks. -/
def checkLargeBlocks {V : Type*} [DecidableEq V] (blocks : List (List V)) : Bool :=
  (blocks.all fun b => decide b.Nodup && decide (3 ≤ b.length)) &&
  (List.finRange blocks.length).all fun i =>
    (List.finRange blocks.length).all fun j =>
      if i == j then true
      else decide (((blocks[i.1]).filter (fun x => decide (x ∈ blocks[j.1]))).length ≤ 1)

theorem checkLinearList_of_checkLargeBlocks {V : Type*} [DecidableEq V]
    {blocks : List (List V)} (hb : checkLargeBlocks blocks = true) :
    checkLinearList blocks = true := by
  simp only [checkLargeBlocks, checkLinearList, Bool.and_eq_true, List.all_eq_true] at hb ⊢
  refine ⟨fun b hmem => ?_, hb.2⟩
  have h1 := hb.1 b hmem
  have hnd : b.Nodup := of_decide_eq_true h1.1
  have h3 : 3 ≤ b.length := of_decide_eq_true h1.2
  exact ⟨decide_eq_true hnd, decide_eq_true (by omega)⟩

theorem mkOfList_rank_ge_three_of_checkLargeBlocks {V : Type*} [DecidableEq V]
    {blocks : List (List V)} (hb : checkLargeBlocks blocks = true) :
    ∀ e ∈ (mkOfList blocks (checkLinearList_of_checkLargeBlocks hb)).edges, 3 ≤ e.card := by
  intro e he
  change e ∈ (blocks.map List.toFinset).toFinset at he
  rw [List.mem_toFinset, List.mem_map] at he
  rcases he with ⟨b, hbmem, rfl⟩
  simp only [checkLargeBlocks, Bool.and_eq_true, List.all_eq_true] at hb
  have h1 := hb.1 b hbmem
  rw [b.toFinset_card_of_nodup (of_decide_eq_true h1.1)]
  exact of_decide_eq_true h1.2

/-- Complete a validated list of `≥ 3`-blocks into a linear space on `[Fintype V]`. -/
def spaceOfLargeBlocks {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : List (List V)) (hb : checkLargeBlocks blocks = true) : LinearHypergraph V :=
  let H0 := mkOfList blocks (checkLinearList_of_checkLargeBlocks hb)
  completeLinearSpace H0.edges (mkOfList_rank_ge_three_of_checkLargeBlocks hb) H0.linear

theorem spaceOfLargeBlocks_isPairCovering {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : List (List V)) (hb : checkLargeBlocks blocks = true) :
    (spaceOfLargeBlocks blocks hb).IsPairCovering := by
  unfold spaceOfLargeBlocks
  exact completeLinearSpace_isPairCovering _ _ _

theorem spaceOfLargeBlocks_largeEdges {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : List (List V)) (hb : checkLargeBlocks blocks = true) :
    (spaceOfLargeBlocks blocks hb).largeEdges = (blocks.map List.toFinset).toFinset := by
  unfold spaceOfLargeBlocks
  exact completeLinearSpace_largeEdges _ _ _

theorem spaceOfLargeBlocks_bonus_sum {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : List (List V)) (hb : checkLargeBlocks blocks = true) :
    (∑ e ∈ (spaceOfLargeBlocks blocks hb).largeEdges, e.card * (e.card - 2)) =
      (blocks.map (fun b => b.length * (b.length - 2))).sum := by
  rw [spaceOfLargeBlocks_largeEdges]
  have hnd := mkOfList_nodup_toFinset blocks (checkLinearList_of_checkLargeBlocks hb)
  rw [List.sum_toFinset _ hnd, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b hbmem
  simp only [Function.comp_apply]
  simp only [checkLargeBlocks, Bool.and_eq_true, List.all_eq_true] at hb
  have h1 := hb.1 b hbmem
  rw [b.toFinset_card_of_nodup (of_decide_eq_true h1.1)]

theorem spaceOfLargeBlocks_oddLarge_empty {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : List (List V)) (hb : checkLargeBlocks blocks = true)
    (heven : blocks.all (fun b => decide (b.length % 2 = 0)) = true) :
    (spaceOfLargeBlocks blocks hb).oddLargeEdges = ∅ := by
  rw [spaceOfLargeBlocks, completeLinearSpace_oddLargeEdges, eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_filter] at he
  rcases he with ⟨heB, hodd⟩
  change e ∈ (blocks.map List.toFinset).toFinset at heB
  rw [List.mem_toFinset, List.mem_map] at heB
  rcases heB with ⟨b, hbmem, rfl⟩
  simp only [checkLargeBlocks, Bool.and_eq_true, List.all_eq_true] at hb
  have h1 := hb.1 b hbmem
  simp only [List.all_eq_true, decide_eq_true_eq] at heven
  have hmod := heven b hbmem
  rw [b.toFinset_card_of_nodup (of_decide_eq_true h1.1)] at hodd
  rcases hodd with ⟨m, hm⟩
  omega

/-- Fast pure `List`/`Fin` checker for an explicit `k`-edge-coloring of `spaceOfLargeBlocks`
given by `blockCols` on `blocks` and a symmetric `n × n` matrix `mat` on uncovered 2-edges. -/
def checkSpaceMatrixColoring (n k : ℕ) (blocks : List (List (Fin n)))
    (blockCols : List (Fin k)) (mat : List (List (Fin k))) : Bool :=
  if hbc : blockCols.length = blocks.length then
    if hmr : mat.length = n then
      if hmc : (List.finRange n).all (fun u => decide ((mat[u.1]'(by omega)).length = n)) then
        let getMat : Fin n → Fin n → Fin k := fun u v =>
          have hrow : (mat[u.1]'(by omega)).length = n := by
            have hall := List.all_eq_true.mp hmc u (List.mem_finRange u)
            exact of_decide_eq_true hall
          (mat[u.1]'(by omega))[v.1]'(by omega)
        ((List.finRange n).all fun u =>
          (List.finRange n).all fun v => decide (getMat u v = getMat v u)) &&
        ((List.finRange n).all fun v =>
          let incBlocks := ((List.finRange blocks.length).filter
            (fun i => decide (v ∈ blocks[i.1]))).map (fun i => blockCols[i.1]'(by omega))
          let incPairs := ((List.finRange n).filter (fun u =>
            decide (u ≠ v) && blocks.all (fun b => !(decide (v ∈ b) && decide (u ∈ b))))).map
            (fun u => getMat v u)
          decide (incBlocks ++ incPairs).Nodup)
      else false
    else false
  else false

theorem injOn_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (h : (l.map f).Nodup) : ∀ ⦃x⦄, x ∈ l → ∀ ⦃y⦄, y ∈ l → f x = f y → x = y := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a tl ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro x hx y hy hfxy
    rcases List.mem_cons.mp hx with rfl | hxtl <;>
    rcases List.mem_cons.mp hy with rfl | hytl
    · rfl
    · exfalso; exact h.1 (hfxy ▸ List.mem_map_of_mem hytl)
    · exfalso; exact h.1 (hfxy.symm ▸ List.mem_map_of_mem hxtl)
    · exact ih h.2 hxtl hytl hfxy

theorem edgeColorable_spaceOfLargeBlocks_of_matrix {n k : ℕ} (hk : 0 < k)
    (blocks : List (List (Fin n))) (hb : checkLargeBlocks blocks = true)
    (blockCols : List (Fin k)) (mat : List (List (Fin k)))
    (hchk : checkSpaceMatrixColoring n k blocks blockCols mat = true) :
    EdgeColorable (spaceOfLargeBlocks blocks hb) k := by
  unfold checkSpaceMatrixColoring at hchk
  split_ifs at hchk with hbc hmr hmc
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hsym_all, hnodup_all⟩
  let getMat : Fin n → Fin n → Fin k := fun u v =>
    have hrow : (mat[u.1]'(by omega)).length = n :=
      of_decide_eq_true (List.all_eq_true.mp hmc u (List.mem_finRange u))
    (mat[u.1]'(by omega))[v.1]'(by omega)
  have hsym : ∀ u v : Fin n, getMat u v = getMat v u := by
    intro u v
    have h1 := List.all_eq_true.mp hsym_all u (List.mem_finRange u)
    exact of_decide_eq_true (List.all_eq_true.mp h1 v (List.mem_finRange v))
  let colorFn : Finset (Fin n) → Fin k := fun e =>
    if h3 : 3 ≤ e.card then
      let idx := (blocks.map List.toFinset).idxOf e
      if hlt : idx < blocks.length then blockCols[idx]'(by omega) else ⟨0, hk⟩
    else
      match (List.finRange n).filter (fun x => decide (x ∈ e)) with
      | u :: v :: _ => getMat u v
      | _ => ⟨0, hk⟩
  apply IsEdgeColoring.edgeColorable (c := colorFn)
  intro e he f hf hne ⟨v, hv⟩
  rw [mem_inter] at hv
  have hnodup_v :
      (let incBlocks := ((List.finRange blocks.length).filter
        (fun i => decide (v ∈ blocks[i.1]))).map (fun i => blockCols[i.1]'(by omega))
       let incPairs := ((List.finRange n).filter (fun u =>
        decide (u ≠ v) && blocks.all (fun b => !(decide (v ∈ b) && decide (u ∈ b))))).map
        (fun u => getMat v u)
       (incBlocks ++ incPairs).Nodup) :=
    of_decide_eq_true (List.all_eq_true.mp hnodup_all v (List.mem_finRange v))
  dsimp only at hnodup_v
  rw [List.nodup_append] at hnodup_v
  rcases hnodup_v with ⟨hnd_blk, hnd_pair, hdisj_bp⟩
  have char_edge : ∀ g ∈ (spaceOfLargeBlocks blocks hb).edges, v ∈ g →
      (3 ≤ g.card ∧ ∃ i : Fin blocks.length, blocks[i.1].toFinset = g ∧
        v ∈ blocks[i.1] ∧ colorFn g = blockCols[i.1]'(by omega)) ∨
      (g.card = 2 ∧ ∃ u : Fin n, u ≠ v ∧ g = {u, v} ∧
        (blocks.all (fun b => !(decide (v ∈ b) && decide (u ∈ b))) = true) ∧
        colorFn g = getMat v u) := by
    intro g hg hvg
    change g ∈ (blocks.map List.toFinset).toFinset ∪
      uncoveredPairs (blocks.map List.toFinset).toFinset at hg
    rcases mem_union.mp hg with hgB | hgP
    · left
      have h3g : 3 ≤ g.card :=
        mkOfList_rank_ge_three_of_checkLargeBlocks hb g hgB
      rw [List.mem_toFinset] at hgB
      let idx := (blocks.map List.toFinset).idxOf g
      have hidx_map : idx < (blocks.map List.toFinset).length := List.idxOf_lt_length_of_mem hgB
      have hidx : idx < blocks.length := by simpa using hidx_map
      have hget : blocks[idx].toFinset = g := by
        have h0 := List.getElem_idxOf hidx_map
        rw [List.getElem_map] at h0
        exact h0
      have hvb : v ∈ blocks[idx] := List.mem_toFinset.mp (hget.symm ▸ hvg)
      have hc : colorFn g = blockCols[idx]'(by omega) := by
        dsimp only [colorFn]
        simp only [h3g, idx, hidx, ↓reduceDIte]
      exact ⟨h3g, ⟨idx, hidx⟩, hget, hvb, hc⟩
    · right
      rw [mem_uncoveredPairs] at hgP
      rcases hgP with ⟨hcard2, huncov⟩
      rcases card_eq_two.mp hcard2 with ⟨a, b, hab, rfl⟩
      have hv_ab : v = a ∨ v = b := by simpa using hvg
      obtain ⟨u, huv, hguv⟩ : ∃ u : Fin n, u ≠ v ∧ ({a, b} : Finset (Fin n)) = {u, v} := by
        rcases hv_ab with rfl | rfl
        · exact ⟨b, hab.symm, by rw [pair_comm]⟩
        · exact ⟨a, hab, rfl⟩
      have hall_b : blocks.all (fun blk => !(decide (v ∈ blk) && decide (u ∈ blk))) = true := by
        rw [List.all_eq_true]
        intro blk hblk
        by_cases hvb : v ∈ blk <;> by_cases hub : u ∈ blk
        · exfalso
          apply huncov blk.toFinset
          · rw [List.mem_toFinset, List.mem_map]
            exact ⟨blk, hblk, rfl⟩
          · rw [hguv]
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact List.mem_toFinset.mpr hub
            · exact List.mem_toFinset.mpr hvb
        · simp [hvb, hub]
        · simp [hvb, hub]
        · simp [hvb, hub]
      have hfilt_len : ((List.finRange n).filter (fun x => decide (x ∈ ({u, v} : Finset (Fin n))))).length = 2 := by
        have hnd_f : ((List.finRange n).filter (fun x => decide (x ∈ ({u, v} : Finset (Fin n))))).Nodup :=
          (List.nodup_finRange n).filter _
        rw [← List.toFinset_card_of_nodup hnd_f]
        have heq_set : ((List.finRange n).filter (fun x => decide (x ∈ ({u, v} : Finset (Fin n))))).toFinset =
            ({u, v} : Finset (Fin n)) := by
          ext x
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq]
        rw [heq_set, card_pair huv]
      have hfilt_mem : ∀ x, x ∈ (List.finRange n).filter (fun x => decide (x ∈ ({u, v} : Finset (Fin n)))) ↔
          x = u ∨ x = v := by
        intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          mem_insert, mem_singleton]
      have hnd_f : ((List.finRange n).filter (fun x => decide (x ∈ ({u, v} : Finset (Fin n))))).Nodup :=
        (List.nodup_finRange n).filter _
      have hc : colorFn {a, b} = getMat v u := by
        rw [hguv]
        dsimp only [colorFn]
        have hnot3' : ¬ (3 ≤ ({u, v} : Finset (Fin n)).card) := by rw [card_pair huv]; omega
        simp only [hnot3', ↓reduceDIte]
        set Lf := (List.finRange n).filter (fun x => decide (x ∈ ({u, v} : Finset (Fin n))))
        match hLf : Lf with
        | [] => simp only [List.length_nil] at hfilt_len; omega
        | [_] => simp only [List.length_singleton] at hfilt_len; omega
        | x₁ :: x₂ :: rest =>
          have hrest : rest = [] := by
            simp only [List.length_cons] at hfilt_len
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hrest
          have hx1 : x₁ = u ∨ x₁ = v := (hfilt_mem x₁).mp List.mem_cons_self
          have hx2 : x₂ = u ∨ x₂ = v :=
            (hfilt_mem x₂).mp (List.mem_cons_of_mem x₁ List.mem_cons_self)
          have hxne : x₁ ≠ x₂ := by
            rw [List.nodup_cons] at hnd_f
            exact fun h0 => hnd_f.1 (by rw [h0]; exact List.mem_cons_self)
          rcases hx1 with hx1u | hx1v <;> rcases hx2 with hx2u | hx2v
          · exfalso; exact hxne (hx1u.trans hx2u.symm)
          · rw [hx1u, hx2v]; exact hsym u v
          · rw [hx1v, hx2u]
          · exfalso; exact hxne (hx1v.trans hx2v.symm)
      exact ⟨hcard2, u, huv, hguv, hall_b, hc⟩
  rcases char_edge e he hv.1 with ⟨_, i, hi_eq, hvi, hce⟩ | ⟨_, u₁, hu₁v, he_uv, hb₁, hce⟩ <;>
  rcases char_edge f hf hv.2 with ⟨_, j, hj_eq, hvj, hcf⟩ | ⟨_, u₂, hu₂v, hf_uv, hb₂, hcf⟩
  · rw [hce, hcf]
    have hij : i ≠ j := fun h0 => by subst h0; exact hne (hi_eq.symm.trans hj_eq)
    let filtB := (List.finRange blocks.length).filter (fun m => decide (v ∈ blocks[m.1]))
    have hi_mem : i ∈ filtB := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hvi⟩
    have hj_mem : j ∈ filtB := List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hvj⟩
    intro heq_col
    exact hij (injOn_of_nodup_map hnd_blk hi_mem hj_mem heq_col)
  · rw [hce, hcf]
    intro heq_col
    have hmem1 : blockCols[i.1]'(by omega) ∈
        ((List.finRange blocks.length).filter (fun m => decide (v ∈ blocks[m.1]))).map
          (fun m => blockCols[m.1]'(by omega)) :=
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hvi⟩, rfl⟩
    have hmem2 : getMat v u₂ ∈
        ((List.finRange n).filter (fun u =>
          decide (u ≠ v) && blocks.all (fun b => !(decide (v ∈ b) && decide (u ∈ b))))).map
          (fun u => getMat v u) :=
      List.mem_map.mpr ⟨u₂, List.mem_filter.mpr
        ⟨List.mem_finRange u₂, (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hu₂v, hb₂⟩⟩, rfl⟩
    exact hdisj_bp _ hmem1 _ hmem2 heq_col
  · rw [hce, hcf]
    intro heq_col
    have hmem1 : blockCols[j.1]'(by omega) ∈
        ((List.finRange blocks.length).filter (fun m => decide (v ∈ blocks[m.1]))).map
          (fun m => blockCols[m.1]'(by omega)) :=
      List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hvj⟩, rfl⟩
    have hmem2 : getMat v u₁ ∈
        ((List.finRange n).filter (fun u =>
          decide (u ≠ v) && blocks.all (fun b => !(decide (v ∈ b) && decide (u ∈ b))))).map
          (fun u => getMat v u) :=
      List.mem_map.mpr ⟨u₁, List.mem_filter.mpr
        ⟨List.mem_finRange u₁, (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hu₁v, hb₁⟩⟩, rfl⟩
    exact hdisj_bp _ hmem1 _ hmem2 heq_col.symm
  · rw [hce, hcf]
    have hu_ne : u₁ ≠ u₂ := fun h0 => by subst h0; exact hne (he_uv.trans hf_uv.symm)
    let filtP := (List.finRange n).filter (fun u =>
      decide (u ≠ v) && blocks.all (fun b => !(decide (v ∈ b) && decide (u ∈ b))))
    have hu1_mem : u₁ ∈ filtP :=
      List.mem_filter.mpr ⟨List.mem_finRange u₁, (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hu₁v, hb₁⟩⟩
    have hu2_mem : u₂ ∈ filtP :=
      List.mem_filter.mpr ⟨List.mem_finRange u₂, (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hu₂v, hb₂⟩⟩
    intro heq_col
    exact hu_ne (injOn_of_nodup_map hnd_pair hu1_mem hu2_mem heq_col)

/-- Intersecting two-4-block specification `{{0, 1, 2, 3}, {3, 4, 5, 6}}` on `Fin 19`. -/
def H19_4cap4_blocks : List (List (Fin 19)) :=
  [[0, 1, 2, 3], [3, 4, 5, 6]]

theorem checkLargeBlocks_H19_4cap4 : checkLargeBlocks H19_4cap4_blocks = true := by decide

/-- The linear space $\mathcal{H}_{19, 4\cap 4}$ on `Fin 19`: two 4-blocks sharing vertex `3`
plus `159` uncovered 2-edges. -/
def H19_4cap4 : LinearHypergraph (Fin 19) :=
  spaceOfLargeBlocks H19_4cap4_blocks checkLargeBlocks_H19_4cap4

/-- Disjoint two-4-block specification `{{0, 1, 2, 3}, {4, 5, 6, 7}}` on `Fin 19`. -/
def H19_4disj4_blocks : List (List (Fin 19)) :=
  [[0, 1, 2, 3], [4, 5, 6, 7]]

theorem checkLargeBlocks_H19_4disj4 : checkLargeBlocks H19_4disj4_blocks = true := by decide

/-- The linear space $\mathcal{H}_{19, 4\not\cap 4}$ on `Fin 19`: two disjoint 4-blocks plus
`159` uncovered 2-edges. -/
def H19_4disj4 : LinearHypergraph (Fin 19) :=
  spaceOfLargeBlocks H19_4disj4_blocks checkLargeBlocks_H19_4disj4

/-- Lower bound on $\mathcal{H}_{19, 4\cap 4}$ via Theorem 2B (`16 + 0 + 2 = 18 ≤ 19`, whereas
KPS Theorem 18 requires `16 + 2 + 2 = 20 > 19` and fails!). -/
theorem not_edgeColorable_H19_4cap4_18 : ¬ EdgeColorable H19_4cap4 18 := by
  apply odd_block_extremality_bound H19_4cap4
    (spaceOfLargeBlocks_isPairCovering H19_4cap4_blocks checkLargeBlocks_H19_4cap4)
    (Fintype.card_fin 19) ⟨9, by ring⟩ (by omega)
  rw [H19_4cap4, spaceOfLargeBlocks_bonus_sum, spaceOfLargeBlocks_oddLarge_empty]
  · decide
  · decide

/-- Lower bound on $\mathcal{H}_{19, 4\not\cap 4}$ via Theorem 2B (`16 + 0 + 2 = 18 ≤ 19`). -/
theorem not_edgeColorable_H19_4disj4_18 : ¬ EdgeColorable H19_4disj4 18 := by
  apply odd_block_extremality_bound H19_4disj4
    (spaceOfLargeBlocks_isPairCovering H19_4disj4_blocks checkLargeBlocks_H19_4disj4)
    (Fintype.card_fin 19) ⟨9, by ring⟩ (by omega)
  rw [H19_4disj4, spaceOfLargeBlocks_bonus_sum, spaceOfLargeBlocks_oddLarge_empty]
  · decide
  · decide

def H19_4cap4_blockCols : List (Fin 19) := [0, 1]

def H19_4cap4_mat : List (List (Fin 19)) :=
  [[0, 0, 0, 0, 2, 3, 4, 8, 7, 9, 10, 13, 11, 12, 15, 14, 16, 17, 18],
   [0, 0, 0, 0, 3, 4, 2, 9, 8, 7, 13, 14, 16, 10, 18, 12, 17, 15, 11],
   [0, 0, 0, 0, 4, 2, 3, 10, 9, 17, 8, 15, 14, 11, 12, 13, 18, 7, 16],
   [0, 0, 0, 0, 0, 0, 0, 15, 10, 8, 7, 9, 17, 13, 11, 16, 12, 18, 14],
   [2, 3, 4, 0, 0, 0, 0, 16, 11, 10, 9, 18, 8, 14, 17, 15, 7, 13, 12],
   [3, 4, 2, 0, 0, 0, 0, 17, 13, 18, 14, 7, 9, 8, 16, 10, 11, 12, 15],
   [4, 2, 3, 0, 0, 0, 0, 18, 12, 16, 15, 8, 7, 9, 10, 11, 13, 14, 17],
   [8, 9, 10, 15, 16, 17, 18, 0, 6, 1, 11, 2, 12, 3, 13, 4, 14, 5, 0],
   [7, 8, 9, 10, 11, 13, 12, 6, 0, 15, 2, 16, 3, 17, 4, 18, 5, 0, 1],
   [9, 7, 17, 8, 10, 18, 16, 1, 15, 0, 12, 3, 13, 4, 14, 5, 0, 6, 2],
   [10, 13, 8, 7, 9, 14, 15, 11, 2, 12, 0, 17, 4, 18, 5, 0, 6, 1, 3],
   [13, 14, 15, 9, 18, 7, 8, 2, 16, 3, 17, 0, 10, 5, 0, 6, 1, 11, 4],
   [11, 16, 14, 17, 8, 9, 7, 12, 3, 13, 4, 10, 0, 0, 6, 1, 15, 2, 5],
   [12, 10, 11, 13, 14, 8, 9, 3, 17, 4, 18, 5, 0, 0, 1, 7, 2, 16, 6],
   [15, 18, 12, 11, 17, 16, 10, 13, 4, 14, 5, 0, 6, 1, 0, 2, 8, 3, 7],
   [14, 12, 13, 16, 15, 10, 11, 4, 18, 5, 0, 6, 1, 7, 2, 0, 3, 9, 8],
   [16, 17, 18, 12, 7, 11, 13, 14, 5, 0, 6, 1, 15, 2, 8, 3, 0, 4, 9],
   [17, 15, 7, 18, 13, 12, 14, 5, 0, 6, 1, 11, 2, 16, 3, 9, 4, 0, 10],
   [18, 11, 16, 14, 12, 15, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]]

theorem checkSpaceMatrixColoring_H19_4cap4 :
    checkSpaceMatrixColoring 19 19 H19_4cap4_blocks H19_4cap4_blockCols H19_4cap4_mat = true :=
  by decide

theorem edgeColorable_H19_4cap4_19 : EdgeColorable H19_4cap4 19 :=
  edgeColorable_spaceOfLargeBlocks_of_matrix (by omega) H19_4cap4_blocks
    checkLargeBlocks_H19_4cap4 H19_4cap4_blockCols H19_4cap4_mat
    checkSpaceMatrixColoring_H19_4cap4

/-- Exact chromatic index `χ'(H_{19, 4∩4}) = 19`. -/
theorem chiPrime_H19_4cap4 : chiPrime H19_4cap4 = 19 :=
  chiPrime_eq_of_upper_and_lower edgeColorable_H19_4cap4_19
    not_edgeColorable_H19_4cap4_18 (by omega)

def H19_4disj4_blockCols : List (Fin 19) := [4, 0]

def H19_4disj4_mat : List (List (Fin 19)) :=
  [[0, 0, 0, 0, 1, 3, 5, 2, 0, 10, 9, 12, 11, 14, 13, 16, 15, 17, 18],
   [0, 0, 0, 0, 6, 2, 3, 5, 1, 11, 12, 17, 18, 15, 16, 13, 14, 9, 10],
   [0, 0, 0, 0, 5, 6, 1, 3, 2, 12, 11, 18, 17, 16, 15, 14, 13, 10, 9],
   [0, 0, 0, 0, 2, 1, 7, 6, 3, 13, 14, 9, 10, 11, 12, 17, 18, 15, 16],
   [1, 6, 5, 2, 0, 0, 0, 0, 4, 14, 13, 10, 9, 12, 11, 18, 17, 16, 15],
   [3, 2, 6, 1, 0, 0, 0, 0, 5, 15, 16, 13, 14, 17, 18, 9, 10, 11, 12],
   [5, 3, 1, 7, 0, 0, 0, 0, 6, 16, 15, 14, 13, 18, 17, 10, 9, 12, 11],
   [2, 5, 3, 6, 0, 0, 0, 0, 7, 17, 18, 15, 16, 9, 10, 11, 12, 13, 14],
   [0, 1, 2, 3, 4, 5, 6, 7, 0, 18, 17, 16, 15, 10, 9, 12, 11, 14, 13],
   [10, 11, 12, 13, 14, 15, 16, 17, 18, 0, 5, 1, 6, 2, 7, 3, 8, 4, 0],
   [9, 12, 11, 14, 13, 16, 15, 18, 17, 5, 0, 6, 2, 7, 3, 8, 4, 0, 1],
   [12, 17, 18, 9, 10, 13, 14, 15, 16, 1, 6, 0, 7, 3, 8, 4, 0, 5, 2],
   [11, 18, 17, 10, 9, 14, 13, 16, 15, 6, 2, 7, 0, 8, 4, 0, 5, 1, 3],
   [14, 15, 16, 11, 12, 17, 18, 9, 10, 2, 7, 3, 8, 0, 0, 5, 1, 6, 4],
   [13, 16, 15, 12, 11, 18, 17, 10, 9, 7, 3, 8, 4, 0, 0, 1, 6, 2, 5],
   [16, 13, 14, 17, 18, 9, 10, 11, 12, 3, 8, 4, 0, 5, 1, 0, 2, 7, 6],
   [15, 14, 13, 18, 17, 10, 9, 12, 11, 8, 4, 0, 5, 1, 6, 2, 0, 3, 7],
   [17, 9, 10, 15, 16, 11, 12, 13, 14, 4, 0, 5, 1, 6, 2, 7, 3, 0, 8],
   [18, 10, 9, 16, 15, 12, 11, 14, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0]]

theorem checkSpaceMatrixColoring_H19_4disj4 :
    checkSpaceMatrixColoring 19 19 H19_4disj4_blocks H19_4disj4_blockCols H19_4disj4_mat = true :=
  by decide

theorem edgeColorable_H19_4disj4_19 : EdgeColorable H19_4disj4 19 :=
  edgeColorable_spaceOfLargeBlocks_of_matrix (by omega) H19_4disj4_blocks
    checkLargeBlocks_H19_4disj4 H19_4disj4_blockCols H19_4disj4_mat
    checkSpaceMatrixColoring_H19_4disj4

/-- Exact chromatic index `χ'(H_{19, 4⊔4}) = 19`. -/
theorem chiPrime_H19_4disj4 : chiPrime H19_4disj4 = 19 :=
  chiPrime_eq_of_upper_and_lower edgeColorable_H19_4disj4_19
    not_edgeColorable_H19_4disj4_18 (by omega)

end DualCertN19

end ErdosFaberLovasz
