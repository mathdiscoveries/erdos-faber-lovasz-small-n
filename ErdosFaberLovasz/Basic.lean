/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosFaberLovasz.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2

import Mathlib.Tactic

/-!
# Linear Hypergraphs, Chromatic Index, `SimpleGraph` Bridges, and Calibration Witnesses

Foundational lemmas for `ErdosFaberLovasz` (Erdős Problem `#19`):
- Core definitions are re-exported from `ErdosFaberLovasz.Defs`.
- Exact bridges to Mathlib `SimpleGraph`:
  1. Intersection graph `H.lineGraph : SimpleGraph H.edges`, proving
     `EdgeColorable H k ↔ H.lineGraph.Colorable k` and
     `(chiPrime H : ℕ∞) = H.lineGraph.chromaticNumber`.
  2. Shadow graph `H.shadowGraph : SimpleGraph V` decomposed into pairwise edge-disjoint cliques
     `edgeCliqueGraph e` across `H.shadowGraph.edgeFinset` (`disjoint_edgeCliqueGraph_edgeFinset`,
     `shadowGraph_edgeFinset_eq_biUnion`, `card_shadowGraph_edgeFinset`).
- Linear-space completion `completeLinearSpace` from any linear family of `≥ 3`-blocks.
- Fast `List`/`Fin`-level pure-kernel certificate bridge (`checkLinearList`, `mkOfList`,
  `checkColoringList`) avoiding `Finset`/`Multiset` quotient reduction inside `decide`.
- Non-vacuity calibration witnesses:
  1. `fanoHypergraph` ($PG(2, 2)$ on `Fin 7`): `chiPrime fanoHypergraph = 7`.
  2. `H11_delta12` ($n = 11, m = 13$ 3-uniform witness): hub line-graph degree `12 > 11`
     (so naive Brooks fails) yet `EdgeColorable H11_delta12 6` (`chiPrime ≤ 6 ≤ 11`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace ErdosFaberLovasz

open Finset

section Core

variable {V : Type*} [DecidableEq V]

theorem LinearHypergraph.ext {H₁ H₂ : LinearHypergraph V} (h : H₁.edges = H₂.edges) : H₁ = H₂ := by
  cases H₁
  cases H₂
  cases h
  rfl

theorem LinearHypergraph.unique_edge_of_pair (H : LinearHypergraph V)
    {u v : V} (huv : u ≠ v) {e f : Finset V}
    (he : e ∈ H.edges) (hf : f ∈ H.edges)
    (hue : u ∈ e) (hve : v ∈ e) (huf : u ∈ f) (hvf : v ∈ f) : e = f := by
  by_contra hne
  have hsub : ({u, v} : Finset V) ⊆ e ∩ f := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_inter.mpr ⟨hue, huf⟩
    · exact mem_inter.mpr ⟨hve, hvf⟩
  have hcard : 2 ≤ (e ∩ f).card := by
    calc 2 = ({u, v} : Finset V).card := (card_pair huv).symm
      _ ≤ (e ∩ f).card := card_le_card hsub
  have hle := H.linear e he f hf hne
  omega

theorem LinearHypergraph.disjoint_powersetCard_two (H : LinearHypergraph V)
    {e f : Finset V} (he : e ∈ H.edges) (hf : f ∈ H.edges) (hne : e ≠ f) :
    Disjoint (e.powersetCard 2) (f.powersetCard 2) := by
  rw [disjoint_left]
  intro p hpe hpf
  rw [mem_powersetCard] at hpe hpf
  have hsub : p ⊆ e ∩ f := subset_inter hpe.1 hpf.1
  have h2 : 2 ≤ (e ∩ f).card := hpe.2 ▸ card_le_card hsub
  have h1 := H.linear e he f hf hne
  omega

theorem LinearHypergraph.sum_choose_two_le [Fintype V] (H : LinearHypergraph V) :
    (∑ e ∈ H.edges, e.card.choose 2) ≤ (Fintype.card V).choose 2 := by
  have hdisj : (H.edges : Set (Finset V)).PairwiseDisjoint (fun e => e.powersetCard 2) :=
    fun e he f hf hne => H.disjoint_powersetCard_two he hf hne
  have hsub : H.edges.biUnion (fun e => e.powersetCard 2) ⊆ (univ : Finset V).powersetCard 2 := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨e, _, hpe⟩
    rw [mem_powersetCard] at hpe ⊢
    exact ⟨subset_univ p, hpe.2⟩
  calc ∑ e ∈ H.edges, e.card.choose 2
      = ∑ e ∈ H.edges, (e.powersetCard 2).card := by
        refine sum_congr rfl fun e _ => ?_
        rw [card_powersetCard]
    _ = (H.edges.biUnion (fun e => e.powersetCard 2)).card := (card_biUnion hdisj).symm
    _ ≤ ((univ : Finset V).powersetCard 2).card := card_le_card hsub
    _ = (Fintype.card V).choose 2 := by rw [card_powersetCard, card_univ]

theorem LinearHypergraph.isPairCovering_iff_sum_choose_two_eq [Fintype V]
    (H : LinearHypergraph V) :
    H.IsPairCovering ↔ (∑ e ∈ H.edges, e.card.choose 2) = (Fintype.card V).choose 2 := by
  have hdisj : (H.edges : Set (Finset V)).PairwiseDisjoint (fun e => e.powersetCard 2) :=
    fun e he f hf hne => H.disjoint_powersetCard_two he hf hne
  let U := H.edges.biUnion (fun e => e.powersetCard 2)
  let A := (univ : Finset V).powersetCard 2
  have hsub : U ⊆ A := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨e, _, hpe⟩
    rw [mem_powersetCard] at hpe ⊢
    exact ⟨subset_univ p, hpe.2⟩
  have hUcard : U.card = ∑ e ∈ H.edges, e.card.choose 2 := by
    rw [card_biUnion hdisj]
    exact sum_congr rfl fun e _ => card_powersetCard 2 e
  have hAcard : A.card = (Fintype.card V).choose 2 := by
    rw [card_powersetCard, card_univ]
  rw [← hUcard, ← hAcard]
  constructor
  · intro hcov
    apply le_antisymm (card_le_card hsub)
    apply card_le_card
    intro p hp
    rw [mem_powersetCard] at hp
    rcases card_eq_two.mp hp.2 with ⟨u, v, huv, rfl⟩
    rcases hcov u v huv with ⟨e, he, hue, hve⟩
    refine mem_biUnion.mpr ⟨e, he, mem_powersetCard.mpr ⟨?_, card_pair huv⟩⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro heq u v huv
    have heqSet : U = A := eq_of_subset_of_card_le hsub (by omega)
    have hpA : ({u, v} : Finset V) ∈ A :=
      mem_powersetCard.mpr ⟨subset_univ _, card_pair huv⟩
    rw [← heqSet, mem_biUnion] at hpA
    rcases hpA with ⟨e, he, hpe⟩
    rw [mem_powersetCard] at hpe
    exact ⟨e, he, hpe.1 (by simp), hpe.1 (by simp)⟩

@[simp]
theorem mem_uncoveredPairs [Fintype V] {L : Finset (Finset V)} {p : Finset V} :
    p ∈ uncoveredPairs L ↔ p.card = 2 ∧ ∀ e ∈ L, ¬ p ⊆ e := by
  unfold uncoveredPairs
  rw [@Finset.mem_filter (Finset V) (fun q => ∀ e ∈ L, ¬ q ⊆ e)
    (fun _ => Finset.decidableDforallFinset), mem_powersetCard]
  simp only [subset_univ, true_and]

/-- Complete any linear family `L` of `≥ 3`-blocks on a finite vertex set `V` into a pair-covering
linear space by adjoining all uncovered 2-edges. -/
def completeLinearSpace [Fintype V] (L : Finset (Finset V))
    (hL_rank : ∀ e ∈ L, 3 ≤ e.card)
    (hL_lin : ∀ e ∈ L, ∀ f ∈ L, e ≠ f → (e ∩ f).card ≤ 1) : LinearHypergraph V where
  edges := L ∪ uncoveredPairs L
  rank_ge_two e he := by
    rcases mem_union.mp he with heL | heP
    · exact le_trans (by decide : 2 ≤ 3) (hL_rank e heL)
    · rw [mem_uncoveredPairs] at heP
      omega
  linear e he f hf hne := by
    have two_not_sub : ∀ {p g : Finset V}, p.card = 2 → ¬ p ⊆ g → (g ∩ p).card ≤ 1 := by
      intro p g hp hnot
      by_contra hgt
      have hle : (g ∩ p).card ≤ p.card := card_le_card inter_subset_right
      have hpg : g ∩ p = p := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hnot (hpg ▸ inter_subset_left)
    rcases mem_union.mp he with heL | heP <;> rcases mem_union.mp hf with hfL | hfP
    · exact hL_lin e heL f hfL hne
    · rw [mem_uncoveredPairs] at hfP
      exact two_not_sub hfP.1 (hfP.2 e heL)
    · rw [mem_uncoveredPairs] at heP
      rw [inter_comm]
      exact two_not_sub heP.1 (heP.2 f hfL)
    · rw [mem_uncoveredPairs] at heP hfP
      refine two_not_sub hfP.1 ?_
      intro hsub
      exact hne (eq_of_subset_of_card_le hsub (by omega)).symm

theorem completeLinearSpace_isPairCovering [Fintype V] (L : Finset (Finset V))
    (hL_rank : ∀ e ∈ L, 3 ≤ e.card)
    (hL_lin : ∀ e ∈ L, ∀ f ∈ L, e ≠ f → (e ∩ f).card ≤ 1) :
    (completeLinearSpace L hL_rank hL_lin).IsPairCovering := by
  intro u v huv
  by_cases hcov : ∃ e ∈ L, ({u, v} : Finset V) ⊆ e
  · rcases hcov with ⟨e, heL, hsub⟩
    exact ⟨e, mem_union_left _ heL, hsub (by simp), hsub (by simp)⟩
  · refine ⟨{u, v}, mem_union_right _ ?_, by simp, by simp⟩
    rw [mem_uncoveredPairs]
    exact ⟨card_pair huv, fun e heL hsub => hcov ⟨e, heL, hsub⟩⟩

@[simp]
theorem completeLinearSpace_largeEdges [Fintype V] (L : Finset (Finset V))
    (hL_rank : ∀ e ∈ L, 3 ≤ e.card)
    (hL_lin : ∀ e ∈ L, ∀ f ∈ L, e ≠ f → (e ∩ f).card ≤ 1) :
    (completeLinearSpace L hL_rank hL_lin).largeEdges = L := by
  ext e
  simp only [LinearHypergraph.largeEdges, completeLinearSpace, mem_filter, mem_union]
  constructor
  · rintro ⟨heL | heP, _⟩
    · exact heL
    · rw [mem_uncoveredPairs] at heP
      omega
  · intro heL
    exact ⟨Or.inl heL, hL_rank e heL⟩

@[simp]
theorem completeLinearSpace_oddLargeEdges [Fintype V] (L : Finset (Finset V))
    (hL_rank : ∀ e ∈ L, 3 ≤ e.card)
    (hL_lin : ∀ e ∈ L, ∀ f ∈ L, e ≠ f → (e ∩ f).card ≤ 1) :
    (completeLinearSpace L hL_rank hL_lin).oddLargeEdges = L.filter (fun e => Odd e.card) := by
  ext e
  simp only [LinearHypergraph.oddLargeEdges, completeLinearSpace, mem_filter, mem_union]
  constructor
  · rintro ⟨heL | heP, _, hodd⟩
    · exact ⟨heL, hodd⟩
    · rw [mem_uncoveredPairs] at heP
      omega
  · rintro ⟨heL, hodd⟩
    exact ⟨Or.inl heL, hL_rank e heL, hodd⟩

/-! ### Hyperedge Colorings and Chromatic Index `chiPrime` -/

/-- A function `c : Finset V → Fin k` is a proper `k`-edge-coloring of `H` if distinct
intersecting hyperedges of `H` receive distinct colors. -/
def IsEdgeColoring (H : LinearHypergraph V) (k : ℕ) (c : Finset V → Fin k) : Prop :=
  ∀ e ∈ H.edges, ∀ f ∈ H.edges, e ≠ f → (e ∩ f).Nonempty → c e ≠ c f

theorem IsEdgeColoring.edgeColorable {H : LinearHypergraph V} {k : ℕ} {c : Finset V → Fin k}
    (hc : IsEdgeColoring H k c) : EdgeColorable H k :=
  ⟨fun e => c e.1, fun e f hne hinter => hc e.1 e.2 f.1 f.2 hne hinter⟩

theorem edgeColorable_iff_exists_isEdgeColoring {H : LinearHypergraph V} {k : ℕ} (hk : 0 < k) :
    EdgeColorable H k ↔ ∃ c : Finset V → Fin k, IsEdgeColoring H k c := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun e => if he : e ∈ H.edges then c ⟨e, he⟩ else ⟨0, hk⟩, ?_⟩
    intro e he f hf hne hinter
    simp only [he, hf, ↓reduceDIte]
    exact hc ⟨e, he⟩ ⟨f, hf⟩ hne hinter
  · rintro ⟨c, hc⟩
    exact hc.edgeColorable

theorem edgeColorable_zero_iff (H : LinearHypergraph V) :
    EdgeColorable H 0 ↔ H.edges = ∅ := by
  constructor
  · rintro ⟨c, _⟩
    rw [eq_empty_iff_forall_notMem]
    intro e he
    exact (c ⟨e, he⟩).elim0
  · intro hemp
    refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ?_⟩
    · rw [hemp] at he; exact (notMem_empty e he).elim
    · rw [hemp] at he; exact (notMem_empty e he).elim

theorem edgeColorable_mono {H : LinearHypergraph V} {k l : ℕ} (hkl : k ≤ l)
    (hc : EdgeColorable H k) : EdgeColorable H l := by
  rcases hc with ⟨c, hc⟩
  refine ⟨fun e => Fin.castLE hkl (c e), fun e f hne hinter heq => ?_⟩
  apply hc e f hne hinter
  exact Fin.ext (by simpa using congrArg Fin.val heq)

theorem edgeColorable_restrict {H : LinearHypergraph V} {S : Finset (Finset V)}
    (hS : S ⊆ H.edges) {k : ℕ} (hc : EdgeColorable H k) :
    EdgeColorable (H.restrict S hS) k := by
  rcases hc with ⟨c, hc⟩
  exact ⟨fun e => c ⟨e.1, hS e.2⟩, fun e f hne hinter => hc ⟨e.1, hS e.2⟩ ⟨f.1, hS f.2⟩ hne hinter⟩

theorem edgeColorable_card_edges (H : LinearHypergraph V) :
    EdgeColorable H H.edges.card := by
  classical
  let equiv := H.edges.equivFin
  refine ⟨equiv, fun e f hne _ heq => hne ?_⟩
  exact congrArg Subtype.val (equiv.injective heq)

theorem edgeColorable_chiPrime (H : LinearHypergraph V) :
    EdgeColorable H (chiPrime H) := by
  unfold chiPrime
  exact Nat.sInf_mem (s := {k : ℕ | EdgeColorable H k}) ⟨H.edges.card, edgeColorable_card_edges H⟩

theorem chiPrime_le_iff (H : LinearHypergraph V) (k : ℕ) :
    chiPrime H ≤ k ↔ EdgeColorable H k := by
  constructor
  · intro hle
    exact edgeColorable_mono hle (edgeColorable_chiPrime H)
  · intro hk
    unfold chiPrime
    exact Nat.sInf_le (s := {m : ℕ | EdgeColorable H m}) hk

theorem lt_chiPrime_iff (H : LinearHypergraph V) (k : ℕ) :
    k < chiPrime H ↔ ¬ EdgeColorable H k := by
  rw [← not_le, chiPrime_le_iff]

theorem chiPrime_eq_of_upper_and_lower {H : LinearHypergraph V} {k : ℕ}
    (hup : EdgeColorable H k) (hlo : ¬ EdgeColorable H (k - 1)) (hk : 0 < k) :
    chiPrime H = k := by
  have h1 : chiPrime H ≤ k := (chiPrime_le_iff H k).mpr hup
  have h2 : k - 1 < chiPrime H := (lt_chiPrime_iff H (k - 1)).mpr hlo
  omega

/-- Clique lower bound: any pairwise-intersecting subset `S ⊆ H.edges` forces `S.card ≤ k`
whenever `EdgeColorable H k` (hence `S.card ≤ chiPrime H`). -/
theorem card_le_of_pairwise_intersecting {H : LinearHypergraph V} {S : Finset (Finset V)}
    (hS : S ⊆ H.edges)
    (hinter : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (e ∩ f).Nonempty)
    {k : ℕ} (hc : EdgeColorable H k) :
    S.card ≤ k := by
  rcases hc with ⟨c, hc⟩
  let f : S → Fin k := fun e => c ⟨e.1, hS e.2⟩
  have hinj : Function.Injective f := by
    intro e₁ e₂ heq
    by_contra hne
    have hval : (e₁ : Finset V) ≠ e₂ := fun h => hne (Subtype.ext h)
    exact hc ⟨e₁.1, hS e₁.2⟩ ⟨e₂.1, hS e₂.2⟩ hval (hinter e₁.1 e₁.2 e₂.1 e₂.2 hval) heq
  simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

theorem card_le_chiPrime_of_pairwise_intersecting {H : LinearHypergraph V} {S : Finset (Finset V)}
    (hS : S ⊆ H.edges)
    (hinter : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (e ∩ f).Nonempty) :
    S.card ≤ chiPrime H :=
  card_le_of_pairwise_intersecting hS hinter (edgeColorable_chiPrime H)

/-! ### Fast `List`/`Fin` Pure-Kernel Certificate Bridge (Zero Quotient Reduction) -/

/-- Pure `List` check that every hyperedge list has `Nodup`, length `≥ 2`, and distinct entries
in `raw` share at most `1` element. -/
def checkLinearList (raw : List (List V)) : Bool :=
  (raw.all fun l => decide l.Nodup && decide (2 ≤ l.length)) &&
  (List.finRange raw.length).all fun i =>
    (List.finRange raw.length).all fun j =>
      if i == j then true
      else decide (((raw[i.1]).filter (fun x => decide (x ∈ raw[j.1]))).length ≤ 1)

theorem card_inter_toFinset_le_of_filter {l₁ l₂ : List V}
    (hlen : ((l₁.filter (fun x => decide (x ∈ l₂))).length) ≤ 1) :
    (l₁.toFinset ∩ l₂.toFinset).card ≤ 1 := by
  have heq : l₁.toFinset ∩ l₂.toFinset = (l₁.filter (fun x => decide (x ∈ l₂))).toFinset := by
    ext x
    simp
  rw [heq, List.card_toFinset]
  calc (l₁.filter (fun x => decide (x ∈ l₂))).dedup.length
      ≤ (l₁.filter (fun x => decide (x ∈ l₂))).length := List.Sublist.length_le (List.dedup_sublist _)
    _ ≤ 1 := hlen

/-- Build a `LinearHypergraph V` from a validated `List (List V)` via `.toFinset`. -/
def mkOfList (raw : List (List V)) (h : checkLinearList raw = true) : LinearHypergraph V where
  edges := (raw.map List.toFinset).toFinset
  rank_ge_two e he := by
    rw [List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨l, hl, rfl⟩
    simp only [checkLinearList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have ⟨hnd, h2⟩ := h.1 l hl
    rwa [l.toFinset_card_of_nodup hnd]
  linear e he f hf hne := by
    rw [List.mem_toFinset, List.mem_map] at he hf
    rcases he with ⟨l₁, hl₁, rfl⟩
    rcases hf with ⟨l₂, hl₂, rfl⟩
    rcases List.mem_iff_getElem.mp hl₁ with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hl₂ with ⟨j, hj, rfl⟩
    let fi : Fin raw.length := ⟨i, hi⟩
    let fj : Fin raw.length := ⟨j, hj⟩
    have hij : fi ≠ fj := by
      intro hidx
      have hij_eq : i = j := congrArg Fin.val hidx
      subst hij_eq
      exact hne rfl
    simp only [checkLinearList, Bool.and_eq_true, List.all_eq_true] at h
    have hpair := h.2 fi (List.mem_finRange fi) fj (List.mem_finRange fj)
    simp only [beq_iff_eq, hij, ↓reduceIte, decide_eq_true_eq] at hpair
    exact card_inter_toFinset_le_of_filter hpair

theorem mkOfList_nodup_toFinset (raw : List (List V)) (h : checkLinearList raw = true) :
    (raw.map List.toFinset).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b heq
  rcases a with ⟨i, hi⟩
  rcases b with ⟨j, hj⟩
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at heq
  by_contra hij_ne
  let fi : Fin raw.length := ⟨i, hi⟩
  let fj : Fin raw.length := ⟨j, hj⟩
  have hij : fi ≠ fj := by
    intro h0
    have hij_val : i = j := congrArg Fin.val h0
    exact hij_ne (Fin.ext hij_val)
  simp only [checkLinearList, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 raw[i] (List.getElem_mem hi)
  have hnd_i : raw[i].Nodup := of_decide_eq_true h1.1
  have h2_i : 2 ≤ raw[i].length := of_decide_eq_true h1.2
  have hpair := h.2 fi (List.mem_finRange fi) fj (List.mem_finRange fj)
  simp only [beq_iff_eq, hij, ↓reduceIte, decide_eq_true_eq] at hpair
  have hcard1 := card_inter_toFinset_le_of_filter hpair
  rw [heq, inter_self] at hcard1
  have hcard2 : 2 ≤ raw[j].toFinset.card := by
    rw [← heq, raw[i].toFinset_card_of_nodup hnd_i]
    exact h2_i
  omega

theorem mkOfList_card_edges (raw : List (List V)) (h : checkLinearList raw = true) :
    (mkOfList raw h).edges.card = raw.length := by
  change (raw.map List.toFinset).toFinset.card = raw.length
  rw [List.toFinset_card_of_nodup (mkOfList_nodup_toFinset raw h), List.length_map]

/-- Pure `List` check that `cols : List (Fin k)` properly colors `raw : List (List V)`. -/
def checkColoringList (raw : List (List V)) {k : ℕ} (cols : List (Fin k)) : Bool :=
  if hlen : cols.length = raw.length then
    (List.finRange raw.length).all fun i =>
      (List.finRange raw.length).all fun j =>
        if i == j then true
        else if (raw[i.1]).any (fun x => decide (x ∈ raw[j.1])) then
          decide (cols[i.1]'(by omega) ≠ cols[j.1]'(by omega))
        else true
  else false

theorem edgeColorable_mkOfList_of_check (raw : List (List V)) (h : checkLinearList raw = true)
    {k : ℕ} (cols : List (Fin k))
    (hcol : checkColoringList raw cols = true) :
    EdgeColorable (mkOfList raw h) k := by
  unfold checkColoringList at hcol
  split_ifs at hcol with hlen
  have hk : 0 < k ∨ raw = [] := by
    cases raw with
    | nil => exact Or.inr rfl
    | cons hd tl =>
      cases cols with
      | nil => simp at hlen
      | cons c0 _ => exact Or.inl c0.pos
  rcases hk with hkpos | rfl
  · let colorFn : Finset V → Fin k := fun e =>
      let idx := (raw.map List.toFinset).idxOf e
      if hidx : idx < raw.length then cols[idx]'(by omega) else ⟨0, hkpos⟩
    apply IsEdgeColoring.edgeColorable (c := colorFn)
    intro e he f hf hne ⟨v, hv⟩
    simp only [List.all_eq_true] at hcol
    have he_mem : e ∈ raw.map List.toFinset := List.mem_toFinset.mp he
    have hf_mem : f ∈ raw.map List.toFinset := List.mem_toFinset.mp hf
    set i := (raw.map List.toFinset).idxOf e
    set j := (raw.map List.toFinset).idxOf f
    have hi_map : i < (raw.map List.toFinset).length := List.idxOf_lt_length_of_mem he_mem
    have hj_map : j < (raw.map List.toFinset).length := List.idxOf_lt_length_of_mem hf_mem
    have hi : i < raw.length := by simpa using hi_map
    have hj : j < raw.length := by simpa using hj_map
    have hei : raw[i].toFinset = e := by
      have hget := List.getElem_idxOf hi_map
      rw [List.getElem_map] at hget
      exact hget
    have hfj : raw[j].toFinset = f := by
      have hget := List.getElem_idxOf hj_map
      rw [List.getElem_map] at hget
      exact hget
    let fi : Fin raw.length := ⟨i, hi⟩
    let fj : Fin raw.length := ⟨j, hj⟩
    have hij : fi ≠ fj := by
      intro h0
      have hij_eq : i = j := congrArg Fin.val h0
      have hsame : raw[i] = raw[j] := by simp [hij_eq]
      exact hne (hei.symm.trans (hsame ▸ hfj))
    have hp := hcol fi (List.mem_finRange fi) fj (List.mem_finRange fj)
    simp only [beq_iff_eq, hij, ↓reduceIte] at hp
    rw [← hei, ← hfj, mem_inter, List.mem_toFinset, List.mem_toFinset] at hv
    have hany : (raw[i]).any (fun x => decide (x ∈ raw[j])) = true := by
      rw [List.any_eq_true]
      exact ⟨v, hv.1, by simp [hv.2]⟩
    have hp' : decide (cols[i]'(by omega) ≠ cols[j]'(by omega)) = true := by
      simpa [fi, fj, hany] using hp
    dsimp only [colorFn]
    change (if hidx : i < raw.length then cols[i]'(by omega) else ⟨0, hkpos⟩) ≠
      (if hidx : j < raw.length then cols[j]'(by omega) else ⟨0, hkpos⟩)
    simp only [hi, hj, ↓reduceDIte]
    exact of_decide_eq_true hp'
  · refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ?_⟩
    · change e ∈ ([] : List (Finset V)).toFinset at he
      simp at he
    · change e ∈ ([] : List (Finset V)).toFinset at he
      simp at he

/-! ### Exact Bridges to Mathlib `SimpleGraph` -/

/-- Intersection graph `L(H) : SimpleGraph H.edges` of `H`. -/
def LinearHypergraph.lineGraph (H : LinearHypergraph V) : SimpleGraph H.edges where
  Adj e f := (e : Finset V) ≠ f ∧ ((e : Finset V) ∩ f).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem edgeColorable_iff_lineGraph_colorable (H : LinearHypergraph V) (k : ℕ) :
    EdgeColorable H k ↔ H.lineGraph.Colorable k := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨SimpleGraph.Coloring.mk c (fun hadj => hc _ _ hadj.1 hadj.2)⟩
  · rintro ⟨C⟩
    exact ⟨C, fun e f hne hinter => C.valid ⟨hne, hinter⟩⟩

theorem chiPrime_eq_lineGraph_chromaticNumber (H : LinearHypergraph V) :
    (chiPrime H : ℕ∞) = H.lineGraph.chromaticNumber := by
  apply le_antisymm
  · rw [SimpleGraph.le_chromaticNumber_iff_colorable]
    intro k hk
    exact (chiPrime_le_iff H k).mpr ((edgeColorable_iff_lineGraph_colorable H k).mpr hk)
  · exact ((edgeColorable_iff_lineGraph_colorable H (chiPrime H)).mp
      (edgeColorable_chiPrime H)).chromaticNumber_le

/-- The clique graph on `W` induced by a single subset `e : Finset W`. -/
def edgeCliqueGraph {W : Type*} (e : Finset W) : SimpleGraph W where
  Adj u v := u ≠ v ∧ u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelEdgeCliqueGraph (e : Finset V) :
    DecidableRel (edgeCliqueGraph e).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ u ∈ e ∧ v ∈ e))

/-- The 2-section / shadow graph `G(H) : SimpleGraph V` in which `u` and `v` are adjacent iff
`u ≠ v` and some hyperedge `e ∈ H.edges` contains both `u` and `v`. -/
def LinearHypergraph.shadowGraph (H : LinearHypergraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rcases h.2 with ⟨e, he, hu, hv⟩; exact ⟨e, he, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelShadowGraph (H : LinearHypergraph V) :
    DecidableRel H.shadowGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e))

omit [DecidableEq V] in
theorem isClique_edgeCliqueGraph (e : Finset V) :
    (edgeCliqueGraph e).IsClique (e : Set V) :=
  fun _ hu _ hv huv => ⟨huv, hu, hv⟩

theorem isClique_shadowGraph_of_mem (H : LinearHypergraph V) {e : Finset V} (he : e ∈ H.edges) :
    H.shadowGraph.IsClique (e : Set V) :=
  fun _ hu _ hv huv => ⟨huv, e, he, hu, hv⟩

theorem shadowGraph_eq_sup (H : LinearHypergraph V) :
    H.shadowGraph = H.edges.sup edgeCliqueGraph := by
  apply le_antisymm
  · intro u v hadj
    rcases hadj with ⟨huv, e, he, hu, hv⟩
    exact (Finset.le_sup (f := edgeCliqueGraph) he) ⟨huv, hu, hv⟩
  · refine Finset.sup_le fun e he u v hadj => ?_
    exact ⟨hadj.1, e, he, hadj.2.1, hadj.2.2⟩

/-- By linearity, distinct hyperedges induce pairwise edge-disjoint cliques across `edgeFinset`. -/
theorem disjoint_edgeCliqueGraph_edgeFinset [Fintype V] (H : LinearHypergraph V)
    {e f : Finset V} (he : e ∈ H.edges) (hf : f ∈ H.edges) (hne : e ≠ f) :
    Disjoint (edgeCliqueGraph e).edgeFinset (edgeCliqueGraph f).edgeFinset := by
  rw [disjoint_left]
  intro p hpe hpf
  induction p using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hpe hpf
    exact hne (H.unique_edge_of_pair hpe.1 he hf hpe.2.1 hpe.2.2 hpf.2.1 hpf.2.2)

theorem shadowGraph_edgeFinset_eq_biUnion [Fintype V] (H : LinearHypergraph V) :
    H.shadowGraph.edgeFinset = H.edges.biUnion (fun e => (edgeCliqueGraph e).edgeFinset) := by
  ext p
  induction p using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, mem_biUnion]
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    change (u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e) ↔ ∃ e ∈ H.edges, u ≠ v ∧ u ∈ e ∧ v ∈ e
    constructor
    · rintro ⟨huv, e, he, hu, hv⟩
      exact ⟨e, he, huv, hu, hv⟩
    · rintro ⟨e, he, huv, hu, hv⟩
      exact ⟨huv, e, he, hu, hv⟩

theorem card_edgeCliqueGraph_edgeFinset [Fintype V] (e : Finset V) :
    (edgeCliqueGraph e).edgeFinset.card = e.card.choose 2 := by
  rw [← card_powersetCard 2 e]
  apply Finset.card_bij (fun p _ => p.toFinset)
  · intro p hp
    induction p using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hp
      rw [mem_powersetCard, Sym2.toFinset_mk_eq]
      refine ⟨?_, card_pair hp.1⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp.2.1
      · exact hp.2.2
  · intro p₁ hp₁ p₂ _ heq
    induction p₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction p₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at heq
        have hu : u₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ mem_insert_self u₁ {v₁}
        have hv : v₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self v₁)
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hp₁
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl hp₁.1
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hp₁.1
  · intro s hs
    rw [mem_powersetCard] at hs
    rcases card_eq_two.mp hs.2 with ⟨u, v, huv, rfl⟩
    refine ⟨s(u, v), ?_, Sym2.toFinset_mk_eq⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨huv, hs.1 (by simp), hs.1 (by simp)⟩

theorem card_shadowGraph_edgeFinset [Fintype V] (H : LinearHypergraph V) :
    H.shadowGraph.edgeFinset.card = ∑ e ∈ H.edges, e.card.choose 2 := by
  rw [shadowGraph_edgeFinset_eq_biUnion, card_biUnion]
  · exact sum_congr rfl fun e _ => card_edgeCliqueGraph_edgeFinset e
  · intro e he f hf hne
    exact disjoint_edgeCliqueGraph_edgeFinset H he hf hne

theorem isPairCovering_iff_shadowGraph_eq_top (H : LinearHypergraph V) :
    H.IsPairCovering ↔ H.shadowGraph = ⊤ := by
  constructor
  · intro hcov
    ext u v
    simp only [SimpleGraph.top_adj, LinearHypergraph.shadowGraph]
    exact ⟨fun h => h.1, fun huv => ⟨huv, hcov u v huv⟩⟩
  · intro htop u v huv
    have hadj : H.shadowGraph.Adj u v := by rw [htop]; exact huv
    exact hadj.2

end Core

/-! ### Non-Vacuity Calibration Witnesses -/

section CalibrationWitnesses

/-- Raw list of 7 triples of the Fano plane $PG(2, 2)$ on `Fin 7`. -/
def fanoRaw : List (List (Fin 7)) :=
  [[0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2]]

theorem checkLinearList_fanoRaw : checkLinearList fanoRaw = true := by decide

/-- The Fano plane $PG(2, 2)$ on `Fin 7`: linear hypergraph with 7 triples. -/
def fanoHypergraph : LinearHypergraph (Fin 7) :=
  mkOfList fanoRaw checkLinearList_fanoRaw

theorem fanoHypergraph_card_edges : fanoHypergraph.edges.card = 7 :=
  mkOfList_card_edges fanoRaw checkLinearList_fanoRaw

theorem fanoHypergraph_threeUniform : ∀ e ∈ fanoHypergraph.edges, e.card = 3 := by
  intro e he
  change e ∈ (fanoRaw.map List.toFinset).toFinset at he
  rw [List.mem_toFinset, List.mem_map] at he
  rcases he with ⟨l, hl, rfl⟩
  have hCheck : fanoRaw.all (fun l => decide l.Nodup && decide (l.length = 3)) = true := by decide
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hCheck
  have ⟨hnd, h3⟩ := hCheck l hl
  rwa [l.toFinset_card_of_nodup hnd]

theorem fanoHypergraph_isPairCovering : fanoHypergraph.IsPairCovering := by
  rw [LinearHypergraph.isPairCovering_iff_sum_choose_two_eq]
  have hsum : ∑ e ∈ fanoHypergraph.edges, e.card.choose 2 = ∑ _e ∈ fanoHypergraph.edges, 3 := by
    refine sum_congr rfl fun e he => ?_
    rw [fanoHypergraph_threeUniform e he]
    decide
  rw [hsum, sum_const, fanoHypergraph_card_edges]
  decide

theorem edgeColorable_fanoHypergraph_7 : EdgeColorable fanoHypergraph 7 :=
  edgeColorable_mono (by rw [fanoHypergraph_card_edges]) (edgeColorable_card_edges fanoHypergraph)

theorem fanoHypergraph_pairwise_intersecting :
    ∀ e ∈ fanoHypergraph.edges, ∀ f ∈ fanoHypergraph.edges, e ≠ f → (e ∩ f).Nonempty := by
  intro e he f hf _
  change e ∈ (fanoRaw.map List.toFinset).toFinset at he
  change f ∈ (fanoRaw.map List.toFinset).toFinset at hf
  rw [List.mem_toFinset, List.mem_map] at he hf
  rcases he with ⟨l₁, hl₁, rfl⟩
  rcases hf with ⟨l₂, hl₂, rfl⟩
  have hAll : fanoRaw.all (fun a => fanoRaw.all (fun b => a.any (fun x => decide (x ∈ b)))) = true :=
    by decide
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hAll
  rcases hAll l₁ hl₁ l₂ hl₂ with ⟨v, hv1, hv2⟩
  exact ⟨v, mem_inter.mpr ⟨List.mem_toFinset.mpr hv1, List.mem_toFinset.mpr hv2⟩⟩

theorem not_edgeColorable_fanoHypergraph_6 : ¬ EdgeColorable fanoHypergraph 6 := by
  intro hc
  have hle := card_le_of_pairwise_intersecting (Subset.refl _) fanoHypergraph_pairwise_intersecting hc
  rw [fanoHypergraph_card_edges] at hle
  omega

/-- Exact chromatic index of the Fano plane: `χ'(PG(2, 2)) = 7`. -/
theorem chiPrime_fanoHypergraph : chiPrime fanoHypergraph = 7 :=
  chiPrime_eq_of_upper_and_lower edgeColorable_fanoHypergraph_7
    not_edgeColorable_fanoHypergraph_6 (by omega)

/-- Raw list of 13 triples for the sharp `n = 11, Δ(L) = 12 > 11` 3-uniform witness `H_{11}^*`. -/
def H11_delta12_raw : List (List (Fin 11)) :=
  [[0, 1, 2],
   [0, 3, 10], [0, 4, 9], [0, 5, 8], [0, 6, 7],
   [1, 4, 10], [1, 3, 5], [1, 6, 9], [1, 7, 8],
   [2, 5, 10], [2, 4, 6], [2, 3, 7], [2, 8, 9]]

theorem checkLinearList_H11_delta12 : checkLinearList H11_delta12_raw = true := by decide

/-- Sharp 13-triple 3-uniform witness `H_{11}^*` on `Fin 11`: `{0, 1, 2}` plus three edge-disjoint
1-factors of `K_8` on `{3..10}` paired with `0, 1, 2`, attaining line-graph degree `12 > 11` while
admitting an explicit 6-edge-coloring. -/
def H11_delta12 : LinearHypergraph (Fin 11) :=
  mkOfList H11_delta12_raw checkLinearList_H11_delta12

theorem H11_delta12_card_edges : H11_delta12.edges.card = 13 :=
  mkOfList_card_edges H11_delta12_raw checkLinearList_H11_delta12

theorem H11_delta12_threeUniform : ∀ e ∈ H11_delta12.edges, e.card = 3 := by
  intro e he
  change e ∈ (H11_delta12_raw.map List.toFinset).toFinset at he
  rw [List.mem_toFinset, List.mem_map] at he
  rcases he with ⟨l, hl, rfl⟩
  have hCheck : H11_delta12_raw.all (fun l => decide l.Nodup && decide (l.length = 3)) = true :=
    by decide
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hCheck
  have ⟨hnd, h3⟩ := hCheck l hl
  rwa [l.toFinset_card_of_nodup hnd]

/-- The hub triple `{0, 1, 2}` meets all 12 other triples of `H11_delta12`, so its line-graph
degree is `12 > 11`. -/
theorem H11_delta12_lineDegree_hub :
    H11_delta12.lineDegree ([0, 1, 2] : List (Fin 11)).toFinset = 12 := by
  let e0 : Finset (Fin 11) := ([0, 1, 2] : List (Fin 11)).toFinset
  have he0 : e0 ∈ H11_delta12.edges := by
    change e0 ∈ (H11_delta12_raw.map List.toFinset).toFinset
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨[0, 1, 2], by simp [H11_delta12_raw], rfl⟩
  have hall : ∀ f ∈ H11_delta12.edges.erase e0, (e0 ∩ f).Nonempty := by
    intro f hf
    rcases mem_erase.mp hf with ⟨_, hfe⟩
    change f ∈ (H11_delta12_raw.map List.toFinset).toFinset at hfe
    rw [List.mem_toFinset, List.mem_map] at hfe
    rcases hfe with ⟨l, hl, rfl⟩
    have hMeet : H11_delta12_raw.all (fun b =>
        ([0, 1, 2] : List (Fin 11)).any (fun x => decide (x ∈ b))) = true := by decide
    simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hMeet
    rcases hMeet l hl with ⟨v, hv0, hvl⟩
    exact ⟨v, mem_inter.mpr ⟨List.mem_toFinset.mpr hv0, List.mem_toFinset.mpr hvl⟩⟩
  unfold LinearHypergraph.lineDegree
  rw [filter_true_of_mem hall, card_erase_of_mem he0, H11_delta12_card_edges]

def H11_delta12_cols : List (Fin 6) :=
  [0, 1, 2, 3, 4, 3, 4, 1, 2, 2, 5, 3, 4]

theorem checkColoringList_H11_delta12 :
    checkColoringList H11_delta12_raw H11_delta12_cols = true := by decide

theorem edgeColorable_H11_delta12_6 : EdgeColorable H11_delta12 6 :=
  edgeColorable_mkOfList_of_check H11_delta12_raw checkLinearList_H11_delta12
    H11_delta12_cols checkColoringList_H11_delta12

theorem chiPrime_H11_delta12_le_6 : chiPrime H11_delta12 ≤ 6 :=
  (chiPrime_le_iff H11_delta12 6).mpr edgeColorable_H11_delta12_6

theorem chiPrime_H11_delta12_le_11 : chiPrime H11_delta12 ≤ 11 :=
  le_trans chiPrime_H11_delta12_le_6 (by omega)

end CalibrationWitnesses

end ErdosFaberLovasz
