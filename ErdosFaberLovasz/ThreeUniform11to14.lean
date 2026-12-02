/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosFaberLovasz.BeyondBaseline
public import ErdosFaberLovasz.Brooks

import Mathlib.Tactic

/-!
# Zero-SAT Pure-Kernel 3-Uniform EFL for `11 ≤ n ≤ 14`

Formalizes Proposition 5 unconditionally in pure-kernel Lean 4 (zero `sorry`, zero `native_decide`,
zero external SAT/backtracking certificates):
- `n = 12` (`threeUniform_colorable_12`): `Δ(L(H)) ≤ 12` and `ω(L(H)) ≤ 7 < 13`, via Brooks' theorem.
- `n = 14` (`threeUniform_colorable_14`): Max-Cut halving (`Δ ≤ 7`, `ω ≤ 7 < 8`) + Brooks' theorem.
- `n = 11` (`threeUniform_colorable_11`): matching-complement critical-graph obstruction
  (`no_critical_12_le_18`) + Dirac's lemma (`no_critical_hypergraph_on_succ`).
- `n = 13` (`threeUniform_colorable_13`): Fano `K_7`-elimination (`no_seven_clique_in_minDeg_13_n13`),
  Max-Cut halving, Brooks' theorem, matching-complement obstruction (`no_critical_7_le_12`), and a
  self-contained elementary proof that every `STS(13)` is 13-edge-colorable (`sts13_edgeColorable_13`,
  using 4 pairwise-disjoint 3-matchings plus 6-clique augmenting paths — requiring neither `STS(13)`
  classification nor brute-force search).
- Unified `threeUniform_colorable_11_to_14` and `threeUniform_colorable_le_14`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace ErdosFaberLovasz

open Finset

section MatchingColoringHelpers

variable {V : Type*} [DecidableEq V]

/-- If `Parts` is a finite collection of pairwise vertex-disjoint matchings covering `S ⊆ H.edges`,
then `H.restrict S hS` is `Parts.card`-edge-colorable. -/
theorem edgeColorable_of_matching_partition (H : LinearHypergraph V)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges)
    (Parts : Finset (Finset (Finset V)))
    (hcover : S ⊆ Parts.biUnion id)
    (hmatch : ∀ M ∈ Parts, ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) :
    EdgeColorable (H.restrict S hS) Parts.card := by
  classical
  let eqv := Parts.equivFin
  have hex : ∀ e : (H.restrict S hS).edges, ∃ M ∈ Parts, e.1 ∈ M := fun e => by
    have hmem := hcover e.2
    simpa [mem_biUnion] using hmem
  refine ⟨fun e => eqv ⟨Classical.choose (hex e), (Classical.choose_spec (hex e)).1⟩, ?_⟩
  intro e f hne hinter heq
  have hMeq : Classical.choose (hex e) = Classical.choose (hex f) := by
    have hsub := eqv.injective heq
    exact congrArg Subtype.val hsub
  have hM : Classical.choose (hex e) ∈ Parts := (Classical.choose_spec (hex e)).1
  have heM : e.1 ∈ Classical.choose (hex e) := (Classical.choose_spec (hex e)).2
  have hfM : f.1 ∈ Classical.choose (hex e) := hMeq ▸ (Classical.choose_spec (hex f)).2
  have hdisj := hmatch _ hM e.1 heM f.1 hfM hne
  rcases hinter with ⟨v, hv⟩
  rw [mem_inter] at hv
  exact disjoint_left.mp hdisj hv.1 hv.2

/-- A matching of disjoint pairs of vertex-disjoint hyperedges inside `S`. -/
def IsPairMatching (S : Finset (Finset V)) (M : Finset (Finset (Finset V))) : Prop :=
  (∀ p ∈ M, p ⊆ S ∧ p.card = 2 ∧ ∀ x ∈ p, ∀ y ∈ p, x ≠ y → Disjoint x y) ∧
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint p q)

theorem isPairMatching_biUnion_subset {S : Finset (Finset V)}
    {M : Finset (Finset (Finset V))} (hM : IsPairMatching S M) :
    M.biUnion id ⊆ S := by
  intro e he
  rcases mem_biUnion.mp he with ⟨p, hpM, hep⟩
  exact (hM.1 p hpM).1 hep

theorem isPairMatching_biUnion_card {S : Finset (Finset V)}
    {M : Finset (Finset (Finset V))} (hM : IsPairMatching S M) :
    (M.biUnion id).card = 2 * M.card := by
  have hpw : (M : Set (Finset (Finset V))).PairwiseDisjoint id :=
    fun p hp q hq hne => hM.2 p (mem_coe.mp hp) q (mem_coe.mp hq) hne
  rw [card_biUnion hpw]
  calc ∑ p ∈ M, p.card = ∑ _p ∈ M, 2 := sum_congr rfl fun p hp => (hM.1 p hp).2.1
    _ = M.card * 2 := by simp
    _ = 2 * M.card := Nat.mul_comm _ _

/-- Any pair-matching `M` of size `m` inside `S` yields an `(S.card - m)`-edge-coloring. -/
theorem edgeColorable_of_pairMatching (H : LinearHypergraph V)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges)
    {M : Finset (Finset (Finset V))} (hM : IsPairMatching S M) :
    EdgeColorable (H.restrict S hS) (S.card - M.card) := by
  let U := S \ M.biUnion id
  let Parts := M ∪ U.image (fun e => ({e} : Finset (Finset V)))
  have hcover : S ⊆ Parts.biUnion id := by
    intro e heS
    rw [mem_biUnion]
    by_cases heM : e ∈ M.biUnion id
    · rcases mem_biUnion.mp heM with ⟨p, hpM, hep⟩
      exact ⟨p, mem_union_left _ hpM, hep⟩
    · exact ⟨{e}, mem_union_right _ (mem_image.mpr ⟨e, mem_sdiff.mpr ⟨heS, heM⟩, rfl⟩),
        mem_singleton_self e⟩
  have hmatch : ∀ P ∈ Parts, ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint e f := by
    intro P hP e he f hf hne
    rcases mem_union.mp hP with hPM | hPU
    · exact (hM.1 P hPM).2.2 e he f hf hne
    · rcases mem_image.mp hPU with ⟨g, _, rfl⟩
      rw [mem_singleton] at he hf
      exact (hne (he.trans hf.symm)).elim
  have hUcard : U.card = S.card - 2 * M.card := by
    have hsp := card_sdiff_add_card_eq_card (isPairMatching_biUnion_subset hM)
    rw [isPairMatching_biUnion_card hM] at hsp
    change U.card + 2 * M.card = S.card at hsp
    omega
  have h2m : 2 * M.card ≤ S.card := by
    rw [← isPairMatching_biUnion_card hM]
    exact card_le_card (isPairMatching_biUnion_subset hM)
  have hParts_le : Parts.card ≤ S.card - M.card := by
    have h1 : Parts.card ≤ M.card + (U.image (fun e => ({e} : Finset (Finset V)))).card :=
      card_union_le M (U.image (fun e => ({e} : Finset (Finset V))))
    have h2 : (U.image (fun e => ({e} : Finset (Finset V)))).card ≤ U.card := card_image_le
    omega
  exact edgeColorable_mono hParts_le (edgeColorable_of_matching_partition H hS Parts hcover hmatch)

/-- A 3-edge matching `T ⊆ S` plus a pair-matching `M` inside `S \ T` yields an
`(S.card - M.card - 2)`-edge-coloring of `S`. -/
theorem edgeColorable_of_triple_and_pairMatching (H : LinearHypergraph V)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges)
    {T : Finset (Finset V)} (hTS : T ⊆ S) (hT3 : T.card = 3)
    (hTdisj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint x y)
    {M : Finset (Finset (Finset V))} (hM : IsPairMatching (S \ T) M) :
    EdgeColorable (H.restrict S hS) (S.card - M.card - 2) := by
  let U := (S \ T) \ M.biUnion id
  let Parts := insert T (M ∪ U.image (fun e => ({e} : Finset (Finset V))))
  have hcover : S ⊆ Parts.biUnion id := by
    intro e heS
    rw [mem_biUnion]
    by_cases heT : e ∈ T
    · exact ⟨T, mem_insert_self _ _, heT⟩
    · have heST : e ∈ S \ T := mem_sdiff.mpr ⟨heS, heT⟩
      by_cases heM : e ∈ M.biUnion id
      · rcases mem_biUnion.mp heM with ⟨p, hpM, hep⟩
        exact ⟨p, mem_insert_of_mem (mem_union_left _ hpM), hep⟩
      · exact ⟨{e}, mem_insert_of_mem (mem_union_right _
          (mem_image.mpr ⟨e, mem_sdiff.mpr ⟨heST, heM⟩, rfl⟩)), mem_singleton_self e⟩
  have hmatch : ∀ P ∈ Parts, ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint e f := by
    intro P hP e he f hf hne
    rcases mem_insert.mp hP with rfl | hP'
    · exact hTdisj e he f hf hne
    · rcases mem_union.mp hP' with hPM | hPU
      · exact (hM.1 P hPM).2.2 e he f hf hne
      · rcases mem_image.mp hPU with ⟨g, _, rfl⟩
        rw [mem_singleton] at he hf
        exact (hne (he.trans hf.symm)).elim
  have hSTcard : (S \ T).card = S.card - 3 := by
    have hsp := card_sdiff_add_card_eq_card hTS
    omega
  have h2m : 2 * M.card ≤ S.card - 3 := by
    rw [← hSTcard, ← isPairMatching_biUnion_card hM]
    exact card_le_card (isPairMatching_biUnion_subset hM)
  have hUcard : U.card = S.card - 3 - 2 * M.card := by
    have hsp := card_sdiff_add_card_eq_card (isPairMatching_biUnion_subset hM)
    rw [isPairMatching_biUnion_card hM, hSTcard] at hsp
    change U.card + 2 * M.card = S.card - 3 at hsp
    omega
  have hParts_le : Parts.card ≤ S.card - M.card - 2 := by
    have h0 : Parts.card ≤ (M ∪ U.image (fun e => ({e} : Finset (Finset V)))).card + 1 :=
      card_insert_le T (M ∪ U.image (fun e => ({e} : Finset (Finset V))))
    have h1 := card_union_le M (U.image (fun e => ({e} : Finset (Finset V))))
    have h2 : (U.image (fun e => ({e} : Finset (Finset V)))).card ≤ U.card := card_image_le
    have hS3 : 3 ≤ S.card := by rw [← hT3]; exact card_le_card hTS
    omega
  exact edgeColorable_mono hParts_le (edgeColorable_of_matching_partition H hS Parts hcover hmatch)

end MatchingColoringHelpers

/-! ### 1. Orders `n = 12` and `n = 14` via Brooks' Theorem + Max-Cut Halving -/

section Cases12And14

variable {V : Type*} [DecidableEq V]

/-- **3-Uniform EFL at `n = 12`**: `Δ(L(H)) ≤ 12` and `ω(L(H)) ≤ 7 < 13`, so Brooks' theorem
gives `EdgeColorable H 12` unconditionally. -/
theorem threeUniform_colorable_12 [Fintype V] (H : LinearHypergraph V)
    (hn12 : Fintype.card V = 12) (h3 : ∀ e ∈ H.edges, e.card = 3) :
    EdgeColorable H 12 := by
  have hres := edgeColorable_of_brooks H (Subset.refl H.edges) (Δ := 12) (by decide)
    (fun e he => by
      have hd := threeUniform_lineDegree_le H h3 he
      rw [hn12] at hd
      exact le_trans hd (by decide))
    (fun C hC hinter => by
      have hc := threeUniform_clique_le_max_seven H h3 hC hinter
      rw [hn12] at hc
      omega)
  simpa [LinearHypergraph.restrict] using hres

/-- **3-Uniform EFL at `n = 14`**: Max-Cut halving splits `H.edges = S₁ ⊔ S₂` with `Δ ≤ 7` on
each side while `ω(L(H)) ≤ 7 < 8`, so Brooks' theorem on each side gives `7 + 7 = 14`. -/
theorem threeUniform_colorable_14 [Fintype V] (H : LinearHypergraph V)
    (hn14 : Fintype.card V = 14) (h3 : ∀ e ∈ H.edges, e.card = 3) :
    EdgeColorable H 14 := by
  obtain ⟨S₁, hS1, hdeg1, hdeg2⟩ := threeUniform_bipartition_deg_le_7_n14 H (by omega) h3
  have hclq : ∀ C ⊆ H.edges, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) → C.card ≤ 7 := by
    intro C hC hinter
    have hc := threeUniform_clique_le_max_seven H h3 hC hinter
    rw [hn14] at hc
    omega
  have hc1 : EdgeColorable (H.restrict S₁ hS1) 7 :=
    edgeColorable_of_brooks H hS1 (Δ := 7) (by decide) hdeg1
      (fun C hCS => hclq C (Subset.trans hCS hS1))
  have hc2 : EdgeColorable (H.restrict (H.edges \ S₁) sdiff_subset) 7 :=
    edgeColorable_of_brooks H sdiff_subset (Δ := 7) (by decide) hdeg2
      (fun C hCS => hclq C (Subset.trans hCS sdiff_subset))
  exact edgeColorable_add_of_bipartition H hS1 hc1 hc2

end Cases12And14

/-! ### 2. Elementary Pure-Kernel 13-Edge-Colorability of Every `STS(13)` -/

section STS13Coloring

variable {V : Type*} [DecidableEq V]

/-- In any `STS(13)`, every vertex lies in exactly `6` triples. -/
theorem sts13_vertex_deg [Fintype V] (H : LinearHypergraph V)
    (hn13 : Fintype.card V = 13) (h3 : ∀ e ∈ H.edges, e.card = 3) (hcov : H.IsPairCovering)
    (v : V) : (H.edges.filter (fun e => v ∈ e)).card = 6 := by
  let Sv := H.edges.filter (fun e => v ∈ e)
  have hdisj : (Sv : Set (Finset V)).PairwiseDisjoint (fun e => e.erase v) := by
    intro e₁ h1 e₂ h2 hne
    rw [mem_coe, mem_filter] at h1 h2
    rw [Function.onFun, disjoint_left]
    intro x hx1 hx2
    rw [mem_erase] at hx1 hx2
    exact hne (H.unique_edge_of_pair hx1.1 h1.1 h2.1 hx1.2 h1.2 hx2.2 h2.2)
  have hbi : Sv.biUnion (fun e => e.erase v) = (univ : Finset V).erase v := by
    ext x
    simp only [mem_biUnion, mem_erase, mem_univ, and_true, Sv, mem_filter]
    constructor
    · rintro ⟨_, _, hxv, _⟩; exact hxv
    · intro hxv
      obtain ⟨e, he, hxe, hve⟩ := hcov x v hxv
      exact ⟨e, ⟨he, hve⟩, hxv, hxe⟩
  have hcard : (Sv.biUnion (fun e => e.erase v)).card = 12 := by
    rw [hbi, card_erase_of_mem (mem_univ v), card_univ, hn13]
  have hsum : (Sv.biUnion (fun e => e.erase v)).card = 2 * Sv.card := by
    rw [card_biUnion hdisj]
    calc ∑ e ∈ Sv, (e.erase v).card
        = ∑ _e ∈ Sv, 2 := sum_congr rfl fun e he => by
          have hf := mem_filter.mp he
          rw [card_erase_of_mem hf.2, h3 e hf.1]
      _ = Sv.card * 2 := by simp
      _ = 2 * Sv.card := Nat.mul_comm _ _
  change Sv.card = 6
  omega

/-- In any `STS(13)`, `|E| = 26`, every triple has `lineDegree = 15`, and every triple is disjoint
from exactly `10` other triples. -/
theorem sts13_degrees [Fintype V] (H : LinearHypergraph V)
    (hn13 : Fintype.card V = 13) (h3 : ∀ e ∈ H.edges, e.card = 3) (hcov : H.IsPairCovering) :
    H.edges.card = 26 ∧
    (∀ e ∈ H.edges, H.lineDegree e = 15) ∧
    (∀ e ∈ H.edges, (H.edges.filter (Disjoint e)).card = 10) := by
  have hE26 : H.edges.card = 26 := by
    have hiff := (threeUniform_isPairCovering_iff_card_edges H h3).mp hcov
    rw [hn13] at hiff
    have hch : (13 : ℕ).choose 2 = 78 := by decide
    omega
  have hld : ∀ e ∈ H.edges, H.lineDegree e = 15 := by
    intro e he
    have hdisj : (e : Set V).PairwiseDisjoint (fun v => (H.edges.erase e).filter (fun f => v ∈ f)) := by
      intro u hu v hv huv
      rw [Function.onFun, disjoint_left]
      intro f hf1 hf2
      rw [mem_filter, mem_erase] at hf1 hf2
      exact hf1.1.1 (H.unique_edge_of_pair huv hf1.1.2 he hf1.2 hf2.2 (mem_coe.mp hu) (mem_coe.mp hv))
    have hbi : e.biUnion (fun v => (H.edges.erase e).filter (fun f => v ∈ f)) =
        (H.edges.erase e).filter (fun f => (e ∩ f).Nonempty) := by
      ext f
      simp only [mem_biUnion, mem_filter, mem_inter, Finset.Nonempty]
      constructor
      · rintro ⟨v, hv, hf, hvf⟩; exact ⟨hf, ⟨v, hv, hvf⟩⟩
      · rintro ⟨hf, ⟨v, hv, hvf⟩⟩; exact ⟨v, hv, hf, hvf⟩
    change ((H.edges.erase e).filter (fun f => (e ∩ f).Nonempty)).card = 15
    rw [← hbi, card_biUnion hdisj]
    have hterm : ∀ v ∈ e, ((H.edges.erase e).filter (fun f => v ∈ f)).card = 5 := by
      intro v hv
      have hEq : (H.edges.erase e).filter (fun f => v ∈ f) =
          (H.edges.filter (fun f => v ∈ f)).erase e := by
        ext f; simp only [mem_filter, mem_erase]; tauto
      rw [hEq, card_erase_of_mem (mem_filter.mpr ⟨he, hv⟩), sts13_vertex_deg H hn13 h3 hcov v]
    calc ∑ v ∈ e, ((H.edges.erase e).filter (fun f => v ∈ f)).card
        = ∑ _v ∈ e, 5 := sum_congr rfl hterm
      _ = e.card * 5 := by simp
      _ = 15 := by rw [h3 e he]
  have hdisj10 : ∀ e ∈ H.edges, (H.edges.filter (Disjoint e)).card = 10 := by
    intro e he
    have hpart : (H.edges.erase e).filter (fun f => (e ∩ f).Nonempty) ∪
        H.edges.filter (Disjoint e) = H.edges.erase e := by
      ext f
      simp only [mem_union, mem_filter, mem_erase, Finset.disjoint_iff_inter_eq_empty,
        nonempty_iff_ne_empty]
      constructor
      · rintro (⟨⟨hfe, hf⟩, _⟩ | ⟨hf, hde⟩)
        · exact ⟨hfe, hf⟩
        · refine ⟨fun h => ?_, hf⟩
          subst h
          have hc := h3 f hf
          rw [inter_self] at hde
          rw [hde, card_empty] at hc
          omega
      · intro ⟨hfe, hf⟩
        by_cases hne : e ∩ f = ∅
        · exact Or.inr ⟨hf, hne⟩
        · exact Or.inl ⟨⟨hfe, hf⟩, hne⟩
    have hd : Disjoint ((H.edges.erase e).filter (fun f => (e ∩ f).Nonempty))
        (H.edges.filter (Disjoint e)) := by
      rw [disjoint_left]
      intro f hf1 hf2
      rw [mem_filter, nonempty_iff_ne_empty] at hf1
      rw [mem_filter, Finset.disjoint_iff_inter_eq_empty] at hf2
      exact hf1.2 hf2.2
    have hcard := card_union_of_disjoint hd
    rw [hpart, card_erase_of_mem he, hE26] at hcard
    have h15 := hld e he
    change ((H.edges.erase e).filter (fun f => (e ∩ f).Nonempty)).card = 15 at h15
    omega
  exact ⟨hE26, hld, hdisj10⟩

/-- In any `STS(13)`, any two disjoint triples `e, f` have exactly `3` triples disjoint from both. -/
theorem sts13_common_disjoint_card [Fintype V] (H : LinearHypergraph V)
    (hn13 : Fintype.card V = 13) (h3 : ∀ e ∈ H.edges, e.card = 3) (hcov : H.IsPairCovering)
    {e f : Finset V} (he : e ∈ H.edges) (hf : f ∈ H.edges) (hdef : Disjoint e f) :
    (H.edges.filter (fun g => Disjoint e g ∧ Disjoint f g)).card = 3 := by
  obtain ⟨hE26, hld, _⟩ := sts13_degrees H hn13 h3 hcov
  have hef_ne : e ≠ f := fun h => by
    subst h
    have hc := h3 e he
    have hbot := Finset.disjoint_iff_inter_eq_empty.mp hdef
    rw [inter_self] at hbot
    rw [hbot, card_empty] at hc; omega
  let Bef := H.edges.filter (fun g => (e ∩ g).Nonempty ∧ (f ∩ g).Nonempty)
  have hBef9 : Bef.card = 9 := by
    have hne_pair : ∀ p ∈ e ×ˢ f, p.1 ≠ p.2 := fun p hp heq =>
      disjoint_left.mp hdef (mem_product.mp hp).1 (heq ▸ (mem_product.mp hp).2)
    have hbij : (e ×ˢ f).card = Bef.card := by
      refine card_bij (fun p hp => Classical.choose (hcov p.1 p.2 (hne_pair p hp))) ?_ ?_ ?_
      · intro p hp
        have hs := Classical.choose_spec (hcov p.1 p.2 (hne_pair p hp))
        exact mem_filter.mpr ⟨hs.1,
          ⟨p.1, mem_inter.mpr ⟨(mem_product.mp hp).1, hs.2.1⟩⟩,
          ⟨p.2, mem_inter.mpr ⟨(mem_product.mp hp).2, hs.2.2⟩⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hs₁ := Classical.choose_spec (hcov p₁.1 p₁.2 (hne_pair p₁ hp₁))
        have hs₂ := Classical.choose_spec (hcov p₂.1 p₂.2 (hne_pair p₂ hp₂))
        set g := Classical.choose (hcov p₁.1 p₁.2 (hne_pair p₁ hp₁))
        have hg_eq : Classical.choose (hcov p₂.1 p₂.2 (hne_pair p₂ hp₂)) = g := heq.symm
        rw [hg_eq] at hs₂
        have hgne_e : g ≠ e := fun h =>
          disjoint_left.mp hdef (h ▸ hs₁.2.2) (mem_product.mp hp₁).2
        have hgne_f : g ≠ f := fun h =>
          disjoint_left.mp hdef (mem_product.mp hp₁).1 (h ▸ hs₁.2.1)
        have h1 : p₁.1 = p₂.1 := by
          by_contra hne
          have hsub : ({p₁.1, p₂.1} : Finset V) ⊆ e ∩ g := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_product.mp hp₁).1, hs₁.2.1⟩
            · exact mem_inter.mpr ⟨(mem_product.mp hp₂).1, hs₂.2.1⟩
          have h2 : 2 ≤ (e ∩ g).card := by
            calc 2 = ({p₁.1, p₂.1} : Finset V).card := (card_pair hne).symm
              _ ≤ (e ∩ g).card := card_le_card hsub
          have hlin := H.linear e he g hs₁.1 hgne_e.symm
          omega
        have h2 : p₁.2 = p₂.2 := by
          by_contra hne
          have hsub : ({p₁.2, p₂.2} : Finset V) ⊆ f ∩ g := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_product.mp hp₁).2, hs₁.2.2⟩
            · exact mem_inter.mpr ⟨(mem_product.mp hp₂).2, hs₂.2.2⟩
          have hc : 2 ≤ (f ∩ g).card := by
            calc 2 = ({p₁.2, p₂.2} : Finset V).card := (card_pair hne).symm
              _ ≤ (f ∩ g).card := card_le_card hsub
          have hlin := H.linear f hf g hs₁.1 hgne_f.symm
          omega
        exact Prod.ext h1 h2
      · intro g hg
        rcases mem_filter.mp hg with ⟨hgH, ⟨u, hu⟩, ⟨v, hv⟩⟩
        rw [mem_inter] at hu hv
        have huv : u ≠ v := fun h => disjoint_left.mp hdef hu.1 (h ▸ hv.1)
        refine ⟨(u, v), mem_product.mpr ⟨hu.1, hv.1⟩, ?_⟩
        have hs := Classical.choose_spec (hcov u v huv)
        exact H.unique_edge_of_pair huv hs.1 hgH hs.2.1 hs.2.2 hu.2 hv.2
    rw [← hbij, card_product, h3 e he, h3 f hf]
  let Ne := (H.edges.erase e).filter (fun g => (e ∩ g).Nonempty)
  let Nf := (H.edges.erase f).filter (fun g => (f ∩ g).Nonempty)
  let Be := Ne.filter (Disjoint f)
  let Bf := Nf.filter (Disjoint e)
  have hNe_split : Ne.card = Bef.card + Be.card := by
    have hdisj : Disjoint Bef Be := by
      rw [disjoint_left]
      intro g hg1 hg2
      rcases (mem_filter.mp hg1).2.2 with ⟨v, hv⟩
      rw [mem_inter] at hv
      exact disjoint_left.mp (mem_filter.mp hg2).2 hv.1 hv.2
    have hun : Bef ∪ Be = Ne := by
      ext g
      simp only [Bef, Be, Ne, mem_union, mem_filter, mem_erase,
        Finset.disjoint_iff_inter_eq_empty, nonempty_iff_ne_empty]
      constructor
      · rintro (⟨hgH, hge, hgf⟩ | ⟨⟨⟨hge_ne, hgH⟩, hge⟩, _⟩)
        · refine ⟨⟨fun h => ?_, hgH⟩, hge⟩
          subst h
          exact hgf (by rw [inter_comm]; exact Finset.disjoint_iff_inter_eq_empty.mp hdef)
        · exact ⟨⟨hge_ne, hgH⟩, hge⟩
      · rintro ⟨⟨hge_ne, hgH⟩, hge⟩
        by_cases hgf : f ∩ g = ∅
        · exact Or.inr ⟨⟨⟨hge_ne, hgH⟩, hge⟩, hgf⟩
        · exact Or.inl ⟨hgH, hge, hgf⟩
    rw [← hun, card_union_of_disjoint hdisj]
  have hNf_split : Nf.card = Bef.card + Bf.card := by
    have hdisj : Disjoint Bef Bf := by
      rw [disjoint_left]
      intro g hg1 hg2
      rcases (mem_filter.mp hg1).2.1 with ⟨v, hv⟩
      rw [mem_inter] at hv
      exact disjoint_left.mp (mem_filter.mp hg2).2 hv.1 hv.2
    have hun : Bef ∪ Bf = Nf := by
      ext g
      simp only [Bef, Bf, Nf, mem_union, mem_filter, mem_erase,
        Finset.disjoint_iff_inter_eq_empty, nonempty_iff_ne_empty]
      constructor
      · rintro (⟨hgH, hge, hgf⟩ | ⟨⟨⟨hgf_ne, hgH⟩, hgf⟩, _⟩)
        · refine ⟨⟨fun h => ?_, hgH⟩, hgf⟩
          subst h
          exact hge (Finset.disjoint_iff_inter_eq_empty.mp hdef)
        · exact ⟨⟨hgf_ne, hgH⟩, hgf⟩
      · rintro ⟨⟨hgf_ne, hgH⟩, hgf⟩
        by_cases hge : e ∩ g = ∅
        · exact Or.inr ⟨⟨⟨hgf_ne, hgH⟩, hgf⟩, hge⟩
        · exact Or.inl ⟨hgH, hge, hgf⟩
    rw [← hun, card_union_of_disjoint hdisj]
  have hBe6 : Be.card = 6 := by
    have h15 := hld e he; change Ne.card = 15 at h15; omega
  have hBf6 : Bf.card = 6 := by
    have h15 := hld f hf; change Nf.card = 15 at h15; omega
  let A := H.edges.filter (fun g => Disjoint e g ∧ Disjoint f g)
  let Cov := ({e, f} : Finset (Finset V)) ∪ (Bef ∪ (Be ∪ Bf))
  have hCov_eq : Cov ∪ A = H.edges := by
    ext g
    simp only [Cov, A, Bef, Be, Bf, Ne, Nf, mem_union, mem_insert, mem_singleton,
      mem_filter, mem_erase, Finset.disjoint_iff_inter_eq_empty, nonempty_iff_ne_empty]
    constructor
    · rintro (((rfl | rfl) | ⟨hgH, _, _⟩ | ⟨⟨⟨_, hgH⟩, _⟩, _⟩ | ⟨⟨⟨_, hgH⟩, _⟩, _⟩) | ⟨hgH, _, _⟩)
      · exact he
      · exact hf
      · exact hgH
      · exact hgH
      · exact hgH
      · exact hgH
    · intro hgH
      by_cases hge : g = e
      · exact Or.inl (Or.inl (Or.inl hge))
      · by_cases hgf : g = f
        · exact Or.inl (Or.inl (Or.inr hgf))
        · by_cases hie : e ∩ g = ∅ <;> by_cases hif : f ∩ g = ∅
          · exact Or.inr ⟨hgH, hie, hif⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨⟨⟨hgf, hgH⟩, hif⟩, hie⟩)))
          · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨⟨⟨hge, hgH⟩, hie⟩, hif⟩)))
          · exact Or.inl (Or.inr (Or.inl ⟨hgH, hie, hif⟩))
  have hCov_disj_A : Disjoint Cov A := by
    rw [disjoint_left]
    intro g hgC hgA
    have hgA' := (mem_filter.mp hgA).2
    have hne_e : e ∩ e ≠ ∅ := by
      rw [inter_self]; intro h; have := h3 e he; rw [h, card_empty] at this; omega
    have hne_f : f ∩ f ≠ ∅ := by
      rw [inter_self]; intro h; have := h3 f hf; rw [h, card_empty] at this; omega
    simp only [Cov, Bef, Be, Bf, Ne, Nf, mem_union, mem_insert, mem_singleton, mem_filter,
      mem_erase, nonempty_iff_ne_empty] at hgC
    have hde := Finset.disjoint_iff_inter_eq_empty.mp hgA'.1
    have hdf := Finset.disjoint_iff_inter_eq_empty.mp hgA'.2
    rcases hgC with (rfl | rfl) | ⟨_, h1, _⟩ | ⟨⟨_, h1⟩, _⟩ | ⟨⟨_, h1⟩, _⟩
    · exact hne_e hde
    · exact hne_f hdf
    · exact h1 hde
    · exact h1 hde
    · exact h1 hdf
  have hCov_card : Cov.card = 23 := by
    have hd_Be_Bf : Disjoint Be Bf := by
      rw [disjoint_left]; intro g hg1 hg2
      have h1 := (mem_filter.mp (mem_filter.mp hg1).1).2
      have h2 := (mem_filter.mp hg2).2
      exact (nonempty_iff_ne_empty.mp h1) (Finset.disjoint_iff_inter_eq_empty.mp h2)
    have hd_Bef_rest : Disjoint Bef (Be ∪ Bf) := by
      rw [disjoint_union_right]
      constructor
      · rw [disjoint_left]; intro g hg1 hg2
        exact (nonempty_iff_ne_empty.mp (mem_filter.mp hg1).2.2)
          (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hg2).2)
      · rw [disjoint_left]; intro g hg1 hg2
        exact (nonempty_iff_ne_empty.mp (mem_filter.mp hg1).2.1)
          (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hg2).2)
    have hd_ef_rest : Disjoint ({e, f} : Finset (Finset V)) (Bef ∪ (Be ∪ Bf)) := by
      rw [disjoint_left]; intro g hg1 hg2
      simp only [mem_insert, mem_singleton] at hg1
      simp only [Bef, Be, Bf, Ne, Nf, mem_union, mem_filter, mem_erase,
        nonempty_iff_ne_empty] at hg2
      rcases hg1 with rfl | rfl
      · rcases hg2 with ⟨_, _, h2⟩ | ⟨⟨⟨h, _⟩, _⟩, _⟩ | ⟨⟨_, h2⟩, _⟩
        · exact h2 (by rw [inter_comm]; exact Finset.disjoint_iff_inter_eq_empty.mp hdef)
        · exact h rfl
        · exact h2 (by rw [inter_comm]; exact Finset.disjoint_iff_inter_eq_empty.mp hdef)
      · rcases hg2 with ⟨_, h1, _⟩ | ⟨⟨_, h1⟩, _⟩ | ⟨⟨⟨h, _⟩, _⟩, _⟩
        · exact h1 (Finset.disjoint_iff_inter_eq_empty.mp hdef)
        · exact h1 (Finset.disjoint_iff_inter_eq_empty.mp hdef)
        · exact h rfl
    rw [card_union_of_disjoint hd_ef_rest, card_pair hef_ne,
      card_union_of_disjoint hd_Bef_rest, card_union_of_disjoint hd_Be_Bf,
      hBef9, hBe6, hBf6]
  have htot := card_union_of_disjoint hCov_disj_A
  rw [hCov_eq, hE26, hCov_card] at htot
  change A.card = 3
  omega

/-- Every `STS(13)` contains `4` pairwise-disjoint 3-matchings (`130 - 3 * 37 = 19 > 0`). -/
theorem sts13_exists_four_disjoint_threeMatchings [Fintype V] (H : LinearHypergraph V)
    (hn13 : Fintype.card V = 13) (h3 : ∀ e ∈ H.edges, e.card = 3) (hcov : H.IsPairCovering) :
    ∃ M₁ M₂ M₃ M₄ : Finset (Finset V),
      M₁ ⊆ H.edges ∧ M₂ ⊆ H.edges ∧ M₃ ⊆ H.edges ∧ M₄ ⊆ H.edges ∧
      M₁.card = 3 ∧ M₂.card = 3 ∧ M₃.card = 3 ∧ M₄.card = 3 ∧
      (∀ e ∈ M₁, ∀ f ∈ M₁, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ M₂, ∀ f ∈ M₂, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ M₃, ∀ f ∈ M₃, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ M₄, ∀ f ∈ M₄, e ≠ f → Disjoint e f) ∧
      Disjoint M₁ M₂ ∧ Disjoint M₁ M₃ ∧ Disjoint M₁ M₄ ∧
      Disjoint M₂ M₃ ∧ Disjoint M₂ M₄ ∧ Disjoint M₃ M₄ := by
  classical
  obtain ⟨hE26, _, hdisj10⟩ := sts13_degrees H hn13 h3 hcov
  let M3 := (H.edges.powersetCard 3).filter
    (fun M => ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint x y)
  have hpair3 : ∀ e ∈ H.edges, ∀ f ∈ H.edges, Disjoint e f →
      (M3.filter (fun M => e ∈ M ∧ f ∈ M)).card = 3 := by
    intro e he f hf hdef
    have hef_ne : e ≠ f := fun h => by
      subst h; have := h3 e he
      have hbot := Finset.disjoint_iff_inter_eq_empty.mp hdef
      rw [inter_self] at hbot; rw [hbot, card_empty] at this; omega
    let A := H.edges.filter (fun g => Disjoint e g ∧ Disjoint f g)
    have hA3 : A.card = 3 := sts13_common_disjoint_card H hn13 h3 hcov he hf hdef
    have hbij : A.card = (M3.filter (fun M => e ∈ M ∧ f ∈ M)).card := by
      refine card_bij (fun g _ => ({e, f, g} : Finset (Finset V))) ?_ ?_ ?_
      · intro g hg
        rcases mem_filter.mp hg with ⟨hgH, hdeg, hdfg⟩
        have heg_ne : e ≠ g := fun h => by
          subst h; have := h3 e he
          have hbot := Finset.disjoint_iff_inter_eq_empty.mp hdeg
          rw [inter_self] at hbot; rw [hbot, card_empty] at this; omega
        have hfg_ne : f ≠ g := fun h => by
          subst h; have := h3 f hf
          have hbot := Finset.disjoint_iff_inter_eq_empty.mp hdfg
          rw [inter_self] at hbot; rw [hbot, card_empty] at this; omega
        have hcard3 : ({e, f, g} : Finset (Finset V)).card = 3 := by
          rw [card_insert_of_notMem, card_pair hfg_ne]
          simp [hef_ne, heg_ne]
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hcard3⟩, ?_⟩,
          by simp, by simp⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · intro x hx y hy hxy
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact hdef
          · exact hdeg
          · exact hdef.symm
          · exact (hxy rfl).elim
          · exact hdfg
          · exact hdeg.symm
          · exact hdfg.symm
          · exact (hxy rfl).elim
      · intro g₁ hg₁ g₂ hg₂ heq
        have hg1_ne_e : g₁ ≠ e := fun h => by
          subst h; have := h3 g₁ (mem_filter.mp hg₁).1
          have hbot := Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hg₁).2.1
          rw [inter_self] at hbot; rw [hbot, card_empty] at this; omega
        have hg1_ne_f : g₁ ≠ f := fun h => by
          subst h; have := h3 g₁ (mem_filter.mp hg₁).1
          have hbot := Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hg₁).2.2
          rw [inter_self] at hbot; rw [hbot, card_empty] at this; omega
        have hmem : g₁ ∈ ({e, f, g₂} : Finset (Finset V)) := by
          rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | h
        · exact (hg1_ne_e rfl).elim
        · exact (hg1_ne_f rfl).elim
        · exact h
      · intro M hM
        rcases mem_filter.mp hM with ⟨hM3, heM, hfM⟩
        rcases mem_filter.mp hM3 with ⟨hMpc, hMdisj⟩
        rcases mem_powersetCard.mp hMpc with ⟨hMsub, hMcard⟩
        have hcard1 : ((M.erase e).erase f).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hef_ne.symm, hfM⟩), card_erase_of_mem heM, hMcard]
        obtain ⟨g, hgEq⟩ := card_eq_one.mp hcard1
        have hg_er : g ∈ (M.erase e).erase f := by rw [hgEq]; exact mem_singleton_self g
        have hgf_ne : g ≠ f := (mem_erase.mp hg_er).1
        have hge_ne : g ≠ e := (mem_erase.mp (mem_erase.mp hg_er).2).1
        have hgM : g ∈ M := (mem_erase.mp (mem_erase.mp hg_er).2).2
        refine ⟨g, mem_filter.mpr ⟨hMsub hgM, hMdisj e heM g hgM hge_ne.symm,
          hMdisj f hfM g hgM hgf_ne.symm⟩, ?_⟩
        ext x
        constructor
        · intro hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · intro hxM
          by_cases hxe : x = e
          · subst hxe; simp
          · by_cases hxf : x = f
            · subst hxf; simp
            · have hxin : x ∈ (M.erase e).erase f :=
                mem_erase.mpr ⟨hxf, mem_erase.mpr ⟨hxe, hxM⟩⟩
              rw [hgEq, mem_singleton] at hxin
              subst hxin; simp
    omega
  have hsingle15 : ∀ e ∈ H.edges, (M3.filter (fun M => e ∈ M)).card = 15 := by
    intro e he
    let Fe := M3.filter (fun M => e ∈ M)
    let De := H.edges.filter (Disjoint e)
    have hsum1 : ∑ f ∈ De, (M3.filter (fun M => e ∈ M ∧ f ∈ M)).card = 30 := by
      calc ∑ f ∈ De, (M3.filter (fun M => e ∈ M ∧ f ∈ M)).card
          = ∑ _f ∈ De, 3 := sum_congr rfl fun f hf =>
            hpair3 e he f (mem_filter.mp hf).1 (mem_filter.mp hf).2
        _ = De.card * 3 := by simp
        _ = 30 := by rw [hdisj10 e he]
    have hsum2 : ∑ f ∈ De, (M3.filter (fun M => e ∈ M ∧ f ∈ M)).card = 2 * Fe.card := by
      calc ∑ f ∈ De, (M3.filter (fun M => e ∈ M ∧ f ∈ M)).card
          = ∑ f ∈ De, ∑ M ∈ Fe, if f ∈ M then 1 else 0 :=
            sum_congr rfl fun f _ => by
              rw [card_eq_sum_ones, sum_filter]
              have hEq : M3.filter (fun M => e ∈ M ∧ f ∈ M) = Fe.filter (fun M => f ∈ M) := by
                ext M; simp only [Fe, mem_filter]; tauto
              rw [← sum_filter, hEq, sum_filter]
        _ = ∑ M ∈ Fe, ∑ f ∈ De, if f ∈ M then 1 else 0 := sum_comm
        _ = ∑ M ∈ Fe, (De.filter (fun f => f ∈ M)).card :=
            sum_congr rfl fun M _ => by rw [← sum_filter, card_eq_sum_ones]
        _ = ∑ _M ∈ Fe, 2 := sum_congr rfl fun M hM => by
            rcases mem_filter.mp hM with ⟨hM3, heM⟩
            rcases mem_filter.mp hM3 with ⟨hMpc, hMdisj⟩
            rcases mem_powersetCard.mp hMpc with ⟨hMsub, hMcard⟩
            have hEq : De.filter (fun f => f ∈ M) = M.erase e := by
              ext f
              simp only [De, mem_filter, mem_erase]
              constructor
              · rintro ⟨⟨_, hdef⟩, hfM⟩
                refine ⟨fun h => ?_, hfM⟩
                subst h; have := h3 f (hMsub hfM)
                have hbot := Finset.disjoint_iff_inter_eq_empty.mp hdef
                rw [inter_self] at hbot; rw [hbot, card_empty] at this; omega
              · rintro ⟨hfe, hfM⟩
                exact ⟨⟨hMsub hfM, hMdisj e heM f hfM hfe.symm⟩, hfM⟩
            rw [hEq, card_erase_of_mem heM, hMcard]
        _ = Fe.card * 2 := by simp
        _ = 2 * Fe.card := Nat.mul_comm _ _
    change Fe.card = 15
    omega
  have hM3_130 : M3.card = 130 := by
    have hsum1 : ∑ e ∈ H.edges, (M3.filter (fun M => e ∈ M)).card = 390 := by
      calc ∑ e ∈ H.edges, (M3.filter (fun M => e ∈ M)).card
          = ∑ _e ∈ H.edges, 15 := sum_congr rfl hsingle15
        _ = H.edges.card * 15 := by simp
        _ = 390 := by rw [hE26]
    have hsum2 : ∑ e ∈ H.edges, (M3.filter (fun M => e ∈ M)).card = 3 * M3.card := by
      calc ∑ e ∈ H.edges, (M3.filter (fun M => e ∈ M)).card
          = ∑ e ∈ H.edges, ∑ M ∈ M3, if e ∈ M then 1 else 0 :=
            sum_congr rfl fun e _ => by rw [card_eq_sum_ones, sum_filter]
        _ = ∑ M ∈ M3, ∑ e ∈ H.edges, if e ∈ M then 1 else 0 := sum_comm
        _ = ∑ M ∈ M3, (H.edges.filter (fun e => e ∈ M)).card :=
            sum_congr rfl fun M _ => by rw [← sum_filter, card_eq_sum_ones]
        _ = ∑ _M ∈ M3, 3 := sum_congr rfl fun M hM => by
            rcases mem_powersetCard.mp (mem_filter.mp hM).1 with ⟨hMsub, hMcard⟩
            have hEq : H.edges.filter (fun e => e ∈ M) = M := by
              ext e; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hMsub h, h⟩⟩
            rw [hEq, hMcard]
        _ = M3.card * 3 := by simp
        _ = 3 * M3.card := Nat.mul_comm _ _
    omega
  have hhit37 : ∀ M ∈ M3, (M3.filter (fun N => ¬ Disjoint M N)).card ≤ 37 := by
    intro M hM
    rcases mem_filter.mp hM with ⟨hMpc, hMdisj⟩
    rcases mem_powersetCard.mp hMpc with ⟨hMsub, hMcard⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hMcard
    let Fa := M3.filter (fun N => a ∈ N)
    let Fb := M3.filter (fun N => b ∈ N)
    let Fc := M3.filter (fun N => c ∈ N)
    have hsub_hit : M3.filter (fun N => ¬ Disjoint ({a, b, c} : Finset (Finset V)) N) ⊆
        (Fa ∪ Fb) ∪ Fc := by
      intro N hN
      rcases mem_filter.mp hN with ⟨hNM3, hnd⟩
      rw [not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hx1, hx2⟩
      simp only [mem_insert, mem_singleton] at hx1
      rcases hx1 with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hNM3, hx2⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hNM3, hx2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hNM3, hx2⟩)
    have haH : a ∈ H.edges := hMsub (by simp)
    have hbH : b ∈ H.edges := hMsub (by simp)
    have hcH : c ∈ H.edges := hMsub (by simp)
    have hdab : Disjoint a b := hMdisj a (by simp) b (by simp) hab
    have hdac : Disjoint a c := hMdisj a (by simp) c (by simp) hac
    have hdbc : Disjoint b c := hMdisj b (by simp) c (by simp) hbc
    have hFa : Fa.card = 15 := hsingle15 a haH
    have hFb : Fb.card = 15 := hsingle15 b hbH
    have hFc : Fc.card = 15 := hsingle15 c hcH
    have hFab : (Fa ∩ Fb).card = 3 := by
      have hEq : Fa ∩ Fb = M3.filter (fun N => a ∈ N ∧ b ∈ N) := by
        ext N; simp only [Fa, Fb, mem_inter, mem_filter]; tauto
      rw [hEq]; exact hpair3 a haH b hbH hdab
    have hFac : (Fa ∩ Fc).card = 3 := by
      have hEq : Fa ∩ Fc = M3.filter (fun N => a ∈ N ∧ c ∈ N) := by
        ext N; simp only [Fa, Fc, mem_inter, mem_filter]; tauto
      rw [hEq]; exact hpair3 a haH c hcH hdac
    have hFbc : (Fb ∩ Fc).card = 3 := by
      have hEq : Fb ∩ Fc = M3.filter (fun N => b ∈ N ∧ c ∈ N) := by
        ext N; simp only [Fb, Fc, mem_inter, mem_filter]; tauto
      rw [hEq]; exact hpair3 b hbH c hcH hdbc
    have hFabc : (Fa ∩ Fb ∩ Fc).card = 1 := by
      have hEq : Fa ∩ Fb ∩ Fc = {{a, b, c}} := by
        ext N
        simp only [Fa, Fb, Fc, mem_inter, mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨⟨hN3, haN⟩, _, hbN⟩, _, hcN⟩
          have hNcard := (mem_powersetCard.mp (mem_filter.mp hN3).1).2
          have hsub : ({a, b, c} : Finset (Finset V)) ⊆ N := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          exact (eq_of_subset_of_card_le hsub (by rw [hNcard, hMcard])).symm
        · rintro rfl
          exact ⟨⟨⟨hM, by simp⟩, hM, by simp⟩, hM, by simp⟩
      rw [hEq, card_singleton]
    have h1 := card_union_add_card_inter Fa Fb
    have h2 := card_union_add_card_inter (Fa ∪ Fb) Fc
    have h3i : (Fa ∪ Fb) ∩ Fc = (Fa ∩ Fc) ∪ (Fb ∩ Fc) := union_inter_distrib_right Fa Fb Fc
    have h4 := card_union_add_card_inter (Fa ∩ Fc) (Fb ∩ Fc)
    have h5i : (Fa ∩ Fc) ∩ (Fb ∩ Fc) = Fa ∩ Fb ∩ Fc := by
      ext N; simp only [mem_inter]; tauto
    rw [h5i, hFac, hFbc, hFabc] at h4
    rw [h3i] at h2
    have hle := card_le_card hsub_hit
    omega
  -- Greedily choose `M₁, M₂, M₃, M₄` from `M3`.
  obtain ⟨M₁, hM₁⟩ := card_pos.mp (by omega : 0 < M3.card)
  let H1 := M3.filter (fun N => ¬ Disjoint M₁ N)
  have h2_ne : (M3 \ H1).Nonempty := by
    apply card_pos.mp
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun N => ¬ Disjoint M₁ N) M3)
    have hle : H1.card ≤ 37 := hhit37 M₁ hM₁
    change (M3 \ H1).card + H1.card = M3.card at h1
    omega
  obtain ⟨M₂, hM₂_sd⟩ := h2_ne
  have hM₂ : M₂ ∈ M3 := (mem_sdiff.mp hM₂_sd).1
  have hd12 : Disjoint M₁ M₂ := Classical.byContradiction fun h =>
    (mem_sdiff.mp hM₂_sd).2 (mem_filter.mpr ⟨hM₂, h⟩)
  let H2 := M3.filter (fun N => ¬ Disjoint M₂ N)
  have h3_ne : (M3 \ (H1 ∪ H2)).Nonempty := by
    apply card_pos.mp
    have hsub : H1 ∪ H2 ⊆ M3 := union_subset (filter_subset _ _) (filter_subset _ _)
    have h1 := card_sdiff_add_card_eq_card hsub
    have hu := card_union_le H1 H2
    have hl1 : H1.card ≤ 37 := hhit37 M₁ hM₁
    have hl2 : H2.card ≤ 37 := hhit37 M₂ hM₂
    omega
  obtain ⟨M₃, hM₃_sd⟩ := h3_ne
  have hM₃ : M₃ ∈ M3 := (mem_sdiff.mp hM₃_sd).1
  have hd13 : Disjoint M₁ M₃ := Classical.byContradiction fun h =>
    (mem_sdiff.mp hM₃_sd).2 (mem_union_left _ (mem_filter.mpr ⟨hM₃, h⟩))
  have hd23 : Disjoint M₂ M₃ := Classical.byContradiction fun h =>
    (mem_sdiff.mp hM₃_sd).2 (mem_union_right _ (mem_filter.mpr ⟨hM₃, h⟩))
  let H3 := M3.filter (fun N => ¬ Disjoint M₃ N)
  have h4_ne : (M3 \ (H1 ∪ H2 ∪ H3)).Nonempty := by
    apply card_pos.mp
    have hsub : H1 ∪ H2 ∪ H3 ⊆ M3 :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have h1 := card_sdiff_add_card_eq_card hsub
    have hu1 := card_union_le (H1 ∪ H2) H3
    have hu2 := card_union_le H1 H2
    have hl1 : H1.card ≤ 37 := hhit37 M₁ hM₁
    have hl2 : H2.card ≤ 37 := hhit37 M₂ hM₂
    have hl3 : H3.card ≤ 37 := hhit37 M₃ hM₃
    omega
  obtain ⟨M₄, hM₄_sd⟩ := h4_ne
  have hM₄ : M₄ ∈ M3 := (mem_sdiff.mp hM₄_sd).1
  have hd14 : Disjoint M₁ M₄ := Classical.byContradiction fun h =>
    (mem_sdiff.mp hM₄_sd).2 (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hM₄, h⟩)))
  have hd24 : Disjoint M₂ M₄ := Classical.byContradiction fun h =>
    (mem_sdiff.mp hM₄_sd).2 (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hM₄, h⟩)))
  have hd34 : Disjoint M₃ M₄ := Classical.byContradiction fun h =>
    (mem_sdiff.mp hM₄_sd).2 (mem_union_right _ (mem_filter.mpr ⟨hM₄, h⟩))
  exact ⟨M₁, M₂, M₃, M₄,
    (mem_powersetCard.mp (mem_filter.mp hM₁).1).1,
    (mem_powersetCard.mp (mem_filter.mp hM₂).1).1,
    (mem_powersetCard.mp (mem_filter.mp hM₃).1).1,
    (mem_powersetCard.mp (mem_filter.mp hM₄).1).1,
    (mem_powersetCard.mp (mem_filter.mp hM₁).1).2,
    (mem_powersetCard.mp (mem_filter.mp hM₂).1).2,
    (mem_powersetCard.mp (mem_filter.mp hM₃).1).2,
    (mem_powersetCard.mp (mem_filter.mp hM₄).1).2,
    (mem_filter.mp hM₁).2, (mem_filter.mp hM₂).2,
    (mem_filter.mp hM₃).2, (mem_filter.mp hM₄).2,
    hd12, hd13, hd14, hd23, hd24, hd34⟩

/-- Universal `≥ 2`-disjointness to any 6-clique in an `STS(13)`: if `U ⊆ H.edges` is a
pairwise-intersecting family of `6` triples and `w ∈ H.edges \ U`, then `w` is disjoint from at
least `2` triples of `U`. -/
theorem sts13_sixClique_disjoint_ge_two [Fintype V] (H : LinearHypergraph V)
    (hn13 : Fintype.card V = 13) (h3 : ∀ e ∈ H.edges, e.card = 3) (hcov : H.IsPairCovering)
    {U : Finset (Finset V)} (hU : U ⊆ H.edges) (hU6 : U.card = 6)
    (hUclq : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (a ∩ b).Nonempty)
    {w : Finset V} (hwH : w ∈ H.edges) (hwU : w ∉ U) :
    2 ≤ (U.filter (Disjoint w)).card := by
  obtain ⟨hE26, hld, _⟩ := sts13_degrees H hn13 h3 hcov
  have hnoclq7 : ∀ C ⊆ H.edges, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) → C.card ≤ 6 :=
    fun C hC hinter => no_seven_clique_in_minDeg_13_n13 H hn13 h3 (Subset.refl H.edges)
      (card_pos.mp (by omega))
      (fun e he => by have := hld e he; change ((H.edges.erase e).filter _).card = 15 at this; omega)
      hC hinter
  -- Bound the intersecting count `U.filter (fun e => (w ∩ e).Nonempty)` by `4`:
  suffices hmeet : (U.filter (fun e => (w ∩ e).Nonempty)).card ≤ 4 by
    have hdisj : Disjoint (U.filter (fun e => (w ∩ e).Nonempty)) (U.filter (Disjoint w)) := by
      rw [disjoint_left]; intro e h1 h2
      exact (nonempty_iff_ne_empty.mp (mem_filter.mp h1).2)
        (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp h2).2)
    have hun : U.filter (fun e => (w ∩ e).Nonempty) ∪ U.filter (Disjoint w) = U := by
      ext e
      simp only [mem_union, mem_filter, nonempty_iff_ne_empty, Finset.disjoint_iff_inter_eq_empty]
      tauto
    have hc := card_union_of_disjoint hdisj
    rw [hun, hU6] at hc
    omega
  by_cases hstar : ∃ v : V, ∀ e ∈ U, v ∈ e
  · -- Case 1: `U` is a star at `v`. Since `deg_H(v) = 6`, `U = Star(v)` so `v ∉ w`.
    rcases hstar with ⟨v, hvAll⟩
    have hU_eq : U = H.edges.filter (fun e => v ∈ e) :=
      eq_of_subset_of_card_le (fun e he => mem_filter.mpr ⟨hU he, hvAll e he⟩)
        (by rw [sts13_vertex_deg H hn13 h3 hcov v, hU6])
    have hvw : v ∉ w := fun h => hwU (hU_eq ▸ mem_filter.mpr ⟨hwH, h⟩)
    have hle3 : (U.filter (fun e => (w ∩ e).Nonempty)).card ≤ w.card := by
      have hbi : U.filter (fun e => (w ∩ e).Nonempty) ⊆
          w.biUnion (fun x => U.filter (fun e => x ∈ e)) := by
        intro e he
        rcases mem_filter.mp he with ⟨heU, ⟨x, hx⟩⟩
        rw [mem_inter] at hx
        exact mem_biUnion.mpr ⟨x, hx.1, mem_filter.mpr ⟨heU, hx.2⟩⟩
      calc (U.filter (fun e => (w ∩ e).Nonempty)).card
          ≤ (w.biUnion (fun x => U.filter (fun e => x ∈ e))).card := card_le_card hbi
        _ ≤ ∑ x ∈ w, (U.filter (fun e => x ∈ e)).card := card_biUnion_le
        _ ≤ ∑ _x ∈ w, 1 := sum_le_sum fun x hx => by
            apply card_le_one.mpr
            intro e₁ h1 e₂ h2
            rw [mem_filter] at h1 h2
            have hxv : x ≠ v := fun h => hvw (h ▸ hx)
            exact H.unique_edge_of_pair hxv (hU h1.1) (hU h2.1) h1.2 (hvAll e₁ h1.1)
              h2.2 (hvAll e₂ h2.1)
        _ = w.card := by simp
    rw [h3 w hwH] at hle3
    omega
  · -- Case 2: `U` is not a star.
    push_neg at hstar
    have hdU_le3 : ∀ v : V, (U.filter (fun e => v ∈ e)).card ≤ 3 := by
      intro v
      obtain ⟨e₀, he₀U, hve₀⟩ := hstar v
      have hbi : U.filter (fun e => v ∈ e) ⊆
          e₀.biUnion (fun x => (U.filter (fun e => v ∈ e)).filter (fun e => x ∈ e)) := by
        intro e he
        have heU := (mem_filter.mp he).1
        have hene : e ≠ e₀ := fun h => hve₀ (h ▸ (mem_filter.mp he).2)
        obtain ⟨x, hx⟩ := hUclq e heU e₀ he₀U hene
        rw [mem_inter] at hx
        exact mem_biUnion.mpr ⟨x, hx.2, mem_filter.mpr ⟨he, hx.1⟩⟩
      calc (U.filter (fun e => v ∈ e)).card
          ≤ (e₀.biUnion (fun x => (U.filter (fun e => v ∈ e)).filter (fun e => x ∈ e))).card :=
            card_le_card hbi
        _ ≤ ∑ x ∈ e₀, ((U.filter (fun e => v ∈ e)).filter (fun e => x ∈ e)).card := card_biUnion_le
        _ ≤ ∑ _x ∈ e₀, 1 := sum_le_sum fun x hx => by
            apply card_le_one.mpr
            intro e₁ h1 e₂ h2
            rw [mem_filter, mem_filter] at h1 h2
            have hxv : x ≠ v := fun h => hve₀ (h ▸ hx)
            exact H.unique_edge_of_pair hxv (hU h1.1.1) (hU h2.1.1) h1.2 h1.1.2 h2.2 h2.1.2
        _ = e₀.card := by simp
        _ = 3 := h3 e₀ (hU he₀U)
    have hsum_on_e : ∀ e ∈ U, ∑ x ∈ e, ((U.erase e).filter (fun f => x ∈ f)).card = 5 := by
      intro e heU
      have hdisj : (e : Set V).PairwiseDisjoint (fun x => (U.erase e).filter (fun f => x ∈ f)) := by
        intro x hx y hy hxy
        rw [Function.onFun, disjoint_left]
        intro f h1 h2
        rw [mem_filter, mem_erase] at h1 h2
        exact h1.1.1 (H.unique_edge_of_pair hxy (hU h1.1.2) (hU heU) h1.2 h2.2 (mem_coe.mp hx) (mem_coe.mp hy))
      have hbi : e.biUnion (fun x => (U.erase e).filter (fun f => x ∈ f)) = U.erase e := by
        ext f
        simp only [mem_biUnion, mem_filter, mem_erase]
        constructor
        · rintro ⟨_, _, hf, _⟩; exact hf
        · rintro ⟨hfe, hfU⟩
          obtain ⟨x, hx⟩ := hUclq e heU f hfU hfe.symm
          rw [mem_inter] at hx
          exact ⟨x, hx.1, ⟨hfe, hfU⟩, hx.2⟩
      rw [← card_biUnion hdisj, hbi, card_erase_of_mem heU, hU6]
    have hdU_ge2 : ∀ e ∈ U, ∀ x ∈ e, 2 ≤ (U.filter (fun f => x ∈ f)).card := by
      intro e heU x hxe
      have hs := hsum_on_e e heU
      have hterm : ∀ y ∈ e, ((U.erase e).filter (fun f => y ∈ f)).card + 1 =
          (U.filter (fun f => y ∈ f)).card := by
        intro y hy
        have hEq : (U.erase e).filter (fun f => y ∈ f) = (U.filter (fun f => y ∈ f)).erase e := by
          ext f; simp only [mem_filter, mem_erase]; tauto
        rw [hEq, card_erase_add_one (mem_filter.mpr ⟨heU, hy⟩)]
      have hother : ∑ y ∈ e.erase x, ((U.erase e).filter (fun f => y ∈ f)).card ≤ 4 := by
        calc ∑ y ∈ e.erase x, ((U.erase e).filter (fun f => y ∈ f)).card
            ≤ ∑ _y ∈ e.erase x, 2 := sum_le_sum fun y hy => by
              have := hterm y (mem_of_mem_erase hy); have := hdU_le3 y; omega
          _ = (e.erase x).card * 2 := by simp
          _ = 4 := by rw [card_erase_of_mem hxe, h3 e (hU heU)]
      have hsplit := add_sum_erase e (fun y => ((U.erase e).filter (fun f => y ∈ f)).card) hxe
      have hx1 := hterm x hxe
      omega
    obtain ⟨e₀, he₀U⟩ := card_pos.mp (by omega : 0 < U.card)
    have hex_deg3 : ∃ a ∈ e₀, (U.filter (fun f => a ∈ f)).card = 3 := by
      by_contra hno
      push_neg at hno
      have hs := hsum_on_e e₀ he₀U
      have hle : ∑ x ∈ e₀, ((U.erase e₀).filter (fun f => x ∈ f)).card ≤ 3 := by
        calc ∑ x ∈ e₀, ((U.erase e₀).filter (fun f => x ∈ f)).card
            ≤ ∑ _x ∈ e₀, 1 := sum_le_sum fun x hx => by
              have hEq : (U.erase e₀).filter (fun f => x ∈ f) = (U.filter (fun f => x ∈ f)).erase e₀ := by
                ext f; simp only [mem_filter, mem_erase]; tauto
              have hmem : e₀ ∈ U.filter (fun f => x ∈ f) := mem_filter.mpr ⟨he₀U, hx⟩
              have h1 := card_erase_add_one hmem
              have h2 := hdU_le3 x
              have h3ne := hno x hx
              rw [hEq]; omega
          _ = e₀.card := by simp
          _ = 3 := h3 e₀ (hU he₀U)
      omega
    obtain ⟨a, hae₀, hda3⟩ := hex_deg3
    let Ua := U.filter (fun f => a ∈ f)
    let S := Ua.biUnion id
    have hScard : S.card = 7 := by
      have hdisj : (Ua : Set (Finset V)).PairwiseDisjoint (fun e => e.erase a) := by
        intro e₁ h1 e₂ h2 hne
        rw [mem_coe, mem_filter] at h1 h2
        rw [Function.onFun, disjoint_left]
        intro x hx1 hx2
        rw [mem_erase] at hx1 hx2
        exact hne (H.unique_edge_of_pair hx1.1 (hU h1.1) (hU h2.1) hx1.2 h1.2 hx2.2 h2.2)
      have hbi : S = insert a (Ua.biUnion (fun e => e.erase a)) := by
        ext x
        simp only [S, mem_biUnion, id_eq, mem_insert, mem_erase]
        constructor
        · rintro ⟨e, heUa, hxe⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨e, heUa, hxa, hxe⟩
        · rintro (rfl | ⟨e, heUa, _, hxe⟩)
          · exact ⟨e₀, mem_filter.mpr ⟨he₀U, hae₀⟩, hae₀⟩
          · exact ⟨e, heUa, hxe⟩
      have ha_not : a ∉ Ua.biUnion (fun e => e.erase a) := by
        intro h; rcases mem_biUnion.mp h with ⟨_, _, ha_er⟩; exact (mem_erase.mp ha_er).1 rfl
      rw [hbi, card_insert_of_notMem ha_not, card_biUnion hdisj]
      have hsum : ∑ e ∈ Ua, (e.erase a).card = 6 := by
        calc ∑ e ∈ Ua, (e.erase a).card
            = ∑ _e ∈ Ua, 2 := sum_congr rfl fun e he => by
              rw [card_erase_of_mem (mem_filter.mp he).2, h3 e (hU (mem_filter.mp he).1)]
          _ = Ua.card * 2 := by simp
          _ = 6 := by rw [hda3]
      omega
    have hU_sub_S : ∀ f ∈ U, f ⊆ S := by
      intro f hfU
      by_cases haf : a ∈ f
      · intro x hx; exact mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨hfU, haf⟩, hx⟩
      · have hcard_sub : (f ∩ S).card = 3 := by
          have hle : (f ∩ S).card ≤ 3 := by
            rw [← h3 f (hU hfU)]; exact card_le_card inter_subset_left
          have hge : 3 ≤ (f ∩ S).card := by
            have hbi : Ua ⊆ (f ∩ S).biUnion (fun x => Ua.filter (fun e => x ∈ e)) := by
              intro e heUa
              have hne : e ≠ f := fun h => haf (h ▸ (mem_filter.mp heUa).2)
              obtain ⟨x, hx⟩ := hUclq e (mem_filter.mp heUa).1 f hfU hne
              rw [mem_inter] at hx
              exact mem_biUnion.mpr ⟨x, mem_inter.mpr ⟨hx.2, mem_biUnion.mpr ⟨e, heUa, hx.1⟩⟩,
                mem_filter.mpr ⟨heUa, hx.1⟩⟩
            have h1 := card_le_card hbi
            have h2 := card_biUnion_le (s := f ∩ S) (t := fun x => Ua.filter (fun e => x ∈ e))
            have h3s : ∑ x ∈ f ∩ S, (Ua.filter (fun e => x ∈ e)).card ≤ (f ∩ S).card := by
              calc ∑ x ∈ f ∩ S, (Ua.filter (fun e => x ∈ e)).card
                  ≤ ∑ _x ∈ f ∩ S, 1 := sum_le_sum fun x hx => by
                    apply card_le_one.mpr
                    intro e₁ h1 e₂ h2
                    rw [mem_filter, mem_filter] at h1 h2
                    have hxa : x ≠ a := fun h => haf (h ▸ (mem_inter.mp hx).1)
                    exact H.unique_edge_of_pair hxa (hU h1.1.1) (hU h2.1.1) h1.2 h1.1.2 h2.2 h2.1.2
                _ = (f ∩ S).card := by simp
            have hUa3 : Ua.card = 3 := hda3
            omega
          omega
        have heq : f ∩ S = f := eq_of_subset_of_card_le inter_subset_left (by rw [h3 f (hU hfU), hcard_sub])
        intro x hx; exact (mem_inter.mp (heq ▸ hx)).2
    -- Every `x ∈ S` has `2 ≤ d_U(x)`.
    have hS_ge2 : ∀ x ∈ S, 2 ≤ (U.filter (fun f => x ∈ f)).card := by
      intro x hxS
      rcases mem_biUnion.mp hxS with ⟨e, heUa, hxe⟩
      exact hdU_ge2 e (mem_filter.mp heUa).1 x hxe
    -- Helper: if `x ∈ S` has `d_U(x) = 3`, then every `y ∈ S` shares a triple of `U` with `x`.
    have hdeg3_covers_S : ∀ x ∈ S, (U.filter (fun f => x ∈ f)).card = 3 →
        ∀ y ∈ S, y ≠ x → ∃ f ∈ U, x ∈ f ∧ y ∈ f := by
      intro x hxS hdx3 y hyS hyx
      let Ux := U.filter (fun f => x ∈ f)
      have hdisj : (Ux : Set (Finset V)).PairwiseDisjoint (fun e => e.erase x) := by
        intro e₁ h1 e₂ h2 hne
        rw [mem_coe, mem_filter] at h1 h2
        rw [Function.onFun, disjoint_left]; intro z hz1 hz2
        rw [mem_erase] at hz1 hz2
        exact hne (H.unique_edge_of_pair hz1.1 (hU h1.1) (hU h2.1) hz1.2 h1.2 hz2.2 h2.2)
      have hsub : Ux.biUnion (fun e => e.erase x) ⊆ S.erase x := by
        intro z hz
        rcases mem_biUnion.mp hz with ⟨e, heUx, hze⟩
        exact mem_erase.mpr ⟨(mem_erase.mp hze).1, hU_sub_S e (mem_filter.mp heUx).1 (mem_erase.mp hze).2⟩
      have hcard_bi : (Ux.biUnion (fun e => e.erase x)).card = 6 := by
        rw [card_biUnion hdisj]
        calc ∑ e ∈ Ux, (e.erase x).card
            = ∑ _e ∈ Ux, 2 := sum_congr rfl fun e he => by
              rw [card_erase_of_mem (mem_filter.mp he).2, h3 e (hU (mem_filter.mp he).1)]
          _ = Ux.card * 2 := by simp
          _ = 6 := by rw [hdx3]
      have hEq : Ux.biUnion (fun e => e.erase x) = S.erase x :=
        eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hxS, hScard, hcard_bi])
      have hy_in : y ∈ Ux.biUnion (fun e => e.erase x) := by
        rw [hEq]; exact mem_erase.mpr ⟨hyx, hyS⟩
      rcases mem_biUnion.mp hy_in with ⟨f, hfUx, hyf⟩
      exact ⟨f, (mem_filter.mp hfUx).1, (mem_filter.mp hfUx).2, (mem_erase.mp hyf).2⟩
    -- Notice `(w ∩ S).card ≤ 2` (else `insert w U` is a 7-clique!).
    have hwS_le2 : (w ∩ S).card ≤ 2 := by
      by_contra hgt2
      have hwS_eq3 : (w ∩ S).card = 3 := by
        have hle : (w ∩ S).card ≤ 3 := by rw [← h3 w hwH]; exact card_le_card inter_subset_left
        omega
      have hw_sub_S : w ⊆ S := by
        have heq : w ∩ S = w := eq_of_subset_of_card_le inter_subset_left (by rw [h3 w hwH, hwS_eq3])
        intro x hx; exact (mem_inter.mp (heq ▸ hx)).2
      have hw_deg2 : ∀ x ∈ w, (U.filter (fun f => x ∈ f)).card = 2 := by
        intro x hxw
        have hge := hS_ge2 x (hw_sub_S hxw)
        have hle := hdU_le3 x
        by_contra hne2
        have hdx3 : (U.filter (fun f => x ∈ f)).card = 3 := by omega
        obtain ⟨y, hyer⟩ := card_pos.mp (by rw [card_erase_of_mem hxw, h3 w hwH]; decide : 0 < (w.erase x).card)
        have hyx := (mem_erase.mp hyer).1
        have hyw := (mem_erase.mp hyer).2
        obtain ⟨f, hfU, hxf, hyf⟩ := hdeg3_covers_S x (hw_sub_S hxw) hdx3 y (hw_sub_S hyw) hyx
        exact hwU (H.unique_edge_of_pair hyx hwH (hU hfU) hyw hxw hyf hxf ▸ hfU)
      have hdisj_w : (w : Set V).PairwiseDisjoint (fun x => U.filter (fun f => x ∈ f)) := by
        intro x hx y hy hxy
        rw [Function.onFun, disjoint_left]
        intro f hf1 hf2
        rw [mem_filter] at hf1 hf2
        exact hwU (H.unique_edge_of_pair hxy hwH (hU hf1.1) (mem_coe.mp hx) (mem_coe.mp hy) hf1.2 hf2.2 ▸ hf1.1)
      have hbi_eq : w.biUnion (fun x => U.filter (fun f => x ∈ f)) = U := by
        apply eq_of_subset_of_card_le (biUnion_subset.mpr fun _ _ => filter_subset _ _)
        rw [card_biUnion hdisj_w]
        exact le_of_eq <| calc U.card = 6 := hU6
          _ = w.card * 2 := by rw [h3 w hwH]
          _ = ∑ _x ∈ w, 2 := by simp
          _ = ∑ x ∈ w, (U.filter (fun f => x ∈ f)).card := sum_congr rfl fun x hx => (hw_deg2 x hx).symm
      have hclq7 : ∀ a ∈ insert w U, ∀ b ∈ insert w U, a ≠ b → (a ∩ b).Nonempty := by
        intro a ha b hb hab
        rcases mem_insert.mp ha with ha_w | haU <;> rcases mem_insert.mp hb with hb_w | hbU
        · exact (hab (ha_w.trans hb_w.symm)).elim
        · have hb' : b ∈ w.biUnion (fun x => U.filter (fun f => x ∈ f)) := by rw [hbi_eq]; exact hbU
          rcases mem_biUnion.mp hb' with ⟨x, hxw, hxb⟩
          exact ⟨x, mem_inter.mpr ⟨by rw [ha_w]; exact hxw, (mem_filter.mp hxb).2⟩⟩
        · have ha' : a ∈ w.biUnion (fun x => U.filter (fun f => x ∈ f)) := by rw [hbi_eq]; exact haU
          rcases mem_biUnion.mp ha' with ⟨x, hxw, hxa⟩
          exact ⟨x, mem_inter.mpr ⟨(mem_filter.mp hxa).2, by rw [hb_w]; exact hxw⟩⟩
        · exact hUclq a haU b hbU hab
      have hle6 := hnoclq7 (insert w U) (insert_subset hwH hU) hclq7
      rw [card_insert_of_notMem hwU, hU6] at hle6
      omega
    -- Now bound `(U.filter (fun e => (w ∩ e).Nonempty)).card ≤ 4` using `(w ∩ S).card ≤ 2`.
    have hbi_meet : U.filter (fun e => (w ∩ e).Nonempty) ⊆
        (w ∩ S).biUnion (fun x => U.filter (fun e => x ∈ e)) := by
      intro e he
      rcases mem_filter.mp he with ⟨heU, ⟨x, hx⟩⟩
      rw [mem_inter] at hx
      exact mem_biUnion.mpr ⟨x, mem_inter.mpr ⟨hx.1, hU_sub_S e heU hx.2⟩,
        mem_filter.mpr ⟨heU, hx.2⟩⟩
    by_cases hle1 : (w ∩ S).card ≤ 1
    · calc (U.filter (fun e => (w ∩ e).Nonempty)).card
          ≤ ((w ∩ S).biUnion (fun x => U.filter (fun e => x ∈ e))).card := card_le_card hbi_meet
        _ ≤ ∑ x ∈ w ∩ S, (U.filter (fun e => x ∈ e)).card := card_biUnion_le
        _ ≤ ∑ _x ∈ w ∩ S, 3 := sum_le_sum fun x _ => hdU_le3 x
        _ = (w ∩ S).card * 3 := by simp
        _ ≤ 4 := by omega
    · have hcard2 : (w ∩ S).card = 2 := by omega
      obtain ⟨x, y, hxy, hEq2⟩ := card_eq_two.mp hcard2
      have hxw : x ∈ w := (mem_inter.mp (hEq2 ▸ mem_insert_self x {y})).1
      have hxS : x ∈ S := (mem_inter.mp (hEq2 ▸ mem_insert_self x {y})).2
      have hyw : y ∈ w := (mem_inter.mp (hEq2 ▸ mem_insert_of_mem (mem_singleton_self y))).1
      have hyS : y ∈ S := (mem_inter.mp (hEq2 ▸ mem_insert_of_mem (mem_singleton_self y))).2
      have hdx_le2 : (U.filter (fun f => x ∈ f)).card ≤ 2 := by
        have h3l := hdU_le3 x
        by_contra hgt
        have hdx3 : (U.filter (fun f => x ∈ f)).card = 3 := by omega
        obtain ⟨f, hfU, hxf, hyf⟩ := hdeg3_covers_S x hxS hdx3 y hyS hxy.symm
        exact hwU (H.unique_edge_of_pair hxy hwH (hU hfU) hxw hyw hxf hyf ▸ hfU)
      have hdy_le2 : (U.filter (fun f => y ∈ f)).card ≤ 2 := by
        have h3l := hdU_le3 y
        by_contra hgt
        have hdy3 : (U.filter (fun f => y ∈ f)).card = 3 := by omega
        obtain ⟨f, hfU, hyf, hxf⟩ := hdeg3_covers_S y hyS hdy3 x hxS hxy
        exact hwU (H.unique_edge_of_pair hxy hwH (hU hfU) hxw hyw hxf hyf ▸ hfU)
      calc (U.filter (fun e => (w ∩ e).Nonempty)).card
          ≤ ((w ∩ S).biUnion (fun z => U.filter (fun e => z ∈ e))).card := card_le_card hbi_meet
        _ ≤ ∑ z ∈ w ∩ S, (U.filter (fun e => z ∈ e)).card := card_biUnion_le
        _ = (U.filter (fun e => x ∈ e)).card + (U.filter (fun e => y ∈ e)).card := by
            rw [hEq2, sum_pair hxy]
        _ ≤ 4 := by omega

/-- **Elementary Pure-Kernel `STS(13)` 13-Edge-Coloring (`sts13_edgeColorable_13`)**: Every
Steiner triple system on 13 vertices is 13-edge-colorable (proved without classification or
brute-force computation). -/
theorem sts13_edgeColorable_13 [Fintype V] (H : LinearHypergraph V)
    (hn13 : Fintype.card V = 13) (h3 : ∀ e ∈ H.edges, e.card = 3) (hcov : H.IsPairCovering) :
    EdgeColorable H 13 := by
  classical
  obtain ⟨hE26, hld, _⟩ := sts13_degrees H hn13 h3 hcov
  obtain ⟨M₁, M₂, M₃, M₄, h1s, h2s, h3s, h4s, h1c, h2c, h3c, h4c,
    h1d, h2d, h3d, h4d, hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
    sts13_exists_four_disjoint_threeMatchings H hn13 h3 hcov
  let M4U := M₁ ∪ M₂ ∪ M₃ ∪ M₄
  have hM4U_sub : M4U ⊆ H.edges :=
    union_subset (union_subset (union_subset h1s h2s) h3s) h4s
  have hM4U_card : M4U.card = 12 := by
    have hd12_3 : Disjoint (M₁ ∪ M₂) M₃ := disjoint_union_left.mpr ⟨hd13, hd23⟩
    have hd123_4 : Disjoint (M₁ ∪ M₂ ∪ M₃) M₄ :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩
    rw [card_union_of_disjoint hd123_4, card_union_of_disjoint hd12_3,
      card_union_of_disjoint hd12, h1c, h2c, h3c, h4c]
  let R := H.edges \ M4U
  have hR14 : R.card = 14 := by
    have hsp := card_sdiff_add_card_eq_card hM4U_sub
    rw [hM4U_card, hE26] at hsp
    change R.card + 12 = 26 at hsp
    omega
  let AllM := (R.powersetCard 2).powerset.filter (IsPairMatching R)
  have hAllM_ne : AllM.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, ⟨fun _ hp => (notMem_empty _ hp).elim,
      fun _ hp => (notMem_empty _ hp).elim⟩⟩⟩
  obtain ⟨P, hPmem, hPmax⟩ := AllM.exists_max_image Finset.card hAllM_ne
  have hPM : IsPairMatching R P := (mem_filter.mp hPmem).2
  have hP_ge5 : 5 ≤ P.card := by
    by_contra hlt5
    let U := R \ P.biUnion id
    have hPU_sub : P.biUnion id ⊆ R := isPairMatching_biUnion_subset hPM
    have hUcard : U.card = 14 - 2 * P.card := by
      have hsp := card_sdiff_add_card_eq_card hPU_sub
      rw [isPairMatching_biUnion_card hPM, hR14] at hsp
      change U.card + 2 * P.card = 14 at hsp
      omega
    have hU_clq : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (a ∩ b).Nonempty := by
      intro a haU b hbU hab
      by_contra hnd
      have hdab : Disjoint a b := Finset.disjoint_iff_inter_eq_empty.mpr
        (by rwa [nonempty_iff_ne_empty, not_not] at hnd)
      have hp_in : ({a, b} : Finset (Finset V)) ∉ P := fun hmem =>
        (mem_sdiff.mp haU).2 (mem_biUnion.mpr ⟨{a, b}, hmem, mem_insert_self _ _⟩)
      have hP'M : IsPairMatching R (insert ({a, b} : Finset (Finset V)) P) := by
        refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
        · rcases mem_insert.mp hp with rfl | hpP
          · refine ⟨insert_subset (mem_sdiff.mp haU).1 (singleton_subset_iff.mpr (mem_sdiff.mp hbU).1),
              card_pair hab, fun x hx y hy hxy => ?_⟩
            simp only [mem_insert, mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact (hxy rfl).elim
            · exact hdab
            · exact hdab.symm
            · exact (hxy rfl).elim
          · exact hPM.1 p hpP
        · rcases mem_insert.mp hp with rfl | hpP <;> rcases mem_insert.mp hq with rfl | hqP
          · exact (hpq rfl).elim
          · rw [disjoint_left]; intro z hz1 hz2
            simp only [mem_insert, mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact (mem_sdiff.mp haU).2 (mem_biUnion.mpr ⟨q, hqP, hz2⟩)
            · exact (mem_sdiff.mp hbU).2 (mem_biUnion.mpr ⟨q, hqP, hz2⟩)
          · rw [disjoint_right]; intro z hz1 hz2
            simp only [mem_insert, mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact (mem_sdiff.mp haU).2 (mem_biUnion.mpr ⟨p, hpP, hz2⟩)
            · exact (mem_sdiff.mp hbU).2 (mem_biUnion.mpr ⟨p, hpP, hz2⟩)
          · exact hPM.2 p hpP q hqP hpq
      have hP'mem : insert ({a, b} : Finset (Finset V)) P ∈ AllM := by
        refine mem_filter.mpr ⟨mem_powerset.mpr fun p hp => ?_, hP'M⟩
        exact mem_powersetCard.mpr ⟨(hP'M.1 p hp).1, (hP'M.1 p hp).2.1⟩
      have hle := hPmax _ hP'mem
      rw [card_insert_of_notMem hp_in] at hle
      omega
    have hU_le6 : U.card ≤ 6 :=
      no_seven_clique_in_minDeg_13_n13 H hn13 h3 (Subset.refl H.edges)
        (card_pos.mp (by omega))
        (fun e he => by have := hld e he; change ((H.edges.erase e).filter _).card = 15 at this; omega)
        (Subset.trans sdiff_subset sdiff_subset) hU_clq
    have hP4 : P.card = 4 := by omega
    have hU6 : U.card = 6 := by omega
    obtain ⟨p₀, hp₀P⟩ := card_pos.mp (by omega : 0 < P.card)
    obtain ⟨x, y, hxy, hp₀Eq⟩ := card_eq_two.mp (hPM.1 p₀ hp₀P).2.1
    have hxR : x ∈ R := (hPM.1 p₀ hp₀P).1 (hp₀Eq ▸ mem_insert_self _ _)
    have hyR : y ∈ R := (hPM.1 p₀ hp₀P).1 (hp₀Eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hxU : x ∉ U := fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨p₀, hp₀P, hp₀Eq ▸ mem_insert_self _ _⟩)
    have hyU : y ∉ U := fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨p₀, hp₀P, hp₀Eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
    have hdx2 : 2 ≤ (U.filter (Disjoint x)).card := sts13_sixClique_disjoint_ge_two H hn13 h3 hcov
      (Subset.trans sdiff_subset sdiff_subset) hU6 hU_clq (mem_sdiff.mp hxR).1 hxU
    have hdy2 : 2 ≤ (U.filter (Disjoint y)).card := sts13_sixClique_disjoint_ge_two H hn13 h3 hcov
      (Subset.trans sdiff_subset sdiff_subset) hU6 hU_clq (mem_sdiff.mp hyR).1 hyU
    obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < (U.filter (Disjoint x)).card)
    have hu₁U : u₁ ∈ U := (mem_filter.mp hu₁).1
    have hdxu₁ : Disjoint x u₁ := (mem_filter.mp hu₁).2
    have hdy_er : 0 < ((U.filter (Disjoint y)).erase u₁).card := by
      have := card_erase_le (s := U.filter (Disjoint y)) (a := u₁)
      by_cases hmem : u₁ ∈ U.filter (Disjoint y)
      · have := card_erase_add_one hmem; omega
      · rw [erase_eq_of_notMem hmem]; omega
    obtain ⟨u₂, hu₂⟩ := card_pos.mp hdy_er
    have hu₂_ne : u₂ ≠ u₁ := (mem_erase.mp hu₂).1
    have hu₂U : u₂ ∈ U := (mem_filter.mp (mem_erase.mp hu₂).2).1
    have hdyu₂ : Disjoint y u₂ := (mem_filter.mp (mem_erase.mp hu₂).2).2
    have hxu₁ : x ≠ u₁ := fun h => hxU (h ▸ hu₁U)
    have hyu₂ : y ≠ u₂ := fun h => hyU (h ▸ hu₂U)
    have hxu₂ : x ≠ u₂ := fun h => hxU (h ▸ hu₂U)
    have hyu₁ : y ≠ u₁ := fun h => hyU (h ▸ hu₁U)
    let P' := insert ({u₁, x} : Finset (Finset V)) (insert ({u₂, y} : Finset (Finset V)) (P.erase p₀))
    have hp1_not : ({u₁, x} : Finset (Finset V)) ∉ insert ({u₂, y} : Finset (Finset V)) (P.erase p₀) := by
      intro h
      rcases mem_insert.mp h with heq | hmem
      · have h1 : u₁ ∈ ({u₂, y} : Finset (Finset V)) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact hu₂_ne h1.symm
        · exact hyu₁ h1.symm
      · exact (mem_sdiff.mp hu₁U).2 (mem_biUnion.mpr ⟨{u₁, x}, (mem_erase.mp hmem).2, by simp⟩)
    have hp2_not : ({u₂, y} : Finset (Finset V)) ∉ P.erase p₀ := fun h =>
      (mem_sdiff.mp hu₂U).2 (mem_biUnion.mpr ⟨{u₂, y}, (mem_erase.mp h).2, by simp⟩)
    have hP'M : IsPairMatching R P' := by
      have hdisj_er : ∀ q ∈ P.erase p₀, ∀ z ∈ q, z ≠ x ∧ z ≠ y ∧ z ≠ u₁ ∧ z ≠ u₂ := by
        intro q hq z hzq
        have hqp₀ := (mem_erase.mp hq).1
        have hqP := (mem_erase.mp hq).2
        have hdq := hPM.2 q hqP p₀ hp₀P hqp₀
        refine ⟨fun h => disjoint_left.mp hdq hzq (h ▸ hp₀Eq ▸ mem_insert_self _ _),
          fun h => disjoint_left.mp hdq hzq (h ▸ hp₀Eq ▸ mem_insert_of_mem (mem_singleton_self _)),
          fun h => (mem_sdiff.mp hu₁U).2 (mem_biUnion.mpr ⟨q, hqP, h ▸ hzq⟩),
          fun h => (mem_sdiff.mp hu₂U).2 (mem_biUnion.mpr ⟨q, hqP, h ▸ hzq⟩)⟩
      refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
      · rcases mem_insert.mp hp with rfl | hp'
        · refine ⟨insert_subset (mem_sdiff.mp hu₁U).1 (singleton_subset_iff.mpr hxR),
            card_pair hxu₁.symm, fun a ha b hb hab => ?_⟩
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact hdxu₁.symm
          · exact hdxu₁
          · exact (hab rfl).elim
        · rcases mem_insert.mp hp' with rfl | hp''
          · refine ⟨insert_subset (mem_sdiff.mp hu₂U).1 (singleton_subset_iff.mpr hyR),
              card_pair hyu₂.symm, fun a ha b hb hab => ?_⟩
            simp only [mem_insert, mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact hdyu₂.symm
            · exact hdyu₂
            · exact (hab rfl).elim
          · exact hPM.1 p (mem_erase.mp hp'').2
      · rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
        · exact (hpq rfl).elim
        · rcases mem_insert.mp hq' with rfl | hq''
          · rw [disjoint_left]; intro z hz1 hz2
            simp only [mem_insert, mem_singleton] at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
            · exact hu₂_ne rfl
            · exact hyu₁ rfl
            · exact hxu₂ rfl
            · exact hxy rfl
          · rw [disjoint_right]; intro z hzq hz1
            have hne := hdisj_er q hq'' z hzq
            simp only [mem_insert, mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact hne.2.2.1 rfl
            · exact hne.1 rfl
        · rcases mem_insert.mp hp' with rfl | hp''
          · rw [disjoint_left]; intro z hz1 hz2
            simp only [mem_insert, mem_singleton] at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
            · exact hu₂_ne rfl
            · exact hxu₂ rfl
            · exact hyu₁ rfl
            · exact hxy rfl
          · rw [disjoint_left]; intro z hzp hz1
            have hne := hdisj_er p hp'' z hzp
            simp only [mem_insert, mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact hne.2.2.1 rfl
            · exact hne.1 rfl
        · rcases mem_insert.mp hp' with rfl | hp'' <;> rcases mem_insert.mp hq' with rfl | hq''
          · exact (hpq rfl).elim
          · rw [disjoint_right]; intro z hzq hz1
            have hne := hdisj_er q hq'' z hzq
            simp only [mem_insert, mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact hne.2.2.2 rfl
            · exact hne.2.1 rfl
          · rw [disjoint_left]; intro z hzp hz1
            have hne := hdisj_er p hp'' z hzp
            simp only [mem_insert, mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact hne.2.2.2 rfl
            · exact hne.2.1 rfl
          · exact hPM.2 p (mem_erase.mp hp'').2 q (mem_erase.mp hq'').2 hpq
    have hP'mem : P' ∈ AllM :=
      mem_filter.mpr ⟨mem_powerset.mpr fun p hp =>
        mem_powersetCard.mpr ⟨(hP'M.1 p hp).1, (hP'M.1 p hp).2.1⟩, hP'M⟩
    have hle := hPmax P' hP'mem
    have hP'card : P'.card = P.card + 1 := by
      dsimp only [P']
      rw [card_insert_of_notMem hp1_not, card_insert_of_notMem hp2_not, card_erase_of_mem hp₀P]
      omega
    omega
  -- Now `5 ≤ P.card`: partition `H.edges` into `{M₁, M₂, M₃, M₄} ∪ P ∪ singletons(R \ P.biUnion id)`.
  let U := R \ P.biUnion id
  let Parts : Finset (Finset (Finset V)) :=
    ({M₁, M₂, M₃, M₄} : Finset (Finset (Finset V))) ∪ (P ∪ U.image (fun e => {e}))
  have hcover : H.edges ⊆ Parts.biUnion id := by
    intro e he
    rw [mem_biUnion]
    by_cases h1 : e ∈ M₁
    · exact ⟨M₁, mem_union_left _ (by simp), h1⟩
    · by_cases h2 : e ∈ M₂
      · exact ⟨M₂, mem_union_left _ (by simp), h2⟩
      · by_cases h3m : e ∈ M₃
        · exact ⟨M₃, mem_union_left _ (by simp), h3m⟩
        · by_cases h4m : e ∈ M₄
          · exact ⟨M₄, mem_union_left _ (by simp), h4m⟩
          · have heR : e ∈ R := mem_sdiff.mpr ⟨he, by simp [M4U, h1, h2, h3m, h4m]⟩
            by_cases heP : e ∈ P.biUnion id
            · rcases mem_biUnion.mp heP with ⟨p, hpP, hep⟩
              exact ⟨p, mem_union_right _ (mem_union_left _ hpP), hep⟩
            · exact ⟨{e}, mem_union_right _ (mem_union_right _
                (mem_image.mpr ⟨e, mem_sdiff.mpr ⟨heR, heP⟩, rfl⟩)), mem_singleton_self e⟩
  have hmatch : ∀ Q ∈ Parts, ∀ e ∈ Q, ∀ f ∈ Q, e ≠ f → Disjoint e f := by
    intro Q hQ e he f hf hne
    rcases mem_union.mp hQ with hQ4 | hQrest
    · simp only [mem_insert, mem_singleton] at hQ4
      rcases hQ4 with rfl | rfl | rfl | rfl
      · exact h1d e he f hf hne
      · exact h2d e he f hf hne
      · exact h3d e he f hf hne
      · exact h4d e he f hf hne
    · rcases mem_union.mp hQrest with hQP | hQU
      · exact (hPM.1 Q hQP).2.2 e he f hf hne
      · rcases mem_image.mp hQU with ⟨g, _, rfl⟩
        rw [mem_singleton] at he hf
        exact (hne (he.trans hf.symm)).elim
  have hUcard : U.card = 14 - 2 * P.card := by
    have hsp := card_sdiff_add_card_eq_card (isPairMatching_biUnion_subset hPM)
    rw [isPairMatching_biUnion_card hPM, hR14] at hsp
    change U.card + 2 * P.card = 14 at hsp
    omega
  have h2P : 2 * P.card ≤ 14 := by
    rw [← hR14, ← isPairMatching_biUnion_card hPM]
    exact card_le_card (isPairMatching_biUnion_subset hPM)
  have hParts_le13 : Parts.card ≤ 13 := by
    have h0 : Parts.card ≤ ({M₁, M₂, M₃, M₄} : Finset (Finset (Finset V))).card +
        (P ∪ U.image (fun e => ({e} : Finset (Finset V)))).card :=
      card_union_le ({M₁, M₂, M₃, M₄} : Finset (Finset (Finset V)))
        (P ∪ U.image (fun e => {e}))
    have h4l : ({M₁, M₂, M₃, M₄} : Finset (Finset (Finset V))).card ≤ 4 :=
      le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _)
        (Nat.succ_le_succ card_le_two)))
    have h1 := card_union_le P (U.image (fun e => ({e} : Finset (Finset V))))
    have h2 : (U.image (fun e => ({e} : Finset (Finset V)))).card ≤ U.card := card_image_le
    omega
  have hres := edgeColorable_mono hParts_le13
    (edgeColorable_of_matching_partition H (Subset.refl H.edges) Parts hcover hmatch)
  simpa [LinearHypergraph.restrict] using hres

end STS13Coloring

/-! ### 3. Matching-Complement Critical-Graph Obstructions for `n = 11` and `n = 13` -/

section MatchingComplementObstructions

variable {V : Type*} [DecidableEq V]

/-- Setup for a `k`-critical edge family `S ⊆ H.edges` with `Δ(L[S]) ≤ k` and `ω(L[S]) < k`:
returns `r := S.card - k ≥ 2`, complement degree bounds `r - 1 ≤ d_compl ≤ r`, and maximum
pair-matching `M` of size `m ≤ r`. -/
theorem critical_compl_matching_setup (H : LinearHypergraph V)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges) {k : ℕ} (hk5 : 5 ≤ k)
    (hnot : ¬ EdgeColorable (H.restrict S hS) (k - 1))
    (hdel : ∀ e ∈ S, EdgeColorable (H.restrict (S.erase e) (Subset.trans (erase_subset _ _) hS)) (k - 1))
    (hdeg : ∀ e ∈ S, ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ k)
    (hnoclq : ∀ C ⊆ S, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) → C.card < k) :
    k + 2 ≤ S.card ∧
    (∀ e ∈ S, S.card - k - 1 ≤ (S.filter (Disjoint e)).card ∧
      (S.filter (Disjoint e)).card ≤ S.card - k) ∧
    (∀ M, IsPairMatching S M → M.card ≤ S.card - k) := by
  have hminDeg : ∀ e ∈ S, k - 1 ≤ ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card := by
    intro e heS
    by_contra hlt
    push_neg at hlt
    obtain ⟨c, hc⟩ := hdel e heS
    let N := (S.erase e).attach.filter (fun f => (e ∩ f.1).Nonempty)
    have hN_card : (N.image c).card < (univ : Finset (Fin (k - 1))).card := by
      have h1 : N.card = ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card := by
        rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩]
        congr 1
        ext f; simp only [N, mem_map, mem_filter, mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨⟨g, hg⟩, hne, hgf⟩ => hgf ▸ ⟨hg, hne⟩,
          fun ⟨hf, hne⟩ => ⟨⟨f, hf⟩, hne, rfl⟩⟩
      calc (N.image c).card ≤ N.card := card_image_le
        _ < k - 1 := by omega
        _ = (univ : Finset (Fin (k - 1))).card := by simp
    obtain ⟨col, _, hcol_not⟩ := exists_mem_notMem_of_card_lt_card hN_card
    apply hnot
    refine ⟨fun x => if hx : x.1 = e then col else c ⟨x.1, mem_erase.mpr ⟨hx, x.2⟩⟩, ?_⟩
    intro a b hne hinter
    by_cases ha : a.1 = e
    · have hb : b.1 ≠ e := fun h => hne (ha.trans h.symm)
      simp only [ha, ↓reduceDIte, hb]
      intro heq
      apply hcol_not
      refine mem_image.mpr ⟨⟨b.1, mem_erase.mpr ⟨hb, b.2⟩⟩, ?_, heq.symm⟩
      exact mem_filter.mpr ⟨mem_attach _ _, ha ▸ hinter⟩
    · by_cases hb : b.1 = e
      · simp only [ha, ↓reduceDIte, hb]
        intro heq
        apply hcol_not
        refine mem_image.mpr ⟨⟨a.1, mem_erase.mpr ⟨ha, a.2⟩⟩, ?_, heq⟩
        exact mem_filter.mpr ⟨mem_attach _ _, by rw [inter_comm]; exact hb ▸ hinter⟩
      · simp only [ha, hb, ↓reduceDIte]
        exact hc ⟨a.1, mem_erase.mpr ⟨ha, a.2⟩⟩ ⟨b.1, mem_erase.mpr ⟨hb, b.2⟩⟩ hne hinter
  have hScard_ge : k + 2 ≤ S.card := by
    have hge_k : k ≤ S.card := by
      by_contra hlt
      have hc : (H.restrict S hS).edges.card ≤ k - 1 := by change S.card ≤ k - 1; omega
      exact hnot (edgeColorable_mono hc (edgeColorable_card_edges (H.restrict S hS)))
    have hne_k : S.card ≠ k := by
      intro hEq
      have hclq : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty := by
        intro a ha b hb hab
        have hd := hminDeg a ha
        have hsub : (S.erase a).filter (fun f => (a ∩ f).Nonempty) = S.erase a :=
          eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_erase_of_mem ha, hEq]; omega)
        have hmem : b ∈ (S.erase a).filter (fun f => (a ∩ f).Nonempty) := by
          rw [hsub]; exact mem_erase.mpr ⟨hab.symm, hb⟩
        exact (mem_filter.mp hmem).2
      have hlt := hnoclq S (Subset.refl S) hclq
      omega
    have hne_k1 : S.card ≠ k + 1 := fun hEq =>
      hnot (no_critical_hypergraph_on_succ H hS (by omega) hEq hdel)
    omega
  have hcompl_deg : ∀ e ∈ S, S.card - k - 1 ≤ (S.filter (Disjoint e)).card ∧
      (S.filter (Disjoint e)).card ≤ S.card - k := by
    intro e heS
    have hne_e : e ≠ ∅ := fun h => by
      have := H.rank_ge_two e (hS heS); rw [h, card_empty] at this; omega
    have hpart : (S.erase e).filter (fun f => (e ∩ f).Nonempty) ∪ S.filter (Disjoint e) =
        S.erase e := by
      ext f
      simp only [mem_union, mem_filter, mem_erase, nonempty_iff_ne_empty,
        Finset.disjoint_iff_inter_eq_empty]
      constructor
      · rintro (⟨⟨hfe, hfS⟩, _⟩ | ⟨hfS, hd⟩)
        · exact ⟨hfe, hfS⟩
        · refine ⟨fun h => ?_, hfS⟩
          subst h; rw [inter_self] at hd; exact hne_e hd
      · rintro ⟨hfe, hfS⟩
        by_cases hd : e ∩ f = ∅
        · exact Or.inr ⟨hfS, hd⟩
        · exact Or.inl ⟨⟨hfe, hfS⟩, hd⟩
    have hd : Disjoint ((S.erase e).filter (fun f => (e ∩ f).Nonempty)) (S.filter (Disjoint e)) := by
      rw [disjoint_left]; intro f h1 h2
      exact (nonempty_iff_ne_empty.mp (mem_filter.mp h1).2)
        (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp h2).2)
    have htot := card_union_of_disjoint hd
    rw [hpart, card_erase_of_mem heS] at htot
    have hlo := hminDeg e heS
    have hhi := hdeg e heS
    omega
  have hm_le : ∀ M, IsPairMatching S M → M.card ≤ S.card - k := by
    intro M hM
    by_contra hgt
    exact hnot (edgeColorable_mono (by omega) (edgeColorable_of_pairMatching H hS hM))
  exact ⟨hScard_ge, hcompl_deg, hm_le⟩

/-- Helper for the `k = 7, r = 5, |Z| = 1` subcase of `no_critical_delta_le_k_small`. -/
theorem no_critical_k7_r5_Z1 (H : LinearHypergraph V)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges)
    {M : Finset (Finset (Finset V))} (hM : IsPairMatching S M)
    {U : Finset (Finset V)} (hU_def : U = S \ M.biUnion id)
    {xOf yOf : Finset (Finset V) → Finset V}
    (hxy_spec : ∀ p ∈ M, xOf p ∈ p ∧ yOf p ∈ p ∧ xOf p ≠ yOf p ∧
      p = {xOf p, yOf p} ∧ (U.filter (Disjoint (yOf p))).card = 0)
    (hx_inj : Set.InjOn xOf (M : Set (Finset (Finset V))))
    (hy_inj : Set.InjOn yOf (M : Set (Finset (Finset V))))
    (hcd : ∀ e ∈ S, 4 ≤ (S.filter (Disjoint e)).card ∧ (S.filter (Disjoint e)).card ≤ 5)
    {I Z : Finset (Finset (Finset V))}
    (hI_sub : I ⊆ M) (hZ_sub : Z ⊆ M)
    (hI_dU : ∀ p ∈ I, (U.filter (Disjoint (xOf p))).card = 2)
    (hZ_dU : ∀ q ∈ Z, (U.filter (Disjoint (xOf q))).card = 0)
    (hI4 : I.card = 4) (hZ1 : Z.card = 1) (hM_IZ : I ∪ Z = M)
    (hS_eq_UXY : S = U ∪ (M.image xOf ∪ M.image yOf))
    (hYI_deg : ∀ p ∈ I, 4 ≤ ((I.image xOf).filter (Disjoint (yOf p))).card + 1)
    (hXIJ_budget : ∑ p ∈ I, ((I.image xOf).filter (Disjoint (yOf p))).card ≤
      ∑ q ∈ I, (5 - (U.filter (Disjoint (xOf q))).card))
    (hy_Z_le1 : ∀ p ∈ I, ∀ q ∈ Z, (q.filter (Disjoint (yOf p))).card ≤ 1) :
    False := by
  classical
  obtain ⟨q₀, hZeq⟩ := card_eq_one.mp hZ1
  have hq₀Z : q₀ ∈ Z := by rw [hZeq]; exact mem_singleton_self _
  have hq₀M : q₀ ∈ M := hZ_sub hq₀Z
  let XI := I.image xOf
  let YI := I.image yOf
  have hyI : Set.InjOn yOf (I : Set (Finset (Finset V))) :=
    fun a ha b hb => hy_inj (mem_coe.mpr (hI_sub (mem_coe.mp ha)))
      (mem_coe.mpr (hI_sub (mem_coe.mp hb)))
  have hxI : Set.InjOn xOf (I : Set (Finset (Finset V))) :=
    fun a ha b hb => hx_inj (mem_coe.mpr (hI_sub (mem_coe.mp ha)))
      (mem_coe.mpr (hI_sub (mem_coe.mp hb)))
  have hsum_YI_XI : ∑ p ∈ I, (XI.filter (Disjoint (yOf p))).card = 12 := by
    have hlo : 12 ≤ ∑ p ∈ I, (XI.filter (Disjoint (yOf p))).card := by
      have h1 : 16 ≤ ∑ p ∈ I, ((XI.filter (Disjoint (yOf p))).card + 1) := by
        calc 16 = I.card * 4 := by omega
          _ = ∑ _p ∈ I, 4 := by simp
          _ ≤ ∑ p ∈ I, ((XI.filter (Disjoint (yOf p))).card + 1) :=
              sum_le_sum fun p hp => hYI_deg p hp
      rw [sum_add_distrib, sum_const, smul_eq_mul, hI4] at h1
      omega
    have hhi : ∑ p ∈ I, (XI.filter (Disjoint (yOf p))).card ≤ 12 := by
      have h1 : ∑ q ∈ I, (5 - (U.filter (Disjoint (xOf q))).card) = 12 := by
        calc ∑ q ∈ I, (5 - (U.filter (Disjoint (xOf q))).card)
            = ∑ _q ∈ I, 3 := sum_congr rfl fun q hq => by rw [hI_dU q hq]
          _ = I.card * 3 := by simp
          _ = 12 := by rw [hI4]
      have hb : ∑ p ∈ I, (XI.filter (Disjoint (yOf p))).card ≤
          ∑ q ∈ I, (5 - (U.filter (Disjoint (xOf q))).card) := hXIJ_budget
      omega
    omega
  have hno_XI_q0 : ∀ p ∈ I, ∀ z ∈ q₀, ¬ Disjoint (xOf p) z := by
    have hsum_eq12 : ∑ p ∈ I, (YI.filter (Disjoint (xOf p))).card = 12 := by
      have h1 : ∑ p ∈ I, (XI.filter (Disjoint (yOf p))).card =
          ∑ p ∈ I, (YI.filter (Disjoint (xOf p))).card := by
        calc ∑ p ∈ I, (XI.filter (Disjoint (yOf p))).card
            = ∑ y ∈ YI, (XI.filter (Disjoint y)).card := by
                dsimp only [YI]
                exact (sum_image (f := fun y => (XI.filter (Disjoint y)).card) hyI).symm
          _ = ∑ y ∈ YI, ∑ x ∈ XI, if Disjoint y x then 1 else 0 :=
                sum_congr rfl fun y _ => by rw [card_eq_sum_ones, sum_filter]
          _ = ∑ x ∈ XI, ∑ y ∈ YI, if Disjoint y x then 1 else 0 := sum_comm
          _ = ∑ x ∈ XI, ∑ y ∈ YI, if Disjoint x y then 1 else 0 :=
                sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [disjoint_comm]
          _ = ∑ x ∈ XI, (YI.filter (Disjoint x)).card :=
                sum_congr rfl fun x _ => by rw [← sum_filter, card_eq_sum_ones]
          _ = ∑ p ∈ I, (YI.filter (Disjoint (xOf p))).card := by
                dsimp only [XI]
                exact sum_image (f := fun x => (YI.filter (Disjoint x)).card) hxI
      omega
    have hper_le3 : ∀ p ∈ I, (YI.filter (Disjoint (xOf p))).card +
        (q₀.filter (Disjoint (xOf p))).card ≤ 3 := by
      intro p hpI
      have hpM := hI_sub hpI
      have hdisj1 : Disjoint (U.filter (Disjoint (xOf p))) (YI.filter (Disjoint (xOf p))) := by
        rw [disjoint_left]; intro z h1 h2
        rcases mem_image.mp (mem_filter.mp h2).1 with ⟨a, haI, rfl⟩
        exact (mem_sdiff.mp (hU_def ▸ (mem_filter.mp h1).1)).2
          (mem_biUnion.mpr ⟨a, hI_sub haI, (hxy_spec a (hI_sub haI)).2.1⟩)
      have hdisj2 : Disjoint (U.filter (Disjoint (xOf p)) ∪ YI.filter (Disjoint (xOf p)))
          (q₀.filter (Disjoint (xOf p))) := by
        rw [disjoint_union_left]
        constructor
        · rw [disjoint_left]; intro z h1 h2
          exact (mem_sdiff.mp (hU_def ▸ (mem_filter.mp h1).1)).2
            (mem_biUnion.mpr ⟨q₀, hq₀M, (mem_filter.mp h2).1⟩)
        · rw [disjoint_left]; intro z h1 h2
          rcases mem_image.mp (mem_filter.mp h1).1 with ⟨a, haI, rfl⟩
          have haq : a ≠ q₀ := fun h => by
            subst h; have := hI_dU a haI; have := hZ_dU a hq₀Z; omega
          exact disjoint_left.mp (hM.2 a (hI_sub haI) q₀ hq₀M haq)
            (hxy_spec a (hI_sub haI)).2.1 (mem_filter.mp h2).1
      have hsub : (U.filter (Disjoint (xOf p)) ∪ YI.filter (Disjoint (xOf p))) ∪
          q₀.filter (Disjoint (xOf p)) ⊆ S.filter (Disjoint (xOf p)) := by
        refine union_subset (union_subset
          (fun z hz => mem_filter.mpr ⟨(mem_sdiff.mp (hU_def ▸ (mem_filter.mp hz).1)).1,
            (mem_filter.mp hz).2⟩)
          (fun z hz => ?_))
          (fun z hz => mem_filter.mpr ⟨(hM.1 q₀ hq₀M).1 (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩)
        rcases mem_image.mp (mem_filter.mp hz).1 with ⟨a, haI, rfl⟩
        exact mem_filter.mpr ⟨(hM.1 a (hI_sub haI)).1 (hxy_spec a (hI_sub haI)).2.1,
          (mem_filter.mp hz).2⟩
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, hI_dU p hpI] at hc
      have hhi := (hcd (xOf p) ((hM.1 p hpM).1 (hxy_spec p hpM).1)).2
      omega
    have hsum_q0_zero : ∑ p ∈ I, (q₀.filter (Disjoint (xOf p))).card = 0 := by
      have hadd : ∑ p ∈ I, ((YI.filter (Disjoint (xOf p))).card +
          (q₀.filter (Disjoint (xOf p))).card) ≤ 12 := by
        calc ∑ p ∈ I, ((YI.filter (Disjoint (xOf p))).card +
              (q₀.filter (Disjoint (xOf p))).card)
            ≤ ∑ _p ∈ I, 3 := sum_le_sum hper_le3
          _ = I.card * 3 := by simp
          _ = 12 := by rw [hI4]
      rw [sum_add_distrib, hsum_eq12] at hadd
      omega
    intro p hpI z hzq hdz
    have hle0 : (q₀.filter (Disjoint (xOf p))).card ≤ ∑ a ∈ I, (q₀.filter (Disjoint (xOf a))).card :=
      single_le_sum (f := fun a => (q₀.filter (Disjoint (xOf a))).card) (fun _ _ => Nat.zero_le _) hpI
    have hpos := card_pos.mpr ⟨z, mem_filter.mpr ⟨hzq, hdz⟩⟩
    omega
  have hq0_deg_le : ∀ z ∈ q₀, (S.filter (Disjoint z)).card ≤
      1 + (YI.filter (Disjoint z)).card := by
    intro z hzq
    have hsub : S.filter (Disjoint z) ⊆ q₀.erase z ∪ YI.filter (Disjoint z) := by
      intro w hw
      rcases mem_filter.mp hw with ⟨hwS, hdw⟩
      rw [hS_eq_UXY] at hwS
      rcases mem_union.mp hwS with hwU | hwXY
      · exfalso
        have hz_eq := (hxy_spec q₀ hq₀M).2.2.2.1
        rw [hz_eq] at hzq
        simp only [mem_insert, mem_singleton] at hzq
        rcases hzq with rfl | rfl
        · have := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwU, hdw⟩⟩
          have := hZ_dU q₀ hq₀Z; omega
        · have := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwU, hdw⟩⟩
          have := (hxy_spec q₀ hq₀M).2.2.2.2; omega
      · rcases mem_union.mp hwXY with hwX | hwY
        · rcases mem_image.mp hwX with ⟨p, hpM, rfl⟩
          rw [← hM_IZ, hZeq] at hpM
          rcases mem_union.mp hpM with hpI | hpZ
          · exact (hno_XI_q0 p hpI z hzq hdw.symm).elim
          · rw [mem_singleton] at hpZ
            rw [hpZ] at hdw ⊢
            refine mem_union_left _ (mem_erase.mpr ⟨fun h => ?_, (hxy_spec q₀ hq₀M).1⟩)
            have := H.rank_ge_two z (hS ((hM.1 q₀ hq₀M).1 hzq))
            rw [h] at hdw
            have hbot := Finset.disjoint_iff_inter_eq_empty.mp hdw
            rw [inter_self] at hbot; rw [hbot, card_empty] at this; omega
        · rcases mem_image.mp hwY with ⟨p, hpM, rfl⟩
          rw [← hM_IZ, hZeq] at hpM
          rcases mem_union.mp hpM with hpI | hpZ
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_image.mpr ⟨p, hpI, rfl⟩, hdw⟩)
          · rw [mem_singleton] at hpZ
            rw [hpZ] at hdw ⊢
            refine mem_union_left _ (mem_erase.mpr ⟨fun h => ?_, (hxy_spec q₀ hq₀M).2.1⟩)
            have := H.rank_ge_two z (hS ((hM.1 q₀ hq₀M).1 hzq))
            rw [h] at hdw
            have hbot := Finset.disjoint_iff_inter_eq_empty.mp hdw
            rw [inter_self] at hbot; rw [hbot, card_empty] at this; omega
    have h1 := card_le_card hsub
    have h2 := card_union_le (q₀.erase z) (YI.filter (Disjoint z))
    have h3 : (q₀.erase z).card = 1 := by rw [card_erase_of_mem hzq, (hM.1 q₀ hq₀M).2.1]
    omega
  have hsum_YI_q0 : ∑ z ∈ q₀, (YI.filter (Disjoint z)).card ≤ 4 := by
    calc ∑ z ∈ q₀, (YI.filter (Disjoint z)).card
        = ∑ z ∈ q₀, ∑ y ∈ YI, if Disjoint z y then 1 else 0 :=
          sum_congr rfl fun z _ => by rw [card_eq_sum_ones, sum_filter]
      _ = ∑ y ∈ YI, ∑ z ∈ q₀, if Disjoint z y then 1 else 0 := sum_comm
      _ = ∑ y ∈ YI, ∑ z ∈ q₀, if Disjoint y z then 1 else 0 :=
          sum_congr rfl fun y _ => sum_congr rfl fun z _ => by simp [disjoint_comm]
      _ = ∑ y ∈ YI, (q₀.filter (Disjoint y)).card :=
          sum_congr rfl fun y _ => by rw [← sum_filter, card_eq_sum_ones]
      _ = ∑ p ∈ I, (q₀.filter (Disjoint (yOf p))).card := by
          dsimp only [YI]
          exact sum_image (f := fun y => (q₀.filter (Disjoint y)).card) hyI
      _ ≤ ∑ _p ∈ I, 1 := sum_le_sum fun p hp => hy_Z_le1 p hp q₀ hq₀Z
      _ = 4 := by simp [hI4]
  have hlo8 : 8 ≤ ∑ z ∈ q₀, (S.filter (Disjoint z)).card := by
    calc 8 = q₀.card * 4 := by rw [(hM.1 q₀ hq₀M).2.1]
      _ = ∑ _z ∈ q₀, 4 := by simp
      _ ≤ ∑ z ∈ q₀, (S.filter (Disjoint z)).card :=
          sum_le_sum fun z hz => by have := (hcd z ((hM.1 q₀ hq₀M).1 hz)).1; omega
  have hhi6 : ∑ z ∈ q₀, (S.filter (Disjoint z)).card ≤ 6 := by
    calc ∑ z ∈ q₀, (S.filter (Disjoint z)).card
        ≤ ∑ z ∈ q₀, (1 + (YI.filter (Disjoint z)).card) := sum_le_sum hq0_deg_le
      _ = q₀.card + ∑ z ∈ q₀, (YI.filter (Disjoint z)).card := by
          rw [sum_add_distrib]; simp
      _ ≤ 6 := by rw [(hM.1 q₀ hq₀M).2.1]; omega
  omega

/-- Helper for the `k = 7, r ∈ {4, 5}, M.card = r` endgame of `no_critical_delta_le_k_small`. -/
theorem no_critical_k7_endgame (H : LinearHypergraph V)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges)
    {r : ℕ} (hr45 : r = 4 ∨ r = 5) (hS_eq : S.card = 7 + r)
    (hcd : ∀ e ∈ S, r - 1 ≤ (S.filter (Disjoint e)).card ∧ (S.filter (Disjoint e)).card ≤ r)
    {M : Finset (Finset (Finset V))} (hM : IsPairMatching S M) (hmr : M.card = r)
    {U : Finset (Finset V)} (hU_def : U = S \ M.biUnion id) (hUcard : U.card = S.card - 2 * M.card)
    (hEU_lo : U.card * (r - 1) ≤ ∑ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card)
    (horient0 : ∀ p ∈ M, ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ (U.filter (Disjoint y)).card = 0)
    (hno_aug5 : ∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁ ≠ p₂ →
      ∀ x₁ ∈ p₁, ∀ y₁ ∈ p₁, x₁ ≠ y₁ → ∀ x₂ ∈ p₂, ∀ y₂ ∈ p₂, x₂ ≠ y₂ →
      ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ →
      ¬ (Disjoint x₁ u₁ ∧ Disjoint y₁ y₂ ∧ Disjoint x₂ u₂))
    (hno_tri_M : ∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁ ≠ p₂ →
      ∀ x₁ ∈ p₁, ∀ y₁ ∈ p₁, x₁ ≠ y₁ → ∀ x₂ ∈ p₂, ∀ y₂ ∈ p₂, x₂ ≠ y₂ →
      ∀ u ∈ U, Disjoint x₁ u → ¬ (Disjoint x₂ y₁ ∧ Disjoint y₂ y₁)) :
    False := by
  classical
  let xOf : Finset (Finset V) → Finset V := fun p =>
    if hp : p ∈ M then Classical.choose (horient0 p hp) else ∅
  let yOf : Finset (Finset V) → Finset V := fun p =>
    if hp : p ∈ M then Classical.choose (Classical.choose_spec (horient0 p hp)).2 else ∅
  have hxy_spec : ∀ p ∈ M, xOf p ∈ p ∧ yOf p ∈ p ∧ xOf p ≠ yOf p ∧
      p = {xOf p, yOf p} ∧ (U.filter (Disjoint (yOf p))).card = 0 := by
    intro p hp
    have hx := Classical.choose_spec (horient0 p hp)
    have hy := Classical.choose_spec hx.2
    have hxe : xOf p = Classical.choose (horient0 p hp) := by simp only [xOf, hp, ↓reduceDIte]
    have hye : yOf p = Classical.choose hx.2 := by simp only [yOf, hp, ↓reduceDIte]
    rw [hxe, hye]
    refine ⟨hx.1, hy.1, hy.2.1, ?_, hy.2.2⟩
    exact (eq_of_subset_of_card_le (insert_subset hx.1 (singleton_subset_iff.mpr hy.1))
      (by rw [(hM.1 p hp).2.1, card_pair hy.2.1])).symm
  have hx_inj : Set.InjOn xOf (M : Set (Finset (Finset V))) := by
    intro p hp q hq heq
    by_contra hpq
    exact disjoint_left.mp (hM.2 p (mem_coe.mp hp) q (mem_coe.mp hq) hpq)
      (hxy_spec p (mem_coe.mp hp)).1 (heq ▸ (hxy_spec q (mem_coe.mp hq)).1)
  have hy_inj : Set.InjOn yOf (M : Set (Finset (Finset V))) := by
    intro p hp q hq heq
    by_contra hpq
    exact disjoint_left.mp (hM.2 p (mem_coe.mp hp) q (mem_coe.mp hq) hpq)
      (hxy_spec p (mem_coe.mp hp)).2.1 (heq ▸ (hxy_spec q (mem_coe.mp hq)).2.1)
  let dU : Finset (Finset V) → ℕ := fun p => (U.filter (Disjoint (xOf p))).card
  have hsum_dU : U.card * (r - 1) ≤ ∑ p ∈ M, dU p := by
    have hEq : ∑ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card = ∑ p ∈ M, dU p := by
      refine sum_congr rfl fun p hp => ?_
      have hs := hxy_spec p hp
      conv_lhs => rw [hs.2.2.2.1]
      rw [sum_pair hs.2.2.1, hs.2.2.2.2, Nat.add_zero]
    omega
  have hdU_le_U : ∀ p ∈ M, dU p ≤ U.card := fun _ _ => card_le_card (filter_subset _ _)
  let I := M.filter (fun p => 2 ≤ dU p)
  let J := M.filter (fun p => dU p = 1)
  let Z := M.filter (fun p => dU p = 0)
  have hIJ_disj : Disjoint I J := by
    rw [disjoint_left]; intro p h1 h2; rw [mem_filter] at h1 h2; omega
  have hIJZ_disj : Disjoint (I ∪ J) Z := by
    rw [disjoint_left]; intro p h1 h2; simp only [I, J, Z, mem_union, mem_filter] at h1 h2; omega
  have hM_part : (I ∪ J) ∪ Z = M := by
    ext p; simp only [I, J, Z, mem_union, mem_filter]
    constructor
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · intro hp; by_cases h2 : 2 ≤ dU p
      · exact Or.inl (Or.inl ⟨hp, h2⟩)
      · by_cases h1 : dU p = 1
        · exact Or.inl (Or.inr ⟨hp, h1⟩)
        · exact Or.inr ⟨hp, by omega⟩
  have hcard_part : I.card + J.card + Z.card = r := by
    have hc := card_union_of_disjoint hIJZ_disj
    rw [card_union_of_disjoint hIJ_disj, hM_part, hmr] at hc
    omega
  have hy_no_IJ : ∀ p ∈ I, ∀ q ∈ I ∪ J, p ≠ q → ¬ Disjoint (yOf p) (yOf q) := by
    intro p hpI q hqIJ hpq hdy
    have hpM := (mem_filter.mp hpI).1
    have hdp2 : 2 ≤ (U.filter (Disjoint (xOf p))).card := (mem_filter.mp hpI).2
    have hqM : q ∈ M := by rcases mem_union.mp hqIJ with h | h <;> exact (mem_filter.mp h).1
    have hdq1 : 1 ≤ (U.filter (Disjoint (xOf q))).card := by
      rcases mem_union.mp hqIJ with h | h
      · have : 2 ≤ (U.filter (Disjoint (xOf q))).card := (mem_filter.mp h).2; omega
      · have : (U.filter (Disjoint (xOf q))).card = 1 := (mem_filter.mp h).2; omega
    obtain ⟨u₂, hu₂⟩ := card_pos.mp (by omega : 0 < (U.filter (Disjoint (xOf q))).card)
    have h1pos : 0 < ((U.filter (Disjoint (xOf p))).erase u₂).card := by
      by_cases hm : u₂ ∈ U.filter (Disjoint (xOf p))
      · have := card_erase_add_one hm; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨u₁, hu₁⟩ := card_pos.mp h1pos
    exact hno_aug5 p hpM q hqM hpq
      (xOf p) (hxy_spec p hpM).1 (yOf p) (hxy_spec p hpM).2.1 (hxy_spec p hpM).2.2.1
      (xOf q) (hxy_spec q hqM).1 (yOf q) (hxy_spec q hqM).2.1 (hxy_spec q hqM).2.2.1
      u₁ (mem_filter.mp (mem_erase.mp hu₁).2).1 u₂ (mem_filter.mp hu₂).1 (mem_erase.mp hu₁).1
      ⟨(mem_filter.mp (mem_erase.mp hu₁).2).2, hdy, (mem_filter.mp hu₂).2⟩
  have hy_Z_le1 : ∀ p ∈ I, ∀ q ∈ Z, (q.filter (Disjoint (yOf p))).card ≤ 1 := by
    intro p hpI q hqZ
    have hpM := (mem_filter.mp hpI).1
    have hdp2 : 2 ≤ (U.filter (Disjoint (xOf p))).card := (mem_filter.mp hpI).2
    have hqM := (mem_filter.mp hqZ).1
    have hpq : p ≠ q := fun h => by
      subst h; have : (U.filter (Disjoint (xOf p))).card = 0 := (mem_filter.mp hqZ).2; omega
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (U.filter (Disjoint (xOf p))).card)
    have hnot_both := hno_tri_M p hpM q hqM hpq
      (xOf p) (hxy_spec p hpM).1 (yOf p) (hxy_spec p hpM).2.1 (hxy_spec p hpM).2.2.1
      (xOf q) (hxy_spec q hqM).1 (yOf q) (hxy_spec q hqM).2.1 (hxy_spec q hqM).2.2.1
      u (mem_filter.mp hu).1 (mem_filter.mp hu).2
    rw [(hxy_spec q hqM).2.2.2.1]
    by_cases h1 : Disjoint (yOf p) (xOf q)
    · have h2 : ¬ Disjoint (yOf p) (yOf q) := fun h => hnot_both ⟨h1.symm, h.symm⟩
      have hEq : ({xOf q, yOf q} : Finset (Finset V)).filter (Disjoint (yOf p)) = {xOf q} := by
        ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hd⟩
          · rfl
          · exact (h2 hd).elim
        · rintro rfl; exact ⟨Or.inl rfl, h1⟩
      rw [hEq, card_singleton]
    · have hsub : ({xOf q, yOf q} : Finset (Finset V)).filter (Disjoint (yOf p)) ⊆ {yOf q} := by
        intro z hz; simp only [mem_filter, mem_insert, mem_singleton] at hz ⊢
        rcases hz.1 with rfl | rfl
        · exact (h1 hz.2).elim
        · rfl
      exact le_trans (card_le_card hsub) (by rw [card_singleton])
  let X := M.image xOf
  let Y := M.image yOf
  have hS_eq_UXY : S = U ∪ (X ∪ Y) := by
    rw [hU_def]
    ext z
    simp only [X, Y, mem_union, mem_sdiff, mem_image]
    constructor
    · intro hzS
      by_cases hzM : z ∈ M.biUnion id
      · right
        rcases mem_biUnion.mp hzM with ⟨p, hpM, hzp⟩
        dsimp only [id_eq] at hzp
        rw [(hxy_spec p hpM).2.2.2.1] at hzp
        simp only [mem_insert, mem_singleton] at hzp
        rcases hzp with rfl | rfl
        · exact Or.inl ⟨p, hpM, rfl⟩
        · exact Or.inr ⟨p, hpM, rfl⟩
      · exact Or.inl ⟨hzS, hzM⟩
    · rintro (⟨hzS, _⟩ | ⟨p, hpM, rfl⟩ | ⟨p, hpM, rfl⟩)
      · exact hzS
      · exact (hM.1 p hpM).1 (hxy_spec p hpM).1
      · exact (hM.1 p hpM).1 (hxy_spec p hpM).2.1
  let XIJ := (I ∪ J).image xOf
  let YI := I.image yOf
  have hyI : Set.InjOn yOf (I : Set (Finset (Finset V))) :=
    fun a ha b hb => hy_inj (mem_coe.mpr (mem_filter.mp (mem_coe.mp ha)).1)
      (mem_coe.mpr (mem_filter.mp (mem_coe.mp hb)).1)
  have hxIJ : Set.InjOn xOf ((I ∪ J : Finset (Finset (Finset V))) : Set (Finset (Finset V))) :=
    fun a ha b hb => hx_inj
      (mem_coe.mpr (by rw [← hM_part]; exact mem_union_left _ (mem_coe.mp ha)))
      (mem_coe.mpr (by rw [← hM_part]; exact mem_union_left _ (mem_coe.mp hb)))
  have hYI_deg : ∀ p ∈ I, r - 1 ≤ (XIJ.filter (Disjoint (yOf p))).card + Z.card := by
    intro p hpI
    have hpM := (mem_filter.mp hpI).1
    have hge := (hcd (yOf p) ((hM.1 p hpM).1 (hxy_spec p hpM).2.1)).1
    have hsub : S.filter (Disjoint (yOf p)) ⊆
        XIJ.filter (Disjoint (yOf p)) ∪ Z.biUnion (fun q => q.filter (Disjoint (yOf p))) := by
      intro z hz
      rcases mem_filter.mp hz with ⟨hzS, hdz⟩
      rw [hS_eq_UXY] at hzS
      rcases mem_union.mp hzS with hzU | hzXY
      · exfalso
        have := card_pos.mpr ⟨z, mem_filter.mpr ⟨hzU, hdz⟩⟩
        have := (hxy_spec p hpM).2.2.2.2
        omega
      · rcases mem_union.mp hzXY with hzX | hzY
        · rcases mem_image.mp hzX with ⟨q, hqM, rfl⟩
          rw [← hM_part] at hqM
          rcases mem_union.mp hqM with hqIJ | hqZ
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr ⟨q, hqIJ, rfl⟩, hdz⟩)
          · exact mem_union_right _ (mem_biUnion.mpr ⟨q, hqZ,
              mem_filter.mpr ⟨(hxy_spec q (mem_filter.mp hqZ).1).1, hdz⟩⟩)
        · rcases mem_image.mp hzY with ⟨q, hqM, rfl⟩
          rw [← hM_part] at hqM
          rcases mem_union.mp hqM with hqIJ | hqZ
          · exfalso
            by_cases hpq : p = q
            · subst hpq
              have := H.rank_ge_two (yOf p) (hS ((hM.1 p hpM).1 (hxy_spec p hpM).2.1))
              have hbot := Finset.disjoint_iff_inter_eq_empty.mp hdz
              rw [inter_self] at hbot; rw [hbot, card_empty] at this; omega
            · exact hy_no_IJ p hpI q hqIJ hpq hdz
          · exact mem_union_right _ (mem_biUnion.mpr ⟨q, hqZ,
              mem_filter.mpr ⟨(hxy_spec q (mem_filter.mp hqZ).1).2.1, hdz⟩⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (XIJ.filter (Disjoint (yOf p)))
      (Z.biUnion (fun q => q.filter (Disjoint (yOf p))))
    have h3 : (Z.biUnion (fun q => q.filter (Disjoint (yOf p)))).card ≤ Z.card := by
      calc (Z.biUnion (fun q => q.filter (Disjoint (yOf p)))).card
          ≤ ∑ q ∈ Z, (q.filter (Disjoint (yOf p))).card := card_biUnion_le
        _ ≤ ∑ _q ∈ Z, 1 := sum_le_sum fun q hq => hy_Z_le1 p hpI q hq
        _ = Z.card := by simp
    omega
  have hXIJ_budget : ∑ p ∈ I, (XIJ.filter (Disjoint (yOf p))).card ≤
      ∑ q ∈ I ∪ J, (r - dU q) := by
    have h1 : ∑ p ∈ I, (XIJ.filter (Disjoint (yOf p))).card =
        ∑ q ∈ I ∪ J, (YI.filter (Disjoint (xOf q))).card := by
      calc ∑ p ∈ I, (XIJ.filter (Disjoint (yOf p))).card
          = ∑ y ∈ YI, (XIJ.filter (Disjoint y)).card := by
              dsimp only [YI]
              exact (sum_image (f := fun y => (XIJ.filter (Disjoint y)).card) hyI).symm
        _ = ∑ y ∈ YI, ∑ x ∈ XIJ, if Disjoint y x then 1 else 0 :=
              sum_congr rfl fun y _ => by rw [card_eq_sum_ones, sum_filter]
        _ = ∑ x ∈ XIJ, ∑ y ∈ YI, if Disjoint y x then 1 else 0 := sum_comm
        _ = ∑ x ∈ XIJ, ∑ y ∈ YI, if Disjoint x y then 1 else 0 :=
              sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [disjoint_comm]
        _ = ∑ x ∈ XIJ, (YI.filter (Disjoint x)).card :=
              sum_congr rfl fun x _ => by rw [← sum_filter, card_eq_sum_ones]
        _ = ∑ q ∈ I ∪ J, (YI.filter (Disjoint (xOf q))).card := by
              dsimp only [XIJ]
              exact sum_image (f := fun x => (YI.filter (Disjoint x)).card) hxIJ
    rw [h1]
    refine sum_le_sum fun q hq => ?_
    have hqM : q ∈ M := by rw [← hM_part]; exact mem_union_left _ hq
    have hdisj : Disjoint (U.filter (Disjoint (xOf q))) (YI.filter (Disjoint (xOf q))) := by
      rw [disjoint_left]; intro z hz1 hz2
      rcases mem_image.mp (mem_filter.mp hz2).1 with ⟨p, hpI, rfl⟩
      exact (mem_sdiff.mp (hU_def ▸ (mem_filter.mp hz1).1)).2
        (mem_biUnion.mpr ⟨p, (mem_filter.mp hpI).1, (hxy_spec p (mem_filter.mp hpI).1).2.1⟩)
    have hsub : U.filter (Disjoint (xOf q)) ∪ YI.filter (Disjoint (xOf q)) ⊆
        S.filter (Disjoint (xOf q)) := by
      refine union_subset (fun z hz => mem_filter.mpr ⟨(mem_sdiff.mp (hU_def ▸ (mem_filter.mp hz).1)).1,
        (mem_filter.mp hz).2⟩) (fun z hz => ?_)
      rcases mem_image.mp (mem_filter.mp hz).1 with ⟨p, hpI, rfl⟩
      exact mem_filter.mpr ⟨(hM.1 p (mem_filter.mp hpI).1).1 (hxy_spec p (mem_filter.mp hpI).1).2.1,
        (mem_filter.mp hz).2⟩
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at hc
    have hhi := (hcd (xOf q) ((hM.1 q hqM).1 (hxy_spec q hqM).1)).2
    change dU q + (YI.filter (Disjoint (xOf q))).card ≤ (S.filter (Disjoint (xOf q))).card at hc
    omega
  rcases hr45 with hr4' | hr5'
  · have hU3 : U.card = 3 := by omega
    have hsum_dU_ge9 : 9 ≤ ∑ p ∈ M, dU p := by
      rw [hU3, hr4'] at hsum_dU; omega
    have hsum_dU_le : ∑ p ∈ M, dU p ≤ 3 * I.card + J.card := by
      rw [← hM_part, sum_union hIJZ_disj, sum_union hIJ_disj]
      have h1 : ∑ p ∈ I, dU p ≤ 3 * I.card := by
        calc ∑ p ∈ I, dU p ≤ ∑ _p ∈ I, 3 := sum_le_sum fun p hp => by
              have := hdU_le_U p (mem_filter.mp hp).1; omega
          _ = I.card * 3 := by simp
          _ = 3 * I.card := Nat.mul_comm _ _
      have h2 : ∑ p ∈ J, dU p = J.card := by
        calc ∑ p ∈ J, dU p = ∑ _p ∈ J, 1 := sum_congr rfl fun p hp => (mem_filter.mp hp).2
          _ = J.card := by simp
      have h3 : ∑ p ∈ Z, dU p = 0 := sum_eq_zero fun p hp => (mem_filter.mp hp).2
      omega
    have hI_ge3 : 3 ≤ I.card := by omega
    have hbudget_le : ∑ q ∈ I ∪ J, (4 - dU q) ≤ (I.card + J.card) * 4 - ∑ p ∈ M, dU p := by
      have hsumZ0 : ∑ q ∈ Z, dU q = 0 := sum_eq_zero fun q hq => (mem_filter.mp hq).2
      have hsumM : ∑ q ∈ I ∪ J, dU q = ∑ p ∈ M, dU p := by
        have := sum_union hIJZ_disj (f := dU)
        rw [hM_part, hsumZ0, Nat.add_zero] at this
        exact this.symm
      have hle_each : ∀ q ∈ I ∪ J, dU q ≤ 4 := fun q hq => by
        have := hdU_le_U q (by rw [← hM_part]; exact mem_union_left _ hq); omega
      have hadd : ∑ q ∈ I ∪ J, (4 - dU q) + ∑ q ∈ I ∪ J, dU q = (I.card + J.card) * 4 := by
        rw [← sum_add_distrib]
        calc ∑ q ∈ I ∪ J, (4 - dU q + dU q)
            = ∑ _q ∈ I ∪ J, 4 := sum_congr rfl fun q hq => Nat.sub_add_cancel (hle_each q hq)
          _ = (I ∪ J).card * 4 := by simp
          _ = (I.card + J.card) * 4 := by rw [card_union_of_disjoint hIJ_disj]
      omega
    have hlo_sum : I.card * 3 ≤
        (∑ p ∈ I, (XIJ.filter (Disjoint (yOf p))).card) + I.card * Z.card := by
      calc I.card * 3 = ∑ _p ∈ I, 3 := by simp
        _ ≤ ∑ p ∈ I, ((XIJ.filter (Disjoint (yOf p))).card + Z.card) :=
            sum_le_sum fun p hp => by have := hYI_deg p hp; omega
        _ = (∑ p ∈ I, (XIJ.filter (Disjoint (yOf p))).card) + I.card * Z.card := by
            rw [sum_add_distrib]; simp
    have hXIJ_b4 : ∑ p ∈ I, (XIJ.filter (Disjoint (yOf p))).card ≤ ∑ q ∈ I ∪ J, (4 - dU q) := by
      rw [hr4'] at hXIJ_budget; exact hXIJ_budget
    have hZ01 : Z.card = 0 ∨ Z.card = 1 := by omega
    rcases hZ01 with hZ0 | hZ1
    · rw [hZ0, Nat.mul_zero] at hlo_sum; omega
    · rw [hZ1, Nat.mul_one] at hlo_sum; omega
  · have hU2 : U.card = 2 := by omega
    have hsum_dU_ge8 : 8 ≤ ∑ p ∈ M, dU p := by
      rw [hU2, hr5'] at hsum_dU; omega
    have hsum_dU_eq : ∑ p ∈ M, dU p = 2 * I.card + J.card := by
      rw [← hM_part, sum_union hIJZ_disj, sum_union hIJ_disj]
      have h1 : ∑ p ∈ I, dU p = 2 * I.card := by
        calc ∑ p ∈ I, dU p = ∑ _p ∈ I, 2 := sum_congr rfl fun p hp => by
              have hlo := (mem_filter.mp hp).2
              have hhi := hdU_le_U p (mem_filter.mp hp).1
              omega
          _ = I.card * 2 := by simp
          _ = 2 * I.card := Nat.mul_comm _ _
      have h2 : ∑ p ∈ J, dU p = J.card := by
        calc ∑ p ∈ J, dU p = ∑ _p ∈ J, 1 := sum_congr rfl fun p hp => (mem_filter.mp hp).2
          _ = J.card := by simp
      have h3 : ∑ p ∈ Z, dU p = 0 := sum_eq_zero fun p hp => (mem_filter.mp hp).2
      omega
    have hZ_le1 : Z.card ≤ 1 := by omega
    by_cases hZ0 : Z.card = 0
    · have hYJ_deg : ∀ p ∈ J, 4 - (J.card - 1) ≤ (X.filter (Disjoint (yOf p))).card := by
        intro p hpJ
        have hpM := (mem_filter.mp hpJ).1
        have hge := (hcd (yOf p) ((hM.1 p hpM).1 (hxy_spec p hpM).2.1)).1
        let YJ := J.image yOf
        have hsub : S.filter (Disjoint (yOf p)) ⊆
            X.filter (Disjoint (yOf p)) ∪ YJ.erase (yOf p) := by
          intro z hz
          rcases mem_filter.mp hz with ⟨hzS, hdz⟩
          rw [hS_eq_UXY] at hzS
          rcases mem_union.mp hzS with hzU | hzXY
          · exfalso
            have := card_pos.mpr ⟨z, mem_filter.mpr ⟨hzU, hdz⟩⟩
            have := (hxy_spec p hpM).2.2.2.2; omega
          · rcases mem_union.mp hzXY with hzX | hzY
            · exact mem_union_left _ (mem_filter.mpr ⟨hzX, hdz⟩)
            · rcases mem_image.mp hzY with ⟨q, hqM, rfl⟩
              rw [← hM_part] at hqM
              rcases mem_union.mp hqM with hqIJ | hqZ
              · rcases mem_union.mp hqIJ with hqI | hqJ
                · exfalso
                  have hqp : q ≠ p := fun h => by
                    subst h; have := (mem_filter.mp hqI).2; have := (mem_filter.mp hpJ).2; omega
                  exact hy_no_IJ q hqI p (mem_union_right _ hpJ) hqp hdz.symm
                · refine mem_union_right _ (mem_erase.mpr ⟨fun h => ?_, mem_image.mpr ⟨q, hqJ, rfl⟩⟩)
                  have := H.rank_ge_two (yOf p) (hS ((hM.1 p hpM).1 (hxy_spec p hpM).2.1))
                  rw [h] at hdz
                  have hbot := Finset.disjoint_iff_inter_eq_empty.mp hdz
                  rw [inter_self] at hbot; rw [hbot, card_empty] at this; omega
              · exfalso
                have := card_pos.mpr ⟨q, hqZ⟩; omega
        have h1 := card_le_card hsub
        have h2 := card_union_le (X.filter (Disjoint (yOf p))) (YJ.erase (yOf p))
        have hYJ_c : YJ.card = J.card :=
          card_image_of_injOn (fun a ha b hb => hy_inj
            (mem_coe.mpr (mem_filter.mp (mem_coe.mp ha)).1)
            (mem_coe.mpr (mem_filter.mp (mem_coe.mp hb)).1))
        have her : (YJ.erase (yOf p)).card = J.card - 1 := by
          rw [card_erase_of_mem (mem_image.mpr ⟨p, hpJ, rfl⟩), hYJ_c]
        omega
      have hZemp : Z = ∅ := card_eq_zero.mp hZ0
      have hIJ_eq_M : I ∪ J = M := by rw [← hM_part, hZemp, union_empty]
      have hXIJ_eq_X : XIJ = X := by dsimp only [XIJ, X]; rw [hIJ_eq_M]
      have hXY_lo : 4 * I.card + J.card * (4 - (J.card - 1)) ≤
          ∑ p ∈ M, (X.filter (Disjoint (yOf p))).card := by
        rw [← hIJ_eq_M, sum_union hIJ_disj]
        have h1 : 4 * I.card ≤ ∑ p ∈ I, (X.filter (Disjoint (yOf p))).card := by
          calc 4 * I.card = I.card * 4 := Nat.mul_comm _ _
            _ = ∑ _p ∈ I, 4 := by simp
            _ ≤ ∑ p ∈ I, (X.filter (Disjoint (yOf p))).card :=
                sum_le_sum fun p hp => by have := hYI_deg p hp; rw [hXIJ_eq_X, hZ0] at this; omega
        have h2 : J.card * (4 - (J.card - 1)) ≤ ∑ p ∈ J, (X.filter (Disjoint (yOf p))).card := by
          calc J.card * (4 - (J.card - 1)) = ∑ _p ∈ J, (4 - (J.card - 1)) := by simp
            _ ≤ ∑ p ∈ J, (X.filter (Disjoint (yOf p))).card := sum_le_sum hYJ_deg
        omega
      have hXY_hi : ∑ p ∈ M, (X.filter (Disjoint (yOf p))).card ≤ 25 - ∑ p ∈ M, dU p := by
        have hswap : ∑ p ∈ M, (X.filter (Disjoint (yOf p))).card =
            ∑ q ∈ M, (Y.filter (Disjoint (xOf q))).card := by
          calc ∑ p ∈ M, (X.filter (Disjoint (yOf p))).card
              = ∑ y ∈ Y, (X.filter (Disjoint y)).card := by
                  dsimp only [Y]
                  exact (sum_image (f := fun y => (X.filter (Disjoint y)).card) hy_inj).symm
            _ = ∑ y ∈ Y, ∑ x ∈ X, if Disjoint y x then 1 else 0 :=
                  sum_congr rfl fun y _ => by rw [card_eq_sum_ones, sum_filter]
            _ = ∑ x ∈ X, ∑ y ∈ Y, if Disjoint y x then 1 else 0 := sum_comm
            _ = ∑ x ∈ X, ∑ y ∈ Y, if Disjoint x y then 1 else 0 :=
                  sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [disjoint_comm]
            _ = ∑ x ∈ X, (Y.filter (Disjoint x)).card :=
                  sum_congr rfl fun x _ => by rw [← sum_filter, card_eq_sum_ones]
            _ = ∑ q ∈ M, (Y.filter (Disjoint (xOf q))).card := by
                  dsimp only [X]
                  exact sum_image (f := fun x => (Y.filter (Disjoint x)).card) hx_inj
        rw [hswap]
        have hper : ∀ q ∈ M, dU q + (Y.filter (Disjoint (xOf q))).card ≤ 5 := by
          intro q hq
          have hd : Disjoint (U.filter (Disjoint (xOf q))) (Y.filter (Disjoint (xOf q))) := by
            rw [disjoint_left]; intro z hz1 hz2
            rcases mem_image.mp (mem_filter.mp hz2).1 with ⟨p, hpM, rfl⟩
            exact (mem_sdiff.mp (hU_def ▸ (mem_filter.mp hz1).1)).2
              (mem_biUnion.mpr ⟨p, hpM, (hxy_spec p hpM).2.1⟩)
          have hsub : U.filter (Disjoint (xOf q)) ∪ Y.filter (Disjoint (xOf q)) ⊆
              S.filter (Disjoint (xOf q)) := by
            refine union_subset (fun z hz => mem_filter.mpr ⟨(mem_sdiff.mp (hU_def ▸ (mem_filter.mp hz).1)).1,
              (mem_filter.mp hz).2⟩) (fun z hz => ?_)
            rcases mem_image.mp (mem_filter.mp hz).1 with ⟨p, hpM, rfl⟩
            exact mem_filter.mpr ⟨(hM.1 p hpM).1 (hxy_spec p hpM).2.1, (mem_filter.mp hz).2⟩
          have hc := card_le_card hsub
          rw [card_union_of_disjoint hd] at hc
          have hhi := (hcd (xOf q) ((hM.1 q hq).1 (hxy_spec q hq).1)).2
          change dU q + (Y.filter (Disjoint (xOf q))).card ≤ (S.filter (Disjoint (xOf q))).card at hc
          omega
        have hadd : ∑ q ∈ M, dU q + ∑ q ∈ M, (Y.filter (Disjoint (xOf q))).card ≤ 25 := by
          rw [← sum_add_distrib]
          calc ∑ q ∈ M, (dU q + (Y.filter (Disjoint (xOf q))).card)
              ≤ ∑ _q ∈ M, 5 := sum_le_sum hper
            _ = M.card * 5 := by simp
            _ = 25 := by rw [hmr, hr5']
        omega
      have hI345 : I.card = 3 ∨ I.card = 4 ∨ I.card = 5 := by omega
      rcases hI345 with hI3 | hI4 | hI5
      · have hJ2 : J.card = 2 := by omega
        rw [hI3, hJ2] at hXY_lo; omega
      · have hJ1 : J.card = 1 := by omega
        rw [hI4, hJ1] at hXY_lo; omega
      · have hJ0 : J.card = 0 := by omega
        rw [hI5, hJ0] at hXY_lo; omega
    · have hZ1 : Z.card = 1 := by omega
      have hI4 : I.card = 4 := by omega
      have hJ0 : J.card = 0 := by omega
      have hJemp : J = ∅ := card_eq_zero.mp hJ0
      have hM_IZ : I ∪ Z = M := by rw [← hM_part, hJemp, union_empty]
      have hXI : XIJ = I.image xOf := by dsimp only [XIJ]; rw [hJemp, union_empty]
      have hcd5 : ∀ e ∈ S, 4 ≤ (S.filter (Disjoint e)).card ∧ (S.filter (Disjoint e)).card ≤ 5 := by
        rw [hr5'] at hcd; exact hcd
      have hI_dU : ∀ p ∈ I, (U.filter (Disjoint (xOf p))).card = 2 := fun p hp => by
        have h1 : 2 ≤ dU p := (mem_filter.mp hp).2
        have h2 := hdU_le_U p (mem_filter.mp hp).1
        dsimp only [dU] at h1 h2; omega
      have hZ_dU : ∀ q ∈ Z, (U.filter (Disjoint (xOf q))).card = 0 :=
        fun q hq => (mem_filter.mp hq).2
      have hYI_deg' : ∀ p ∈ I, 4 ≤ ((I.image xOf).filter (Disjoint (yOf p))).card + 1 :=
        fun p hp => by
          have h := hYI_deg p hp
          rw [hr5', hXI, hZ1] at h
          exact h
      have hXIJ_b' : ∑ p ∈ I, ((I.image xOf).filter (Disjoint (yOf p))).card ≤
          ∑ q ∈ I, (5 - (U.filter (Disjoint (xOf q))).card) := by
        have h := hXIJ_budget
        rw [hr5', hXI, hJemp, union_empty] at h
        exact h
      exact no_critical_k7_r5_Z1 H hS hM hU_def hxy_spec hx_inj hy_inj hcd5
        (filter_subset _ _) (filter_subset _ _) hI_dU hZ_dU hI4 hZ1 hM_IZ hS_eq_UXY
        hYI_deg' hXIJ_b' hy_Z_le1

/-- Unified matching-complement killer: no `k`-critical `S ⊆ H.edges` with `Δ(L[S]) ≤ k` and
`ω(L[S]) < k` exists for `(k = 12, S.card ≤ 18)` or `(k = 7, S.card ≤ 12)`. -/
theorem no_critical_delta_le_k_small (H : LinearHypergraph V)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges) {k : ℕ}
    (hk_case : (k = 12 ∧ S.card ≤ 18) ∨ (k = 7 ∧ S.card ≤ 12))
    (hnot : ¬ EdgeColorable (H.restrict S hS) (k - 1))
    (hdel : ∀ e ∈ S, EdgeColorable (H.restrict (S.erase e) (Subset.trans (erase_subset _ _) hS)) (k - 1))
    (hdeg : ∀ e ∈ S, ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ k)
    (hnoclq : ∀ C ⊆ S, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) → C.card < k) :
    False := by
  classical
  have hk5 : 5 ≤ k := by rcases hk_case with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain ⟨hSge, hcd, hm_le⟩ := critical_compl_matching_setup H hS hk5 hnot hdel hdeg hnoclq
  let r := S.card - k
  have hr_def : r = S.card - k := rfl
  have hr2 : 2 ≤ r := by omega
  have hr_hi : (k = 12 ∧ r ≤ 6) ∨ (k = 7 ∧ r ≤ 5) := by
    rcases hk_case with ⟨rfl, h18⟩ | ⟨rfl, h12⟩
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩
  have hS_eq : S.card = k + r := by omega
  -- Pick a maximum pair-matching `M` inside `S`.
  let AllM := (S.powersetCard 2).powerset.filter (IsPairMatching S)
  have hAll_ne : AllM.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _,
      ⟨fun _ hp => (notMem_empty _ hp).elim, fun _ hp => (notMem_empty _ hp).elim⟩⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := AllM.exists_max_image Finset.card hAll_ne
  have hM : IsPairMatching S M := (mem_filter.mp hMmem).2
  have hm_le_r : M.card ≤ r := hm_le M hM
  let U := S \ M.biUnion id
  have hUcard : U.card = S.card - 2 * M.card := by
    have hsp := card_sdiff_add_card_eq_card (isPairMatching_biUnion_subset hM)
    rw [isPairMatching_biUnion_card hM] at hsp
    change U.card + 2 * M.card = S.card at hsp
    omega
  -- `U` has no disjoint pair (else `M` is not maximum).
  have hU_no_disj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ Disjoint u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂ hd
    have hne : u₁ ≠ u₂ := fun h => by
      subst h; have := H.rank_ge_two u₁ (hS (mem_sdiff.mp hu₁).1)
      have hbot := Finset.disjoint_iff_inter_eq_empty.mp hd
      rw [inter_self] at hbot; rw [hbot, card_empty] at this; omega
    have hnot_in : ({u₁, u₂} : Finset (Finset V)) ∉ M := fun hm =>
      (mem_sdiff.mp hu₁).2 (mem_biUnion.mpr ⟨{u₁, u₂}, hm, by simp⟩)
    have hM' : IsPairMatching S (insert ({u₁, u₂} : Finset (Finset V)) M) := by
      refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
      · rcases mem_insert.mp hp with rfl | hpM
        · refine ⟨insert_subset (mem_sdiff.mp hu₁).1 (singleton_subset_iff.mpr (mem_sdiff.mp hu₂).1),
            card_pair hne, fun a ha b hb hab => ?_⟩
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact hd
          · exact hd.symm
          · exact (hab rfl).elim
        · exact hM.1 p hpM
      · rcases mem_insert.mp hp with rfl | hpM <;> rcases mem_insert.mp hq with rfl | hqM
        · exact (hpq rfl).elim
        · rw [disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact (mem_sdiff.mp hu₁).2 (mem_biUnion.mpr ⟨q, hqM, hz2⟩)
          · exact (mem_sdiff.mp hu₂).2 (mem_biUnion.mpr ⟨q, hqM, hz2⟩)
        · rw [disjoint_right]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact (mem_sdiff.mp hu₁).2 (mem_biUnion.mpr ⟨p, hpM, hz2⟩)
          · exact (mem_sdiff.mp hu₂).2 (mem_biUnion.mpr ⟨p, hpM, hz2⟩)
        · exact hM.2 p hpM q hqM hpq
    have hle := hMmax _ (mem_filter.mpr ⟨mem_powerset.mpr fun p hp =>
      mem_powersetCard.mpr ⟨(hM'.1 p hp).1, (hM'.1 p hp).2.1⟩, hM'⟩)
    rw [card_insert_of_notMem hnot_in] at hle
    omega
  -- No 3-edge augmenting path `u₁ - x - y - u₂` for any `{x, y} ∈ M`.
  have hno_aug3 : ∀ p ∈ M, ∀ x ∈ p, ∀ y ∈ p, x ≠ y →
      ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ (Disjoint x u₁ ∧ Disjoint y u₂) := by
    intro p hpM x hxp y hyp hxy u₁ hu₁ u₂ hu₂ hu12 ⟨hdx, hdy⟩
    have hpEq : p = {x, y} := (eq_of_subset_of_card_le
      (insert_subset hxp (singleton_subset_iff.mpr hyp))
      (by rw [(hM.1 p hpM).2.1, card_pair hxy])).symm
    have hxU : x ∉ U := fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨p, hpM, hxp⟩)
    have hyU : y ∉ U := fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨p, hpM, hyp⟩)
    have hxu₁ : x ≠ u₁ := fun h => hxU (h ▸ hu₁)
    have hyu₂ : y ≠ u₂ := fun h => hyU (h ▸ hu₂)
    have hxu₂ : x ≠ u₂ := fun h => hxU (h ▸ hu₂)
    have hyu₁ : y ≠ u₁ := fun h => hyU (h ▸ hu₁)
    let M' := insert ({u₁, x} : Finset (Finset V)) (insert ({u₂, y} : Finset (Finset V)) (M.erase p))
    have hnot1 : ({u₁, x} : Finset (Finset V)) ∉ insert ({u₂, y} : Finset (Finset V)) (M.erase p) := by
      intro h; rcases mem_insert.mp h with heq | hm
      · have h1 : u₁ ∈ ({u₂, y} : Finset (Finset V)) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact hu12 rfl
        · exact hyu₁ rfl
      · exact (mem_sdiff.mp hu₁).2 (mem_biUnion.mpr ⟨{u₁, x}, (mem_erase.mp hm).2, by simp⟩)
    have hnot2 : ({u₂, y} : Finset (Finset V)) ∉ M.erase p := fun hm =>
      (mem_sdiff.mp hu₂).2 (mem_biUnion.mpr ⟨{u₂, y}, (mem_erase.mp hm).2, by simp⟩)
    have hdisj_er : ∀ q ∈ M.erase p, ∀ z ∈ q, z ≠ x ∧ z ≠ y ∧ z ≠ u₁ ∧ z ≠ u₂ := by
      intro q hq z hzq
      have hdq := hM.2 q (mem_erase.mp hq).2 p hpM (mem_erase.mp hq).1
      refine ⟨fun h => disjoint_left.mp hdq hzq (h ▸ hxp),
        fun h => disjoint_left.mp hdq hzq (h ▸ hyp),
        fun h => (mem_sdiff.mp hu₁).2 (mem_biUnion.mpr ⟨q, (mem_erase.mp hq).2, h ▸ hzq⟩),
        fun h => (mem_sdiff.mp hu₂).2 (mem_biUnion.mpr ⟨q, (mem_erase.mp hq).2, h ▸ hzq⟩)⟩
    have hM' : IsPairMatching S M' := by
      refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
      · rcases mem_insert.mp ha with rfl | ha'
        · refine ⟨insert_subset (mem_sdiff.mp hu₁).1 (singleton_subset_iff.mpr ((hM.1 p hpM).1 hxp)),
            card_pair hxu₁.symm, fun c hc d hd hcd => ?_⟩
          simp only [mem_insert, mem_singleton] at hc hd
          rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
          · exact (hcd rfl).elim
          · exact hdx.symm
          · exact hdx
          · exact (hcd rfl).elim
        · rcases mem_insert.mp ha' with rfl | ha''
          · refine ⟨insert_subset (mem_sdiff.mp hu₂).1 (singleton_subset_iff.mpr ((hM.1 p hpM).1 hyp)),
              card_pair hyu₂.symm, fun c hc d hd hcd => ?_⟩
            simp only [mem_insert, mem_singleton] at hc hd
            rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
            · exact (hcd rfl).elim
            · exact hdy.symm
            · exact hdy
            · exact (hcd rfl).elim
          · exact hM.1 a (mem_erase.mp ha'').2
      · rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · rcases mem_insert.mp hb' with rfl | hb''
          · rw [disjoint_left]; intro z h1 h2
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hu12 rfl
            · exact hyu₁ rfl
            · exact hxu₂ rfl
            · exact hxy rfl
          · rw [disjoint_right]; intro z hzb h1
            have hn := hdisj_er b hb'' z hzb
            simp only [mem_insert, mem_singleton] at h1
            rcases h1 with rfl | rfl
            · exact hn.2.2.1 rfl
            · exact hn.1 rfl
        · rcases mem_insert.mp ha' with rfl | ha''
          · rw [disjoint_left]; intro z h1 h2
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hu12 rfl
            · exact hxu₂ rfl
            · exact hyu₁ rfl
            · exact hxy rfl
          · rw [disjoint_left]; intro z hza h1
            have hn := hdisj_er a ha'' z hza
            simp only [mem_insert, mem_singleton] at h1
            rcases h1 with rfl | rfl
            · exact hn.2.2.1 rfl
            · exact hn.1 rfl
        · rcases mem_insert.mp ha' with rfl | ha'' <;> rcases mem_insert.mp hb' with rfl | hb''
          · exact (hab rfl).elim
          · rw [disjoint_right]; intro z hzb h1
            have hn := hdisj_er b hb'' z hzb
            simp only [mem_insert, mem_singleton] at h1
            rcases h1 with rfl | rfl
            · exact hn.2.2.2 rfl
            · exact hn.2.1 rfl
          · rw [disjoint_left]; intro z hza h1
            have hn := hdisj_er a ha'' z hza
            simp only [mem_insert, mem_singleton] at h1
            rcases h1 with rfl | rfl
            · exact hn.2.2.2 rfl
            · exact hn.2.1 rfl
          · exact hM.2 a (mem_erase.mp ha'').2 b (mem_erase.mp hb'').2 hab
    have hle := hMmax M' (mem_filter.mpr ⟨mem_powerset.mpr fun q hq =>
      mem_powersetCard.mpr ⟨(hM'.1 q hq).1, (hM'.1 q hq).2.1⟩, hM'⟩)
    have hM'c : M'.card = M.card + 1 := by
      dsimp only [M']
      rw [card_insert_of_notMem hnot1, card_insert_of_notMem hnot2, card_erase_of_mem hpM]
      have : 1 ≤ M.card := card_pos.mpr ⟨p, hpM⟩
      omega
    omega
  -- No 5-edge augmenting path `u₁ - x₁ - y₁ - y₂ - x₂ - u₂` for distinct `p₁, p₂ ∈ M`.
  have hno_aug5 : ∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁ ≠ p₂ →
      ∀ x₁ ∈ p₁, ∀ y₁ ∈ p₁, x₁ ≠ y₁ → ∀ x₂ ∈ p₂, ∀ y₂ ∈ p₂, x₂ ≠ y₂ →
      ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ →
      ¬ (Disjoint x₁ u₁ ∧ Disjoint y₁ y₂ ∧ Disjoint x₂ u₂) := by
    intro p₁ hp₁ p₂ hp₂ hp12 x₁ hx1 y₁ hy1 hxy1 x₂ hx2 y₂ hy2 hxy2 u₁ hu₁ u₂ hu₂ hu12 ⟨hd1, hdy, hd2⟩
    have hd12 := hM.2 p₁ hp₁ p₂ hp₂ hp12
    have hx12 : x₁ ≠ x₂ := fun h => disjoint_left.mp hd12 hx1 (h ▸ hx2)
    have hx1y2 : x₁ ≠ y₂ := fun h => disjoint_left.mp hd12 hx1 (h ▸ hy2)
    have hy1x2 : y₁ ≠ x₂ := fun h => disjoint_left.mp hd12 hy1 (h ▸ hx2)
    have hy1y2 : y₁ ≠ y₂ := fun h => disjoint_left.mp hd12 hy1 (h ▸ hy2)
    have hx1u1 : x₁ ≠ u₁ := fun h => (mem_sdiff.mp hu₁).2 (mem_biUnion.mpr ⟨p₁, hp₁, h ▸ hx1⟩)
    have hx1u2 : x₁ ≠ u₂ := fun h => (mem_sdiff.mp hu₂).2 (mem_biUnion.mpr ⟨p₁, hp₁, h ▸ hx1⟩)
    have hy1u1 : y₁ ≠ u₁ := fun h => (mem_sdiff.mp hu₁).2 (mem_biUnion.mpr ⟨p₁, hp₁, h ▸ hy1⟩)
    have hy1u2 : y₁ ≠ u₂ := fun h => (mem_sdiff.mp hu₂).2 (mem_biUnion.mpr ⟨p₁, hp₁, h ▸ hy1⟩)
    have hx2u1 : x₂ ≠ u₁ := fun h => (mem_sdiff.mp hu₁).2 (mem_biUnion.mpr ⟨p₂, hp₂, h ▸ hx2⟩)
    have hx2u2 : x₂ ≠ u₂ := fun h => (mem_sdiff.mp hu₂).2 (mem_biUnion.mpr ⟨p₂, hp₂, h ▸ hx2⟩)
    have hy2u1 : y₂ ≠ u₁ := fun h => (mem_sdiff.mp hu₁).2 (mem_biUnion.mpr ⟨p₂, hp₂, h ▸ hy2⟩)
    have hy2u2 : y₂ ≠ u₂ := fun h => (mem_sdiff.mp hu₂).2 (mem_biUnion.mpr ⟨p₂, hp₂, h ▸ hy2⟩)
    let M0 := (M.erase p₁).erase p₂
    let e1 : Finset (Finset V) := {u₁, x₁}
    let e2 : Finset (Finset V) := {y₁, y₂}
    let e3 : Finset (Finset V) := {u₂, x₂}
    let M' := insert e1 (insert e2 (insert e3 M0))
    have hdisj0 : ∀ q ∈ M0, ∀ z ∈ q, z ≠ x₁ ∧ z ≠ y₁ ∧ z ≠ x₂ ∧ z ≠ y₂ ∧ z ≠ u₁ ∧ z ≠ u₂ := by
      intro q hq z hzq
      have hqp2 := (mem_erase.mp hq).1
      have hqp1 := (mem_erase.mp (mem_erase.mp hq).2).1
      have hqM := (mem_erase.mp (mem_erase.mp hq).2).2
      have hq1 := hM.2 q hqM p₁ hp₁ hqp1
      have hq2 := hM.2 q hqM p₂ hp₂ hqp2
      refine ⟨fun h => disjoint_left.mp hq1 hzq (h ▸ hx1),
        fun h => disjoint_left.mp hq1 hzq (h ▸ hy1),
        fun h => disjoint_left.mp hq2 hzq (h ▸ hx2),
        fun h => disjoint_left.mp hq2 hzq (h ▸ hy2),
        fun h => (mem_sdiff.mp hu₁).2 (mem_biUnion.mpr ⟨q, hqM, h ▸ hzq⟩),
        fun h => (mem_sdiff.mp hu₂).2 (mem_biUnion.mpr ⟨q, hqM, h ▸ hzq⟩)⟩
    have hde12 : Disjoint e1 e2 := by
      rw [disjoint_left]; intro z h1 h2; simp only [e1, e2, mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact hy1u1 rfl
      · exact hy2u1 rfl
      · exact hxy1 rfl
      · exact hx1y2 rfl
    have hde13 : Disjoint e1 e3 := by
      rw [disjoint_left]; intro z h1 h2; simp only [e1, e3, mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact hu12 rfl
      · exact hx2u1 rfl
      · exact hx1u2 rfl
      · exact hx12 rfl
    have hde23 : Disjoint e2 e3 := by
      rw [disjoint_left]; intro z h1 h2; simp only [e2, e3, mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact hy1u2 rfl
      · exact hy1x2 rfl
      · exact hy2u2 rfl
      · exact hxy2.symm rfl
    have hde10 : ∀ q ∈ M0, Disjoint e1 q := fun q hq => by
      rw [disjoint_right]; intro z hzq h1; have hn := hdisj0 q hq z hzq
      simp only [e1, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact hn.2.2.2.2.1 rfl
      · exact hn.1 rfl
    have hde20 : ∀ q ∈ M0, Disjoint e2 q := fun q hq => by
      rw [disjoint_right]; intro z hzq h1; have hn := hdisj0 q hq z hzq
      simp only [e2, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact hn.2.1 rfl
      · exact hn.2.2.2.1 rfl
    have hde30 : ∀ q ∈ M0, Disjoint e3 q := fun q hq => by
      rw [disjoint_right]; intro z hzq h1; have hn := hdisj0 q hq z hzq
      simp only [e3, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact hn.2.2.2.2.2 rfl
      · exact hn.2.2.1 rfl
    have hM' : IsPairMatching S M' := by
      refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
      · rcases mem_insert.mp ha with rfl | ha1
        · refine ⟨insert_subset (mem_sdiff.mp hu₁).1 (singleton_subset_iff.mpr ((hM.1 p₁ hp₁).1 hx1)),
            card_pair hx1u1.symm, fun c hc d hd hcd => ?_⟩
          simp only [e1, mem_insert, mem_singleton] at hc hd
          rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
          · exact (hcd rfl).elim
          · exact hd1.symm
          · exact hd1
          · exact (hcd rfl).elim
        · rcases mem_insert.mp ha1 with rfl | ha2
          · refine ⟨insert_subset ((hM.1 p₁ hp₁).1 hy1) (singleton_subset_iff.mpr ((hM.1 p₂ hp₂).1 hy2)),
              card_pair hy1y2, fun c hc d hd hcd => ?_⟩
            simp only [e2, mem_insert, mem_singleton] at hc hd
            rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
            · exact (hcd rfl).elim
            · exact hdy
            · exact hdy.symm
            · exact (hcd rfl).elim
          · rcases mem_insert.mp ha2 with rfl | ha3
            · refine ⟨insert_subset (mem_sdiff.mp hu₂).1 (singleton_subset_iff.mpr ((hM.1 p₂ hp₂).1 hx2)),
                card_pair hx2u2.symm, fun c hc d hd hcd => ?_⟩
              simp only [e3, mem_insert, mem_singleton] at hc hd
              rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
              · exact (hcd rfl).elim
              · exact hd2.symm
              · exact hd2
              · exact (hcd rfl).elim
            · exact hM.1 a (mem_erase.mp (mem_erase.mp ha3).2).2
      · rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb with rfl | hb1
        · exact (hab rfl).elim
        · rcases mem_insert.mp hb1 with rfl | hb2
          · exact hde12
          · rcases mem_insert.mp hb2 with rfl | hb3
            · exact hde13
            · exact hde10 b hb3
        · rcases mem_insert.mp ha1 with rfl | ha2
          · exact hde12.symm
          · rcases mem_insert.mp ha2 with rfl | ha3
            · exact hde13.symm
            · exact (hde10 a ha3).symm
        · rcases mem_insert.mp ha1 with rfl | ha2 <;> rcases mem_insert.mp hb1 with rfl | hb2
          · exact (hab rfl).elim
          · rcases mem_insert.mp hb2 with rfl | hb3
            · exact hde23
            · exact hde20 b hb3
          · rcases mem_insert.mp ha2 with rfl | ha3
            · exact hde23.symm
            · exact (hde20 a ha3).symm
          · rcases mem_insert.mp ha2 with rfl | ha3 <;> rcases mem_insert.mp hb2 with rfl | hb3
            · exact (hab rfl).elim
            · exact hde30 b hb3
            · exact (hde30 a ha3).symm
            · exact hM.2 a (mem_erase.mp (mem_erase.mp ha3).2).2
                b (mem_erase.mp (mem_erase.mp hb3).2).2 hab
    have hnot3 : e3 ∉ M0 := fun h =>
      disjoint_left.mp (hde30 e3 h) (mem_insert_self u₂ {x₂}) (mem_insert_self u₂ {x₂})
    have hnot2 : e2 ∉ insert e3 M0 := fun h => by
      rcases mem_insert.mp h with heq | hm
      · exact disjoint_left.mp hde23 (mem_insert_self y₁ {y₂})
          (show y₁ ∈ e3 from heq ▸ mem_insert_self y₁ {y₂})
      · exact disjoint_left.mp (hde20 e2 hm) (mem_insert_self y₁ {y₂}) (mem_insert_self y₁ {y₂})
    have hnot1 : e1 ∉ insert e2 (insert e3 M0) := fun h => by
      rcases mem_insert.mp h with heq | h'
      · exact disjoint_left.mp hde12 (mem_insert_self u₁ {x₁})
          (show u₁ ∈ e2 from heq ▸ mem_insert_self u₁ {x₁})
      · rcases mem_insert.mp h' with heq | hm
        · exact disjoint_left.mp hde13 (mem_insert_self u₁ {x₁})
            (show u₁ ∈ e3 from heq ▸ mem_insert_self u₁ {x₁})
        · exact disjoint_left.mp (hde10 e1 hm) (mem_insert_self u₁ {x₁}) (mem_insert_self u₁ {x₁})
    have hle := hMmax M' (mem_filter.mpr ⟨mem_powerset.mpr fun q hq =>
      mem_powersetCard.mpr ⟨(hM'.1 q hq).1, (hM'.1 q hq).2.1⟩, hM'⟩)
    have hM'c : M'.card = M.card + 1 := by
      dsimp only [M', M0]
      rw [card_insert_of_notMem hnot1, card_insert_of_notMem hnot2, card_insert_of_notMem hnot3,
        card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp₂⟩), card_erase_of_mem hp₁]
      have h2 : 2 ≤ M.card := by
        calc 2 = ({p₁, p₂} : Finset (Finset (Finset V))).card := (card_pair hp12).symm
          _ ≤ M.card := card_le_card (insert_subset hp₁ (singleton_subset_iff.mpr hp₂))
      omega
    omega
  -- When `M.card = r`, no triangle `{u, x, y}` for `u ∈ U, {x, y} ∈ M`, and no triangle `{x₂, y₂, y₁}`
  -- when `x₁` has a disjoint neighbor `u ∈ U`.
  have hno_tri_U : M.card = r → ∀ p ∈ M, ∀ x ∈ p, ∀ y ∈ p, x ≠ y →
      ∀ u ∈ U, ¬ (Disjoint x u ∧ Disjoint y u) := by
    intro hmr p hpM x hxp y hyp hxy u huU ⟨hdxu, hdyu⟩
    have hxU : x ∉ U := fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨p, hpM, hxp⟩)
    have hyU : y ∉ U := fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨p, hpM, hyp⟩)
    have hux : u ≠ x := fun h => hxU (h ▸ huU)
    have huy : u ≠ y := fun h => hyU (h ▸ huU)
    let T : Finset (Finset V) := {u, x, y}
    have hT3 : T.card = 3 := by rw [card_insert_of_notMem (by simp [hux, huy]), card_pair hxy]
    have hTS : T ⊆ S := insert_subset (mem_sdiff.mp huU).1
      (insert_subset ((hM.1 p hpM).1 hxp) (singleton_subset_iff.mpr ((hM.1 p hpM).1 hyp)))
    have hTdisj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint a b := by
      intro a ha b hb hab
      simp only [T, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hdxu.symm
      · exact hdyu.symm
      · exact hdxu
      · exact (hab rfl).elim
      · exact (hM.1 p hpM).2.2 _ hxp _ hyp hab
      · exact hdyu
      · exact (hM.1 p hpM).2.2 _ hyp _ hxp hab
      · exact (hab rfl).elim
    have hMer : IsPairMatching (S \ T) (M.erase p) := by
      refine ⟨fun q hq => ?_, fun a ha b hb => hM.2 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2⟩
      have hqp := (mem_erase.mp hq).1
      have hqM := (mem_erase.mp hq).2
      have hdq := hM.2 q hqM p hpM hqp
      refine ⟨fun z hzq => mem_sdiff.mpr ⟨(hM.1 q hqM).1 hzq, fun hzT => ?_⟩,
        (hM.1 q hqM).2.1, (hM.1 q hqM).2.2⟩
      simp only [T, mem_insert, mem_singleton] at hzT
      rcases hzT with rfl | rfl | rfl
      · exact (mem_sdiff.mp huU).2 (mem_biUnion.mpr ⟨q, hqM, hzq⟩)
      · exact disjoint_left.mp hdq hzq hxp
      · exact disjoint_left.mp hdq hzq hyp
    have hcol := edgeColorable_of_triple_and_pairMatching H hS hTS hT3 hTdisj hMer
    rw [card_erase_of_mem hpM, hmr, hS_eq] at hcol
    exact hnot (edgeColorable_mono (by omega) hcol)
  have hno_tri_M : M.card = r → ∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁ ≠ p₂ →
      ∀ x₁ ∈ p₁, ∀ y₁ ∈ p₁, x₁ ≠ y₁ → ∀ x₂ ∈ p₂, ∀ y₂ ∈ p₂, x₂ ≠ y₂ →
      ∀ u ∈ U, Disjoint x₁ u → ¬ (Disjoint x₂ y₁ ∧ Disjoint y₂ y₁) := by
    intro hmr p₁ hp₁ p₂ hp₂ hp12 x₁ hx1 y₁ hy1 hxy1 x₂ hx2 y₂ hy2 hxy2 u huU hdx1u ⟨hdx2, hdy2⟩
    have hd12 := hM.2 p₁ hp₁ p₂ hp₂ hp12
    have hx2y1 : x₂ ≠ y₁ := fun h => disjoint_left.mp hd12 hy1 (h ▸ hx2)
    have hy2y1 : y₂ ≠ y₁ := fun h => disjoint_left.mp hd12 hy1 (h ▸ hy2)
    have hx1u : x₁ ≠ u := fun h => (mem_sdiff.mp huU).2 (mem_biUnion.mpr ⟨p₁, hp₁, h ▸ hx1⟩)
    let T : Finset (Finset V) := {x₂, y₂, y₁}
    have hT3 : T.card = 3 := by rw [card_insert_of_notMem (by simp [hxy2, hx2y1]), card_pair hy2y1]
    have hTS : T ⊆ S := insert_subset ((hM.1 p₂ hp₂).1 hx2)
      (insert_subset ((hM.1 p₂ hp₂).1 hy2) (singleton_subset_iff.mpr ((hM.1 p₁ hp₁).1 hy1)))
    have hTdisj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint a b := by
      intro a ha b hb hab
      simp only [T, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact (hM.1 p₂ hp₂).2.2 _ hx2 _ hy2 hab
      · exact hdx2
      · exact (hM.1 p₂ hp₂).2.2 _ hy2 _ hx2 hab
      · exact (hab rfl).elim
      · exact hdy2
      · exact hdx2.symm
      · exact hdy2.symm
      · exact (hab rfl).elim
    let M0 := (M.erase p₁).erase p₂
    let e1 : Finset (Finset V) := {u, x₁}
    let M' := insert e1 M0
    have hdisj0 : ∀ q ∈ M0, ∀ z ∈ q, z ≠ x₁ ∧ z ≠ y₁ ∧ z ≠ x₂ ∧ z ≠ y₂ ∧ z ≠ u := by
      intro q hq z hzq
      have hqp2 := (mem_erase.mp hq).1
      have hqp1 := (mem_erase.mp (mem_erase.mp hq).2).1
      have hqM := (mem_erase.mp (mem_erase.mp hq).2).2
      have hq1 := hM.2 q hqM p₁ hp₁ hqp1
      have hq2 := hM.2 q hqM p₂ hp₂ hqp2
      refine ⟨fun h => disjoint_left.mp hq1 hzq (h ▸ hx1),
        fun h => disjoint_left.mp hq1 hzq (h ▸ hy1),
        fun h => disjoint_left.mp hq2 hzq (h ▸ hx2),
        fun h => disjoint_left.mp hq2 hzq (h ▸ hy2),
        fun h => (mem_sdiff.mp huU).2 (mem_biUnion.mpr ⟨q, hqM, h ▸ hzq⟩)⟩
    have hnot1 : e1 ∉ M0 := fun hm => (hdisj0 e1 hm x₁ (by simp [e1])).1 rfl
    have hM' : IsPairMatching (S \ T) M' := by
      refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
      · rcases mem_insert.mp ha with rfl | ha0
        · refine ⟨fun z hz => ?_, card_pair hx1u.symm, fun c hc d hd hcd => ?_⟩
          · simp only [e1, mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · refine mem_sdiff.mpr ⟨(mem_sdiff.mp huU).1, fun h => ?_⟩
              simp only [T, mem_insert, mem_singleton] at h
              rcases h with rfl | rfl | rfl
              · exact (mem_sdiff.mp huU).2 (mem_biUnion.mpr ⟨p₂, hp₂, hx2⟩)
              · exact (mem_sdiff.mp huU).2 (mem_biUnion.mpr ⟨p₂, hp₂, hy2⟩)
              · exact (mem_sdiff.mp huU).2 (mem_biUnion.mpr ⟨p₁, hp₁, hy1⟩)
            · refine mem_sdiff.mpr ⟨(hM.1 p₁ hp₁).1 hx1, fun h => ?_⟩
              simp only [T, mem_insert, mem_singleton] at h
              rcases h with rfl | rfl | rfl
              · exact disjoint_left.mp hd12 hx1 hx2
              · exact disjoint_left.mp hd12 hx1 hy2
              · exact hxy1 rfl
          · simp only [e1, mem_insert, mem_singleton] at hc hd
            rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
            · exact (hcd rfl).elim
            · exact hdx1u.symm
            · exact hdx1u
            · exact (hcd rfl).elim
        · have haM := (mem_erase.mp (mem_erase.mp ha0).2).2
          refine ⟨fun z hza => mem_sdiff.mpr ⟨(hM.1 a haM).1 hza, fun hzT => ?_⟩,
            (hM.1 a haM).2.1, (hM.1 a haM).2.2⟩
          have hn := hdisj0 a ha0 z hza
          simp only [T, mem_insert, mem_singleton] at hzT
          rcases hzT with rfl | rfl | rfl
          · exact hn.2.2.1 rfl
          · exact hn.2.2.2.1 rfl
          · exact hn.2.1 rfl
      · rcases mem_insert.mp ha with rfl | ha0 <;> rcases mem_insert.mp hb with rfl | hb0
        · exact (hab rfl).elim
        · rw [disjoint_right]; intro z hzb h1
          have hn := hdisj0 b hb0 z hzb
          simp only [e1, mem_insert, mem_singleton] at h1
          rcases h1 with rfl | rfl
          · exact hn.2.2.2.2 rfl
          · exact hn.1 rfl
        · rw [disjoint_left]; intro z hza h1
          have hn := hdisj0 a ha0 z hza
          simp only [e1, mem_insert, mem_singleton] at h1
          rcases h1 with rfl | rfl
          · exact hn.2.2.2.2 rfl
          · exact hn.1 rfl
        · exact hM.2 a (mem_erase.mp (mem_erase.mp ha0).2).2
            b (mem_erase.mp (mem_erase.mp hb0).2).2 hab
    have hcol := edgeColorable_of_triple_and_pairMatching H hS hTS hT3 hTdisj hM'
    have hM'c : M'.card = r - 1 := by
      dsimp only [M', M0]
      rw [card_insert_of_notMem hnot1, card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp₂⟩),
        card_erase_of_mem hp₁, hmr]
      omega
    rw [hM'c, hS_eq] at hcol
    exact hnot (edgeColorable_mono (by omega) hcol)
  -- Double-count disjoint edges between `U` and `M.biUnion id`:
  have hEU_lo : U.card * (r - 1) ≤ ∑ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card := by
    have h1 : U.card * (r - 1) ≤ ∑ u ∈ U, (S.filter (Disjoint u)).card := by
      calc U.card * (r - 1) = ∑ _u ∈ U, (r - 1) := by simp
        _ ≤ ∑ u ∈ U, (S.filter (Disjoint u)).card :=
            sum_le_sum fun u hu => (hcd u (mem_sdiff.mp hu).1).1
    have h2 : ∑ u ∈ U, (S.filter (Disjoint u)).card =
        ∑ u ∈ U, ((M.biUnion id).filter (Disjoint u)).card := by
      refine sum_congr rfl fun u hu => congrArg Finset.card ?_
      ext z; simp only [mem_filter]
      constructor
      · intro ⟨hzS, hduz⟩
        refine ⟨Classical.byContradiction fun hzM =>
          hU_no_disj u hu z (mem_sdiff.mpr ⟨hzS, hzM⟩) hduz, hduz⟩
      · intro ⟨hzM, hduz⟩
        exact ⟨isPairMatching_biUnion_subset hM hzM, hduz⟩
    have h3 : ∑ u ∈ U, ((M.biUnion id).filter (Disjoint u)).card =
        ∑ z ∈ M.biUnion id, (U.filter (Disjoint z)).card := by
      calc ∑ u ∈ U, ((M.biUnion id).filter (Disjoint u)).card
          = ∑ u ∈ U, ∑ z ∈ M.biUnion id, if Disjoint u z then 1 else 0 :=
            sum_congr rfl fun u _ => by rw [card_eq_sum_ones, sum_filter]
        _ = ∑ z ∈ M.biUnion id, ∑ u ∈ U, if Disjoint u z then 1 else 0 := sum_comm
        _ = ∑ z ∈ M.biUnion id, ∑ u ∈ U, if Disjoint z u then 1 else 0 :=
            sum_congr rfl fun z _ => sum_congr rfl fun u _ => by simp [disjoint_comm]
        _ = ∑ z ∈ M.biUnion id, (U.filter (Disjoint z)).card :=
            sum_congr rfl fun z _ => by rw [← sum_filter, card_eq_sum_ones]
    have h4 : ∑ z ∈ M.biUnion id, (U.filter (Disjoint z)).card =
        ∑ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card :=
      sum_biUnion (fun p hp q hq hne => hM.2 p (mem_coe.mp hp) q (mem_coe.mp hq) hne)
    omega
  -- Per-edge bound on `∑ z ∈ p, (U.filter (Disjoint z)).card`:
  have hper_edge : ∀ p ∈ M, ∀ x ∈ p, ∀ y ∈ p, x ≠ y →
      ((U.filter (Disjoint x)).card = 0 ∨ (U.filter (Disjoint y)).card = 0 ∨
        ((U.filter (Disjoint x)).card = 1 ∧ (U.filter (Disjoint y)).card = 1 ∧
          U.filter (Disjoint x) = U.filter (Disjoint y))) ∧
      (U.filter (Disjoint x)).card ≤ r - 1 ∧ (U.filter (Disjoint y)).card ≤ r - 1 := by
    intro p hpM x hxp y hyp hxy
    have hdx_le : (U.filter (Disjoint x)).card ≤ r - 1 := by
      have hy_in : y ∈ S.filter (Disjoint x) :=
        mem_filter.mpr ⟨(hM.1 p hpM).1 hyp, (hM.1 p hpM).2.2 x hxp y hyp hxy⟩
      have hsub : U.filter (Disjoint x) ⊆ (S.filter (Disjoint x)).erase y := fun u hu =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hu).1).2
          (mem_biUnion.mpr ⟨p, hpM, h ▸ hyp⟩),
          mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩⟩
      have h1 := card_le_card hsub
      have h2 := card_erase_add_one hy_in
      have h3 := (hcd x ((hM.1 p hpM).1 hxp)).2
      omega
    have hdy_le : (U.filter (Disjoint y)).card ≤ r - 1 := by
      have hx_in : x ∈ S.filter (Disjoint y) :=
        mem_filter.mpr ⟨(hM.1 p hpM).1 hxp, (hM.1 p hpM).2.2 y hyp x hxp hxy.symm⟩
      have hsub : U.filter (Disjoint y) ⊆ (S.filter (Disjoint y)).erase x := fun u hu =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hu).1).2
          (mem_biUnion.mpr ⟨p, hpM, h ▸ hxp⟩),
          mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩⟩
      have h1 := card_le_card hsub
      have h2 := card_erase_add_one hx_in
      have h3 := (hcd y ((hM.1 p hpM).1 hyp)).2
      omega
    refine ⟨?_, hdx_le, hdy_le⟩
    by_cases hx0 : (U.filter (Disjoint x)).card = 0
    · exact Or.inl hx0
    · by_cases hy0 : (U.filter (Disjoint y)).card = 0
      · exact Or.inr (Or.inl hy0)
      · right; right
        obtain ⟨u₁, hu₁⟩ := card_pos.mp (Nat.pos_of_ne_zero hx0)
        obtain ⟨u₂, hu₂⟩ := card_pos.mp (Nat.pos_of_ne_zero hy0)
        have hEq_all : ∀ a ∈ U.filter (Disjoint x), ∀ b ∈ U.filter (Disjoint y), a = b := by
          intro a ha b hb
          by_contra hab
          exact hno_aug3 p hpM x hxp y hyp hxy a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
            hab ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        have hxu : U.filter (Disjoint x) = {u₁} := by
          ext a; simp only [mem_singleton]
          exact ⟨fun ha => (hEq_all a ha u₂ hu₂).trans (hEq_all u₁ hu₁ u₂ hu₂).symm,
            fun h => h ▸ hu₁⟩
        have hyu : U.filter (Disjoint y) = {u₁} := by
          ext b; simp only [mem_singleton]
          exact ⟨fun hb => (hEq_all u₁ hu₁ b hb).symm,
            fun h => h ▸ (hEq_all u₁ hu₁ u₂ hu₂ ▸ hu₂)⟩
        rw [hxu, hyu, card_singleton]
        exact ⟨rfl, rfl, rfl⟩
  -- Handle `r = 2` first (`k ≥ 5`).
  by_cases hr_eq2 : r = 2
  · have hEU_lo2 : U.card ≤ ∑ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card := by
      rw [hr_eq2] at hEU_lo; simpa using hEU_lo
    have hsum_le : ∑ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card ≤ 2 * M.card := by
      calc ∑ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card
          ≤ ∑ _p ∈ M, 2 := sum_le_sum fun p hp => by
            obtain ⟨x, y, hxy, hpEq⟩ := card_eq_two.mp (hM.1 p hp).2.1
            rw [hpEq, sum_pair hxy]
            have hp' := hper_edge p hp x (hpEq ▸ by simp) y (hpEq ▸ by simp) hxy
            omega
        _ = M.card * 2 := by simp
        _ = 2 * M.card := Nat.mul_comm _ _
    -- If `M.card ≤ 1`, `U.card = k + 2 - 2*M.card ≥ 5`, while `sum ≤ 2`.
    have hm2 : M.card = 2 := by omega
    -- When `M.card = 2 = r`, `hno_tri_U` kills the common-neighbor case, so each edge sends `≤ 1` to `U`!
    have hsum_le2 : ∑ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card ≤ M.card := by
      calc ∑ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card
          ≤ ∑ _p ∈ M, 1 := sum_le_sum fun p hp => by
            obtain ⟨x, y, hxy, hpEq⟩ := card_eq_two.mp (hM.1 p hp).2.1
            rw [hpEq, sum_pair hxy]
            have hp' := hper_edge p hp x (hpEq ▸ by simp) y (hpEq ▸ by simp) hxy
            rcases hp'.1 with hx0 | hy0 | ⟨hx1, _, hEq⟩
            · omega
            · omega
            · obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (U.filter (Disjoint x)).card)
              have huy : u ∈ U.filter (Disjoint y) := hEq ▸ hu
              exact (hno_tri_U (by omega) p hp x (hpEq ▸ by simp) y (hpEq ▸ by simp) hxy
                u (mem_filter.mp hu).1 ⟨(mem_filter.mp hu).2, (mem_filter.mp huy).2⟩).elim
        _ = M.card := by simp
    omega
  -- Now `3 ≤ r`. Every matching edge sends at most `r - 1` edges to `U`, forcing `U.card ≤ M.card` and `k ≤ 2 * r`!
  have hr3 : 3 ≤ r := by omega
  have hper_le : ∀ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card ≤ r - 1 := by
    intro p hp
    obtain ⟨x, y, hxy, hpEq⟩ := card_eq_two.mp (hM.1 p hp).2.1
    rw [hpEq, sum_pair hxy]
    have hp' := hper_edge p hp x (hpEq ▸ by simp) y (hpEq ▸ by simp) hxy
    rcases hp'.1 with hx0 | hy0 | ⟨hx1, hy1, _⟩ <;> omega
  have hEU_hi : ∑ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card ≤ M.card * (r - 1) := by
    calc ∑ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card
        ≤ ∑ _p ∈ M, (r - 1) := sum_le_sum hper_le
      _ = M.card * (r - 1) := by simp
  have hU_le_m : U.card ≤ M.card := by
    have : U.card * (r - 1) ≤ M.card * (r - 1) := le_trans hEU_lo hEU_hi
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hk_le_2r : k ≤ 2 * r := by omega
  have hr4 : 4 ≤ r := by rcases hr_hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  -- Tight-equality killer: if `U.card = M.card`, contradiction (`4 ≤ r`)!
  have htight_kill : U.card = M.card → False := by
    intro hUm
    have hsum_eq : ∑ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card = M.card * (r - 1) := by
      have : U.card * (r - 1) = M.card * (r - 1) := by rw [hUm]
      omega
    have hall_eq : ∀ p ∈ M, ∑ z ∈ p, (U.filter (Disjoint z)).card = r - 1 := by
      intro p hp
      by_contra hne
      have hlt : ∑ z ∈ p, (U.filter (Disjoint z)).card < r - 1 :=
        lt_of_le_of_ne (hper_le p hp) hne
      have hrest : ∑ q ∈ M.erase p, ∑ z ∈ q, (U.filter (Disjoint z)).card ≤
          (M.erase p).card * (r - 1) := by
        calc ∑ q ∈ M.erase p, ∑ z ∈ q, (U.filter (Disjoint z)).card
            ≤ ∑ _q ∈ M.erase p, (r - 1) := sum_le_sum fun q hq => hper_le q (mem_of_mem_erase hq)
          _ = (M.erase p).card * (r - 1) := by simp
      have hsp := add_sum_erase M (fun q => ∑ z ∈ q, (U.filter (Disjoint z)).card) hp
      have her := card_erase_add_one hp
      have : (M.erase p).card * (r - 1) + (r - 1) = M.card * (r - 1) := by
        calc (M.erase p).card * (r - 1) + (r - 1)
            = ((M.erase p).card + 1) * (r - 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = M.card * (r - 1) := by rw [her]
      omega
    -- Every `p ∈ M` has unique endpoint `x_p` with `d_U(x_p) = r - 1` (saturated!) and `y_p` with `d_U(y_p) = 0`.
    have horient : ∀ p ∈ M, ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧
        (U.filter (Disjoint x)).card = r - 1 ∧ (U.filter (Disjoint y)).card = 0 := by
      intro p hp
      obtain ⟨x, y, hxy, hpEq⟩ := card_eq_two.mp (hM.1 p hp).2.1
      have hsum := hall_eq p hp
      rw [hpEq, sum_pair hxy] at hsum
      have hp' := hper_edge p hp x (hpEq ▸ by simp) y (hpEq ▸ by simp) hxy
      rcases hp'.1 with hx0 | hy0 | ⟨hx1, hy1, _⟩
      · exact ⟨y, hpEq ▸ by simp, x, hpEq ▸ by simp, hxy.symm, by omega, hx0⟩
      · exact ⟨x, hpEq ▸ by simp, y, hpEq ▸ by simp, hxy, by omega, hy0⟩
      · omega
    have hMpos : 0 < M.card := by omega
    obtain ⟨p₀, hp₀M⟩ := card_pos.mp hMpos
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hdx₀, hdy₀⟩ := horient p₀ hp₀M
    -- Show `S.filter (Disjoint y₀) ⊆ {x₀}`, contradicting `r - 1 ≥ 3`!
    have hsub_y0 : S.filter (Disjoint y₀) ⊆ {x₀} := by
      intro z hz
      rcases mem_filter.mp hz with ⟨hzS, hdyz⟩
      by_cases hzU : z ∈ U
      · exfalso
        have : z ∈ U.filter (Disjoint y₀) := mem_filter.mpr ⟨hzU, hdyz⟩
        have := card_pos.mpr ⟨z, this⟩
        omega
      · have hzM : z ∈ M.biUnion id :=
          Classical.byContradiction fun h => hzU (mem_sdiff.mpr ⟨hzS, h⟩)
        rcases mem_biUnion.mp hzM with ⟨q, hqM, hzq⟩
        by_cases hqp : q = p₀
        · subst hqp
          have hpEq : q = {x₀, y₀} := (eq_of_subset_of_card_le
            (insert_subset hx₀ (singleton_subset_iff.mpr hy₀))
            (by rw [(hM.1 q hqM).2.1, card_pair hxy₀])).symm
          dsimp only [id_eq] at hzq
          rw [hpEq] at hzq
          simp only [mem_insert, mem_singleton] at hzq
          rcases hzq with rfl | rfl
          · exact mem_singleton_self _
          · exfalso
            have := H.rank_ge_two z (hS hzS)
            have hbot := Finset.disjoint_iff_inter_eq_empty.mp hdyz
            rw [inter_self] at hbot; rw [hbot, card_empty] at this; omega
        · exfalso
          obtain ⟨xq, hxq, yq, hyq, hxyq, hdxq, _⟩ := horient q hqM
          have hqEq : q = {xq, yq} := (eq_of_subset_of_card_le
            (insert_subset hxq (singleton_subset_iff.mpr hyq))
            (by rw [(hM.1 q hqM).2.1, card_pair hxyq])).symm
          dsimp only [id_eq] at hzq
          rw [hqEq] at hzq
          simp only [mem_insert, mem_singleton] at hzq
          rcases hzq with hzx | hzy
          · -- `y₀` disjoint from `xq`, impossible since `xq` already has `r - 1` disjoint neighbors in `U` plus `yq` = `r`!
            rw [hzx] at hdyz
            have hU_sub : U.filter (Disjoint xq) ⊆ S.filter (Disjoint xq) :=
              fun u hu => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩
            have hyq_in : yq ∈ S.filter (Disjoint xq) :=
              mem_filter.mpr ⟨(hM.1 q hqM).1 hyq, (hM.1 q hqM).2.2 xq hxq yq hyq hxyq⟩
            have hy₀_in : y₀ ∈ S.filter (Disjoint xq) :=
              mem_filter.mpr ⟨(hM.1 p₀ hp₀M).1 hy₀, hdyz.symm⟩
            have hyq_notU : yq ∉ U.filter (Disjoint xq) := fun h =>
              (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_biUnion.mpr ⟨q, hqM, hyq⟩)
            have hy₀_notU : y₀ ∉ U.filter (Disjoint xq) := fun h =>
              (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_biUnion.mpr ⟨p₀, hp₀M, hy₀⟩)
            have hy₀_ne_yq : y₀ ≠ yq := fun h =>
              disjoint_left.mp (hM.2 p₀ hp₀M q hqM (Ne.symm hqp)) hy₀ (h ▸ hyq)
            have hge : r + 1 ≤ (S.filter (Disjoint xq)).card := by
              have hsub2 : insert y₀ (insert yq (U.filter (Disjoint xq))) ⊆ S.filter (Disjoint xq) :=
                insert_subset hy₀_in (insert_subset hyq_in hU_sub)
              have hc := card_le_card hsub2
              rw [card_insert_of_notMem (by simp [hy₀_ne_yq, hy₀_notU]),
                card_insert_of_notMem hyq_notU, hdxq] at hc
              omega
            have hle := (hcd xq ((hM.1 q hqM).1 hxq)).2
            omega
          · -- `y₀` disjoint from `yq`: augmenting path `u₁ - x₀ - y₀ - yq - xq - u₂`!
            rw [hzy] at hdyz
            obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < (U.filter (Disjoint x₀)).card)
            have h2pos : 0 < ((U.filter (Disjoint xq)).erase u₁).card := by
              by_cases hm : u₁ ∈ U.filter (Disjoint xq)
              · have := card_erase_add_one hm; omega
              · rw [erase_eq_of_notMem hm]; omega
            obtain ⟨u₂, hu₂⟩ := card_pos.mp h2pos
            exact hno_aug5 p₀ hp₀M q hqM (Ne.symm hqp) x₀ hx₀ y₀ hy₀ hxy₀ xq hxq yq hyq hxyq
              u₁ (mem_filter.mp hu₁).1 u₂ (mem_filter.mp (mem_erase.mp hu₂).2).1
              (mem_erase.mp hu₂).1.symm
              ⟨(mem_filter.mp hu₁).2, hdyz, (mem_filter.mp (mem_erase.mp hu₂).2).2⟩
    have hle1 := card_le_card hsub_y0
    rw [card_singleton] at hle1
    have hge := (hcd y₀ ((hM.1 p₀ hp₀M).1 hy₀)).1
    omega
  -- Now only `k = 7, r ∈ {4, 5}, M.card = r` remain!
  have hk7_mr : k = 7 ∧ (r = 4 ∨ r = 5) ∧ M.card = r := by
    rcases hr_hi with ⟨rfl, hr6⟩ | ⟨rfl, hr5⟩
    · have : r = 6 := by omega
      have : M.card = 6 := by omega
      have : U.card = M.card := by omega
      exact (htight_kill this).elim
    · have hr45 : r = 4 ∨ r = 5 := by omega
      by_cases hmr : M.card = r
      · exact ⟨rfl, hr45, hmr⟩
      · have : U.card = M.card := by omega
        exact (htight_kill this).elim
  rcases hk7_mr with ⟨rfl, hr45, hmr⟩
  -- Since `M.card = r`, `hno_tri_U` guarantees EVERY `p ∈ M` has an endpoint `y` with `d_U(y) = 0`!
  have horient0 : ∀ p ∈ M, ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ (U.filter (Disjoint y)).card = 0 := by
    intro p hp
    obtain ⟨x, y, hxy, hpEq⟩ := card_eq_two.mp (hM.1 p hp).2.1
    have hp' := hper_edge p hp x (hpEq ▸ by simp) y (hpEq ▸ by simp) hxy
    rcases hp'.1 with hx0 | hy0 | ⟨hx1, _, hEq⟩
    · exact ⟨y, hpEq ▸ by simp, x, hpEq ▸ by simp, hxy.symm, hx0⟩
    · exact ⟨x, hpEq ▸ by simp, y, hpEq ▸ by simp, hxy, hy0⟩
    · obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (U.filter (Disjoint x)).card)
      exact (hno_tri_U hmr p hp x (hpEq ▸ by simp) y (hpEq ▸ by simp) hxy
        u (mem_filter.mp hu).1 ⟨(mem_filter.mp hu).2, (mem_filter.mp (hEq ▸ hu)).2⟩).elim
  have hcd_r : ∀ e ∈ S, r - 1 ≤ (S.filter (Disjoint e)).card ∧ (S.filter (Disjoint e)).card ≤ r := by
    intro e he
    have h := hcd e he
    have hsub : S.card - 7 = r := by omega
    rw [hsub] at h
    exact h
  exact no_critical_k7_endgame H hS hr45 hS_eq hcd_r hM hmr rfl hUcard hEU_lo horient0 hno_aug5
    (hno_tri_M hmr)

end MatchingComplementObstructions

/-! ### 4. Orders `n = 11`, `n = 13`, and Unified `11 ≤ n ≤ 14` / `1 ≤ n ≤ 14` -/

section Cases11And13

variable {V : Type*} [DecidableEq V]

/-- **3-Uniform EFL at `n = 11`**: Unconditional pure-kernel `EdgeColorable H 11`. -/
theorem threeUniform_colorable_11 [Fintype V] (H : LinearHypergraph V)
    (hn11 : Fintype.card V = 11) (h3 : ∀ e ∈ H.edges, e.card = 3) :
    EdgeColorable H 11 := by
  classical
  by_contra hnot
  have hex : ∃ m : ℕ, ∃ (S : Finset (Finset V)) (hS : S ⊆ H.edges),
      S.card = m ∧ ¬ EdgeColorable (H.restrict S hS) 11 :=
    ⟨H.edges.card, H.edges, Subset.refl H.edges, rfl,
      fun h => hnot (by simpa [LinearHypergraph.restrict] using h)⟩
  obtain ⟨S, hS, hScard, hSnot⟩ := Nat.find_spec hex
  have hdel : ∀ e ∈ S, EdgeColorable (H.restrict (S.erase e) (Subset.trans (erase_subset _ _) hS)) 11 := by
    intro e heS
    by_contra hbad
    exact Nat.find_min hex (hScard ▸ card_erase_lt_of_mem heS)
      ⟨S.erase e, Subset.trans (erase_subset _ _) hS, rfl, hbad⟩
  have hS18 : S.card ≤ 18 := by
    have h1 := card_le_card hS
    have h2 := threeUniform_card_edges_le H h3
    rw [hn11] at h2
    have hch : (11 : ℕ).choose 2 = 55 := by decide
    omega
  have hdeg12 : ∀ e ∈ S, ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ 12 := by
    intro e heS
    have hle : ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ H.lineDegree e :=
      card_le_card (filter_subset_filter _ (erase_subset_erase e hS))
    have hd := threeUniform_lineDegree_le H h3 (hS heS)
    rw [hn11] at hd
    omega
  have hnoclq : ∀ C ⊆ S, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) → C.card < 12 := by
    intro C hCS hinter
    have hc := threeUniform_clique_le_max_seven H h3 (Subset.trans hCS hS) hinter
    rw [hn11] at hc
    omega
  exact no_critical_delta_le_k_small H hS (Or.inl ⟨rfl, hS18⟩) hSnot hdel hdeg12 hnoclq

/-- **3-Uniform EFL at `n = 13`**: Unconditional pure-kernel `EdgeColorable H 13` combining
Fano `K_7`-elimination, Max-Cut halving, Brooks' theorem, matching-complement criticality
elimination, and elementary `STS(13)` 13-edge-colorability. -/
theorem threeUniform_colorable_13 [Fintype V] (H : LinearHypergraph V)
    (hn13 : Fintype.card V = 13) (h3 : ∀ e ∈ H.edges, e.card = 3) :
    EdgeColorable H 13 := by
  classical
  by_contra hnot
  -- Pass to a minimal non-13-colorable edge subset `S ⊆ H.edges`.
  have hex : ∃ m : ℕ, ∃ (S : Finset (Finset V)) (hS : S ⊆ H.edges),
      S.card = m ∧ ¬ EdgeColorable (H.restrict S hS) 13 :=
    ⟨H.edges.card, H.edges, Subset.refl H.edges, rfl,
      fun h => hnot (by simpa [LinearHypergraph.restrict] using h)⟩
  obtain ⟨S, hS, hScard, hSnot⟩ := Nat.find_spec hex
  have hdel : ∀ e ∈ S, EdgeColorable (H.restrict (S.erase e) (Subset.trans (erase_subset _ _) hS)) 13 := by
    intro e heS
    by_contra hbad
    exact Nat.find_min hex (hScard ▸ card_erase_lt_of_mem heS)
      ⟨S.erase e, Subset.trans (erase_subset _ _) hS, rfl, hbad⟩
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hSnot (edgeColorable_mono (Nat.zero_le 13)
      ((edgeColorable_zero_iff (H.restrict ∅ hS)).mpr rfl))
  have hminDeg13 : ∀ e ∈ S, 13 ≤ ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card := by
    intro e heS
    by_contra hlt
    push_neg at hlt
    obtain ⟨c, hc⟩ := hdel e heS
    let N := (S.erase e).attach.filter (fun f => (e ∩ f.1).Nonempty)
    have hN_card : (N.image c).card < (univ : Finset (Fin 13)).card := by
      have h1 : N.card = ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card := by
        rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩]
        congr 1; ext f
        simp only [N, mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨⟨g, hg⟩, hne, hgf⟩ => hgf ▸ ⟨hg, hne⟩, fun ⟨hf, hne⟩ => ⟨⟨f, hf⟩, hne, rfl⟩⟩
      calc (N.image c).card ≤ N.card := card_image_le
        _ < 13 := by omega
        _ = (univ : Finset (Fin 13)).card := by simp
    obtain ⟨col, _, hcol_not⟩ := exists_mem_notMem_of_card_lt_card hN_card
    apply hSnot
    refine ⟨fun x => if hx : x.1 = e then col else c ⟨x.1, mem_erase.mpr ⟨hx, x.2⟩⟩, ?_⟩
    intro a b hne hinter
    by_cases ha : a.1 = e
    · have hb : b.1 ≠ e := fun h => hne (ha.trans h.symm)
      simp only [ha, ↓reduceDIte, hb]; intro heq; apply hcol_not
      exact mem_image.mpr ⟨⟨b.1, mem_erase.mpr ⟨hb, b.2⟩⟩,
        mem_filter.mpr ⟨mem_attach _ _, ha ▸ hinter⟩, heq.symm⟩
    · by_cases hb : b.1 = e
      · simp only [ha, ↓reduceDIte, hb]; intro heq; apply hcol_not
        exact mem_image.mpr ⟨⟨a.1, mem_erase.mpr ⟨ha, a.2⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, by rw [inter_comm]; exact hb ▸ hinter⟩, heq⟩
      · simp only [ha, hb, ↓reduceDIte]
        exact hc ⟨a.1, mem_erase.mpr ⟨ha, a.2⟩⟩ ⟨b.1, mem_erase.mpr ⟨hb, b.2⟩⟩ hne hinter
  -- Fano elimination gives `ω(H) ≤ 6`.
  have hnoclq6 : ∀ C ⊆ H.edges, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) → C.card ≤ 6 :=
    fun C hC hinter => no_seven_clique_in_minDeg_13_n13 H hn13 h3 hS hSne hminDeg13 hC hinter
  have hE_le26 : H.edges.card ≤ 26 := by
    have h2 := threeUniform_card_edges_le H h3
    rw [hn13] at h2
    have hch : (13 : ℕ).choose 2 = 78 := by decide
    omega
  have hS_le26 : S.card ≤ 26 := le_trans (card_le_card hS) hE_le26
  -- Max-Cut halving on `S`: `S = V₁ ⊔ V₂` with `Δ ≤ 7` on both sides and `|V₁| ≤ |V₂|`.
  obtain ⟨A, hAS, hA_deg, hB_deg⟩ := exists_bipartition_half_lineDegree (S := S)
  have hdeg_le7 : ∀ T ⊆ S,
      (∀ e ∈ T, ((T.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤
        ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card / 2) →
      ∀ e ∈ T, ((T.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ 7 := by
    intro T hTS hT e heT
    have h1 := hT e heT
    have h2 : ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ H.lineDegree e :=
      card_le_card (filter_subset_filter _ (erase_subset_erase e hS))
    have h3d := threeUniform_lineDegree_le H h3 (hS (hTS heT))
    rw [hn13] at h3d
    omega
  -- Choose the smaller half `V₁` (`|V₁| ≤ 13`) and larger half `V₂ = S \ V₁`.
  have hex_split : ∃ V₁ ⊆ S, V₁.card ≤ 13 ∧
      (∀ e ∈ V₁, ((V₁.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ 7) ∧
      (∀ e ∈ S \ V₁, (((S \ V₁).erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ 7) := by
    have hsp := card_sdiff_add_card_eq_card hAS
    by_cases hle : A.card ≤ (S \ A).card
    · exact ⟨A, hAS, by omega, hdeg_le7 A hAS hA_deg, hdeg_le7 (S \ A) sdiff_subset hB_deg⟩
    · have hss : S \ (S \ A) = A := Finset.sdiff_sdiff_eq_self hAS
      refine ⟨S \ A, sdiff_subset, by omega, hdeg_le7 (S \ A) sdiff_subset hB_deg, ?_⟩
      rw [hss]; exact hdeg_le7 A hAS hA_deg
  obtain ⟨V₁, hV₁S, hV₁_le13, hV₁_deg7, hV₂_deg7⟩ := hex_split
  -- Brooks' theorem gives a 7-coloring of `V₂ = S \ V₁`.
  have hV₂_col7 : EdgeColorable (H.restrict (S \ V₁) (Subset.trans sdiff_subset hS)) 7 :=
    edgeColorable_of_brooks H (Subset.trans sdiff_subset hS) (Δ := 7) (by decide) hV₂_deg7
      (fun C hC hinter => le_trans (hnoclq6 C (Subset.trans hC (Subset.trans sdiff_subset hS)) hinter)
        (by decide))
  -- Therefore `V₁` is NOT 6-colorable (else `6 + 7 = 13`-coloring of `S`!).
  have hV₁_not6 : ¬ EdgeColorable (H.restrict V₁ (Subset.trans hV₁S hS)) 6 := by
    intro h6
    have h13 : EdgeColorable (H.restrict S hS) (6 + 7) :=
      edgeColorable_add_of_bipartition (H.restrict S hS) hV₁S h6 hV₂_col7
    exact hSnot h13
  -- Pass to a minimal non-6-colorable subset `K ⊆ V₁`.
  have hexK : ∃ m : ℕ, ∃ (K : Finset (Finset V)) (hKV₁ : K ⊆ V₁), K.card = m ∧
      ¬ EdgeColorable (H.restrict K (Subset.trans hKV₁ (Subset.trans hV₁S hS))) 6 :=
    ⟨V₁.card, V₁, Subset.refl V₁, rfl, hV₁_not6⟩
  obtain ⟨K, hKV₁, hKcard, hKnot⟩ := Nat.find_spec hexK
  have hKS : K ⊆ H.edges := Subset.trans hKV₁ (Subset.trans hV₁S hS)
  have hKdel : ∀ e ∈ K, EdgeColorable (H.restrict (K.erase e) (Subset.trans (erase_subset _ _) hKS)) 6 := by
    intro e heK
    by_contra hbad
    exact Nat.find_min hexK (hKcard ▸ card_erase_lt_of_mem heK)
      ⟨K.erase e, Subset.trans (erase_subset _ _) hKV₁, rfl, hbad⟩
  have hKdeg7 : ∀ e ∈ K, ((K.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ 7 := by
    intro e heK
    exact le_trans (card_le_card (filter_subset_filter _ (erase_subset_erase e hKV₁)))
      (hV₁_deg7 e (hKV₁ heK))
  have hKnoclq : ∀ C ⊆ K, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) → C.card < 7 :=
    fun C hCK hinter => Nat.lt_succ_of_le (hnoclq6 C (Subset.trans hCK hKS) hinter)
  -- `no_critical_delta_le_k_small` rules out `K.card ≤ 12`, forcing `K.card = 13`!
  have hK13 : K.card = 13 := by
    have hKle : K.card ≤ 13 := le_trans (card_le_card hKV₁) hV₁_le13
    by_contra hne13
    exact no_critical_delta_le_k_small H hKS (Or.inr ⟨rfl, by omega⟩) hKnot hKdel hKdeg7 hKnoclq
  -- Hence `|V₁| = 13`, and since `|V₁| ≤ |S \ V₁|` (wait: we also need `|V₁| ≤ |S \ V₁|`, let's note `|V₁| ≤ |S \ V₁|` in `hex_split`!):
  have hV₁_13 : V₁.card = 13 := by have := card_le_card hKV₁; omega
  -- Wait: use `S.card = 26`? We need `V₁.card ≤ (S \ V₁).card` from `hex_split`!
  -- Re-check `|S \ V₁|`: `S \ V₁` is NOT 6-colorable either if `|S \ V₁| ≤ 12`!
  -- Actually `S \ V₁` has `|S \ V₁| ≤ 13` whenever `|S| ≤ 26`, and if `|S \ V₁| < 13`, then `S \ V₁` would be 6-colorable!
  -- Let's apply the exact same argument to `S \ V₁` when `(S \ V₁).card ≤ 12`!
  have hV₂_ge13 : 13 ≤ (S \ V₁).card := by
    by_contra hlt13
    have hV₂_col6 : EdgeColorable (H.restrict (S \ V₁) (Subset.trans sdiff_subset hS)) 6 := by
      by_contra hnot6
      have hexK2 : ∃ m : ℕ, ∃ (K₂ : Finset (Finset V)) (hK₂V₂ : K₂ ⊆ S \ V₁), K₂.card = m ∧
          ¬ EdgeColorable (H.restrict K₂ (Subset.trans hK₂V₂ (Subset.trans sdiff_subset hS))) 6 :=
        ⟨(S \ V₁).card, S \ V₁, Subset.refl _, rfl, hnot6⟩
      obtain ⟨K₂, hK₂V₂, hK₂c, hK₂not⟩ := Nat.find_spec hexK2
      have hK₂S : K₂ ⊆ H.edges := Subset.trans hK₂V₂ (Subset.trans sdiff_subset hS)
      have hK₂del : ∀ e ∈ K₂,
          EdgeColorable (H.restrict (K₂.erase e) (Subset.trans (erase_subset _ _) hK₂S)) 6 := by
        intro e heK₂
        by_contra hbad
        exact Nat.find_min hexK2 (hK₂c ▸ card_erase_lt_of_mem heK₂)
          ⟨K₂.erase e, Subset.trans (erase_subset _ _) hK₂V₂, rfl, hbad⟩
      have hK₂deg : ∀ e ∈ K₂, ((K₂.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ 7 :=
        fun e he => le_trans (card_le_card (filter_subset_filter _ (erase_subset_erase e hK₂V₂)))
          (hV₂_deg7 e (hK₂V₂ he))
      have hK₂clq : ∀ C ⊆ K₂, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) → C.card < 7 :=
        fun C hC hinter => Nat.lt_succ_of_le (hnoclq6 C (Subset.trans hC hK₂S) hinter)
      have hK₂le : K₂.card ≤ 12 := by have := card_le_card hK₂V₂; omega
      exact no_critical_delta_le_k_small H hK₂S (Or.inr ⟨rfl, hK₂le⟩) hK₂not hK₂del hK₂deg hK₂clq
    have hV₁_col7 : EdgeColorable (H.restrict V₁ (Subset.trans hV₁S hS)) 7 :=
      edgeColorable_of_brooks H (Subset.trans hV₁S hS) (Δ := 7) (by decide) hV₁_deg7
        (fun C hC hinter => le_trans (hnoclq6 C (Subset.trans hC (Subset.trans hV₁S hS)) hinter)
          (by decide))
    have h13 : EdgeColorable (H.restrict S hS) (7 + 6) :=
      edgeColorable_add_of_bipartition (H.restrict S hS) hV₁S hV₁_col7 hV₂_col6
    exact hSnot h13
  -- Therefore `S.card = 26`, so `H.edges.card = 26`, hence `H` is an `STS(13)`!
  have hE26 : H.edges.card = 26 := by
    have hsp := card_sdiff_add_card_eq_card hV₁S
    have hle := card_le_card hS
    omega
  have hcov : H.IsPairCovering :=
    (threeUniform_isPairCovering_iff_card_edges H h3).mpr (by rw [hn13, hE26]; decide)
  exact hnot (sts13_edgeColorable_13 H hn13 h3 hcov)

/-- **Proposition 5 (`threeUniform_colorable_11_to_14`)**: Every 3-uniform simple linear
hypergraph on `n ∈ {11, 12, 13, 14}` vertices is `n`-edge-colorable (unconditional pure-kernel
Lean 4 proof, zero SAT solvers and zero external backtracking). -/
theorem threeUniform_colorable_11_to_14 [Fintype V] (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn11 : 11 ≤ n) (hn14 : n ≤ 14)
    (h3 : ∀ e ∈ H.edges, e.card = 3) :
    EdgeColorable H n := by
  have hcases : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact threeUniform_colorable_11 H hn h3
  · exact threeUniform_colorable_12 H hn h3
  · exact threeUniform_colorable_13 H hn h3
  · exact threeUniform_colorable_14 H hn h3

/-- Unified 3-uniform EFL across **all `1 ≤ n ≤ 14`** in pure-kernel Lean 4. -/
theorem threeUniform_colorable_le_14 [Fintype V] (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn1 : 1 ≤ n) (hn14 : n ≤ 14)
    (h3 : ∀ e ∈ H.edges, e.card = 3) :
    EdgeColorable H n := by
  by_cases h10 : n ≤ 10
  · exact threeUniform_colorable_le_10 H hn hn1 h10 h3
  · exact threeUniform_colorable_11_to_14 H hn (by omega) hn14 h3

end Cases11And13

end ErdosFaberLovasz
