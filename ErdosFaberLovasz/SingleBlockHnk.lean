/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosFaberLovasz.MatchingCapacity
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic

/-!
# Complete All-$(n, k)$ Chromatic Index of $\mathcal{H}_{n, k}$

Determines the exact chromatic index `χ'(H_{n, k})` for **every** `n ≥ 3` and **every** `2 ≤ k ≤ n`,
including closing the entire Kirchweger–Peitl–Szeider (SAT 2023) open odd quadratic gap
`2k + 1 ≤ n ≤ k^2 - 2k + 2`:

1. **Single-Block Linear Space `Hnk n k`**: one `k`-block `blockFinset n k = {0, …, k - 1}` plus
   all `n.choose 2 - k.choose 2` uncovered 2-edges on `Fin n`.
2. **Constructive Combinatorial Engines (100% Pure-Kernel, Zero External Appeals)**:
   - `exists_perfect_matching_factorization`: explicit `ZMod (2t + 1)` 1-factorization of `K_r`
     into `r - 1` perfect matchings for every even `r ≥ 2`.
   - `exists_equitable_matching_partition`: elementary partition-based Kempe-component swap
     balancing any `q`-matching partition so `|N_{c_1}| ≤ |N_{c_2}| + 1` (`|E| / q ≤ |N_c|`).
   - `birkhoff_von_neumann_nat` & `konig_bipartite_edge_coloring`: Birkhoff–von Neumann
     decomposition of `k`-regular `ℕ`-matrices via Hall's Marriage Theorem
     (`Finset.all_card_le_biUnion_card_iff_existsInjective'`), yielding König's bipartite
     `Δ`-edge-coloring theorem via symmetric `(L ⊕ R)` regularization.
3. **Complete All-$(n, k)$ Theorem (`chiPrime_Hnk`)**:
   - `k = n` $\implies$ `χ'(H_{n, n}) = 1`.
   - `2 ≤ k < n` and (`Odd (n - k)` or (`Odd n ∧ Odd k ∧ k * (k - 2) + 3 ≤ n`))
     $\implies$ `χ'(H_{n, k}) = n`.
   - Otherwise (`Even n ∧ Even k`, or `Odd n ∧ Odd k ∧ n ≤ k * (k - 2) + 2`)
     $\implies$ `χ'(H_{n, k}) = n - 1`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace ErdosFaberLovasz

open Finset

/-! ### 1. Definition & Structural Properties of $\mathcal{H}_{n, k}$ -/

section HnkDef

theorem card_blockFinset {n k : ℕ} (hkn : k ≤ n) :
    (blockFinset n k).card = k := by
  have h : (blockFinset n k).card = (univ : Finset (Fin k)).card := by
    symm
    apply card_bij (fun (i : Fin k) _ => (⟨i.1, lt_of_lt_of_le i.2 hkn⟩ : Fin n))
    · intro i _; simp [blockFinset, i.2]
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro v hv
      rw [blockFinset, mem_filter] at hv
      exact ⟨⟨v.1, hv.2⟩, mem_univ _, Fin.ext rfl⟩
  simpa using h

theorem card_univ_sdiff {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V) :
    ((univ : Finset V) \ s).card = Fintype.card V - s.card := by
  have hsp := card_sdiff_add_card_eq_card (subset_univ s)
  rw [card_univ] at hsp
  omega

/-- The single-block linear space $\mathcal{H}_{n, k}$ on `Fin n` (`2 ≤ k ≤ n`): one `k`-block
`{0, …, k - 1}` together with all uncovered 2-edges. -/
def Hnk (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : LinearHypergraph (Fin n) where
  edges := insert (blockFinset n k) (hnkTwoEdges n k)
  rank_ge_two e he := by
    rcases mem_insert.mp he with rfl | hp
    · rw [card_blockFinset hkn]; exact hk
    · rw [hnkTwoEdges, mem_filter, mem_powersetCard] at hp; omega
  linear e he f hf hne := by
    have two_not_sub : ∀ {p g : Finset (Fin n)}, p.card = 2 → ¬ p ⊆ g → (g ∩ p).card ≤ 1 := by
      intro p g hp hnot
      by_contra hgt
      have hle : (g ∩ p).card ≤ p.card := card_le_card inter_subset_right
      have hpg : g ∩ p = p := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hnot (hpg ▸ inter_subset_left)
    rcases mem_insert.mp he with rfl | heP <;> rcases mem_insert.mp hf with rfl | hfP
    · exact absurd rfl hne
    · rw [hnkTwoEdges, mem_filter, mem_powersetCard] at hfP
      exact two_not_sub hfP.1.2 hfP.2
    · rw [hnkTwoEdges, mem_filter, mem_powersetCard] at heP
      rw [inter_comm]
      exact two_not_sub heP.1.2 heP.2
    · rw [hnkTwoEdges, mem_filter, mem_powersetCard] at heP hfP
      refine two_not_sub hfP.1.2 ?_
      intro hsub
      exact hne (eq_of_subset_of_card_le hsub (by omega)).symm

theorem hnk_isPairCovering {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (Hnk n k hk hkn).IsPairCovering := by
  intro u v huv
  by_cases hsub : ({u, v} : Finset (Fin n)) ⊆ blockFinset n k
  · exact ⟨blockFinset n k, mem_insert_self _ _, hsub (by simp), hsub (by simp)⟩
  · refine ⟨{u, v}, mem_insert_of_mem ?_, by simp, by simp⟩
    rw [hnkTwoEdges, mem_filter, mem_powersetCard]
    exact ⟨⟨subset_univ _, card_pair huv⟩, hsub⟩

theorem block_notMem_hnkTwoEdges (n k : ℕ) :
    blockFinset n k ∉ hnkTwoEdges n k := by
  rw [hnkTwoEdges, mem_filter]
  intro h
  exact h.2 (Subset.refl _)

theorem card_hnkTwoEdges {n k : ℕ} (hkn : k ≤ n) :
    (hnkTwoEdges n k).card = n.choose 2 - k.choose 2 := by
  let A := (univ : Finset (Fin n)).powersetCard 2
  let B := (blockFinset n k).powersetCard 2
  have hBsub : B ⊆ A := powersetCard_mono (subset_univ _)
  have heq : hnkTwoEdges n k = A \ B := by
    ext p
    simp only [hnkTwoEdges, A, B, mem_filter, mem_sdiff, mem_powersetCard]
    constructor
    · rintro ⟨⟨hu, hc2⟩, hnot⟩
      exact ⟨⟨hu, hc2⟩, fun ⟨hb, _⟩ => hnot hb⟩
    · rintro ⟨⟨hu, hc2⟩, hnot⟩
      exact ⟨⟨hu, hc2⟩, fun hb => hnot ⟨hb, hc2⟩⟩
  have hsplit := card_sdiff_add_card_eq_card hBsub
  have hA : A.card = n.choose 2 := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hB : B.card = k.choose 2 := by rw [card_powersetCard, card_blockFinset hkn]
  rw [heq]
  omega

theorem hnk_largeEdges_of_ge_three {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    (Hnk n k (by omega) hkn).largeEdges = {blockFinset n k} := by
  ext e
  simp only [LinearHypergraph.largeEdges, Hnk, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | hp, h3⟩
    · rfl
    · rw [hnkTwoEdges, mem_filter, mem_powersetCard] at hp
      omega
  · rintro rfl
    rw [card_blockFinset hkn]
    exact ⟨Or.inl rfl, hk3⟩

theorem hnk_oddLargeEdges_of_odd {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) (hoddk : Odd k) :
    (Hnk n k (by omega) hkn).oddLargeEdges = {blockFinset n k} := by
  ext e
  simp only [LinearHypergraph.oddLargeEdges, Hnk, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | hp, _, _⟩
    · rfl
    · rw [hnkTwoEdges, mem_filter, mem_powersetCard] at hp
      omega
  · rintro rfl
    rw [card_blockFinset hkn]
    exact ⟨Or.inl rfl, hk3, hoddk⟩

theorem hnk_twoEdges_of_ge_three {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    (Hnk n k (by omega) hkn).twoEdges = hnkTwoEdges n k := by
  ext e
  simp only [LinearHypergraph.twoEdges, Hnk, mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hp, h2⟩
    · rw [card_blockFinset hkn] at h2; omega
    · exact hp
  · intro hp
    have h2 : e.card = 2 := ((mem_powersetCard.mp (mem_filter.mp hp).1)).2
    exact ⟨Or.inr hp, h2⟩

end HnkDef

/-! ### 2. Explicit 1-Factorization of $K_r$ for Even $r \ge 2$ -/

section EvenFactorization

/-- Explicit inverse of `2` in `ZMod (2 * t + 1)`: `2 * (t + 1) = (2 * t + 1) + 1 = 1`. -/
theorem two_mul_invZMod (t : ℕ) :
    (2 : ZMod (2 * t + 1)) * (t + 1 : ZMod (2 * t + 1)) = 1 := by
  have h0 : ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) = 0 := ZMod.natCast_self (2 * t + 1)
  have h1 : (2 : ZMod (2 * t + 1)) * (t + 1 : ZMod (2 * t + 1)) =
      ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) + 1 := by
    push_cast
    ring
  rw [h1, h0, zero_add]

/-- Fixed-point-free involution on `Option (ZMod (2 * t + 1))` for color `s`. -/
def mateZMod (t : ℕ) (s : ZMod (2 * t + 1)) :
    Option (ZMod (2 * t + 1)) → Option (ZMod (2 * t + 1))
  | none => some s
  | some x => if x = s then none else some (2 * s - x)

theorem mateZMod_involutive (t : ℕ) (s : ZMod (2 * t + 1))
    (u : Option (ZMod (2 * t + 1))) :
    mateZMod t s (mateZMod t s u) = u := by
  cases u with
  | none => simp [mateZMod]
  | some x =>
    by_cases hxs : x = s
    · subst hxs; simp [mateZMod]
    · have hne : 2 * s - x ≠ s := by
        intro heq
        apply hxs
        calc x = 2 * s - (2 * s - x) := by ring
          _ = 2 * s - s := by rw [heq]
          _ = s := by ring
      simp only [mateZMod, hxs, hne, ↓reduceIte]
      congr 1
      ring

theorem mateZMod_ne_self (t : ℕ) (s : ZMod (2 * t + 1))
    (u : Option (ZMod (2 * t + 1))) :
    mateZMod t s u ≠ u := by
  cases u with
  | none => simp [mateZMod]
  | some x =>
    by_cases hxs : x = s
    · subst hxs; simp [mateZMod]
    · simp only [mateZMod, hxs, ↓reduceIte, ne_eq, Option.some.injEq]
      intro heq
      have hdiff : (2 : ZMod (2 * t + 1)) * (s - x) = 0 := by
        calc (2 : ZMod (2 * t + 1)) * (s - x) = (2 * s - x) - x := by ring
          _ = x - x := by rw [heq]
          _ = 0 := sub_self x
      have hzero : s - x = 0 := by
        calc s - x = 1 * (s - x) := (one_mul _).symm
          _ = ((2 : ZMod (2 * t + 1)) * (t + 1 : ZMod (2 * t + 1))) * (s - x) := by
              rw [two_mul_invZMod t]
          _ = (t + 1 : ZMod (2 * t + 1)) * ((2 : ZMod (2 * t + 1)) * (s - x)) := by ring
          _ = 0 := by rw [hdiff, mul_zero]
      exact hxs (sub_eq_zero.mp hzero).symm

theorem existsUnique_mateZMod {t : ℕ} {u v : Option (ZMod (2 * t + 1))} (huv : u ≠ v) :
    ∃! s : ZMod (2 * t + 1), mateZMod t s u = v := by
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some y =>
      refine ⟨y, by simp [mateZMod], fun s hs => ?_⟩
      simpa [mateZMod] using hs
  | some x =>
    cases v with
    | none =>
      refine ⟨x, by simp [mateZMod], fun s hs => ?_⟩
      by_cases hxs : x = s
      · exact hxs.symm
      · simp [mateZMod, hxs] at hs
    | some y =>
      have hxy : x ≠ y := fun h => huv (congrArg some h)
      let s₀ : ZMod (2 * t + 1) := (t + 1 : ZMod (2 * t + 1)) * (x + y)
      have h2s₀ : 2 * s₀ = x + y := by
        calc (2 : ZMod (2 * t + 1)) * s₀
            = ((2 : ZMod (2 * t + 1)) * (t + 1 : ZMod (2 * t + 1))) * (x + y) := by ring
          _ = 1 * (x + y) := by rw [two_mul_invZMod t]
          _ = x + y := one_mul _
      have hxs₀ : x ≠ s₀ := by
        intro h0
        apply hxy
        have : 2 * x = x + y := h0 ▸ h2s₀
        calc x = 2 * x - x := by ring
          _ = (x + y) - x := by rw [this]
          _ = y := by ring
      refine ⟨s₀, ?_, ?_⟩
      · simp only [mateZMod, hxs₀, ↓reduceIte, Option.some.injEq]
        calc 2 * s₀ - x = (x + y) - x := by rw [h2s₀]
          _ = y := by ring
      · intro s hs
        by_cases hxs : x = s
        · simp [mateZMod, hxs] at hs
        · simp only [mateZMod, hxs, ↓reduceIte, Option.some.injEq] at hs
          have hsum : 2 * s = x + y := by
            calc 2 * s = x + (2 * s - x) := by ring
              _ = x + y := by rw [hs]
          calc s = 1 * s := (one_mul s).symm
            _ = ((2 : ZMod (2 * t + 1)) * (t + 1 : ZMod (2 * t + 1))) * s := by
                rw [two_mul_invZMod t]
            _ = (t + 1 : ZMod (2 * t + 1)) * (2 * s) := by ring
            _ = (t + 1 : ZMod (2 * t + 1)) * (x + y) := by rw [hsum]

/-- Every finite vertex set `W : Finset V` of even size `r ≥ 2` admits a 1-factorization of
`W.powersetCard 2` into `r - 1` pairwise disjoint perfect matchings `F : Fin (r - 1) → Finset (Finset V)`. -/
theorem exists_perfect_matching_factorization {V : Type*} [DecidableEq V]
    (W : Finset V) (hr2 : 2 ≤ W.card) (heven : Even W.card) :
    ∃ F : Fin (W.card - 1) → Finset (Finset V),
      (∀ i, F i ⊆ W.powersetCard 2) ∧
      (∀ i, (F i : Set (Finset V)).PairwiseDisjoint id) ∧
      (∀ i, (F i).biUnion id = W) ∧
      (∀ i, (F i).card = W.card / 2) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (F i₁) (F i₂)) ∧
      (univ.biUnion F = W.powersetCard 2) := by
  classical
  rcases heven with ⟨m, hm_eq⟩
  have hm1 : 1 ≤ m := by omega
  let t := m - 1
  have hWcard : W.card = 2 * t + 2 := by omega
  have : NeZero (2 * t + 1) := ⟨by omega⟩
  have hcard_opt : Fintype.card W = Fintype.card (Option (ZMod (2 * t + 1))) := by
    rw [Fintype.card_coe, hWcard, Fintype.card_option, ZMod.card]
  let eW : W ≃ Option (ZMod (2 * t + 1)) := Fintype.equivOfCardEq hcard_opt
  have hcard_col : Fintype.card (Fin (W.card - 1)) = Fintype.card (ZMod (2 * t + 1)) := by
    rw [Fintype.card_fin, ZMod.card, hWcard]
    omega
  let eCol : Fin (W.card - 1) ≃ ZMod (2 * t + 1) := Fintype.equivOfCardEq hcard_col
  let partner : Fin (W.card - 1) → W → W := fun i x =>
    eW.symm (mateZMod t (eCol i) (eW x))
  have hpart_inv : ∀ i x, partner i (partner i x) = x := by
    intro i x
    simp [partner, mateZMod_involutive]
  have hpart_ne : ∀ i x, (partner i x : V) ≠ x.1 := by
    intro i x heq
    have hsub : partner i x = x := Subtype.ext heq
    have : eW (partner i x) = eW x := congrArg eW hsub
    simp only [partner, Equiv.apply_symm_apply] at this
    exact mateZMod_ne_self t (eCol i) (eW x) this
  let F : Fin (W.card - 1) → Finset (Finset V) := fun i =>
    W.attach.image (fun x => ({x.1, (partner i x).1} : Finset V))
  have hF_sub : ∀ i, F i ⊆ W.powersetCard 2 := by
    intro i p hp
    rcases mem_image.mp hp with ⟨x, _, rfl⟩
    rw [mem_powersetCard]
    refine ⟨?_, card_pair (hpart_ne i x).symm⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact x.2
    · exact (partner i x).2
  have hF_pw : ∀ i, (F i : Set (Finset V)).PairwiseDisjoint id := by
    intro i p₁ hp₁ p₂ hp₂ hne
    rw [mem_coe] at hp₁ hp₂
    rcases mem_image.mp hp₁ with ⟨x₁, _, rfl⟩
    rcases mem_image.mp hp₂ with ⟨x₂, _, rfl⟩
    rw [Function.onFun, id_eq, id_eq, disjoint_left]
    intro z hz1 hz2
    apply hne
    simp only [mem_insert, mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with hx2 | hy2
    · have hx : x₁ = x₂ := Subtype.ext hx2
      subst hx; rfl
    · have hx : x₁ = partner i x₂ := Subtype.ext hy2
      subst hx
      rw [hpart_inv, pair_comm]
    · have hy : partner i x₁ = x₂ := Subtype.ext hx2
      have hx : x₁ = partner i x₂ := by rw [← hy, hpart_inv]
      subst hx
      rw [hpart_inv, pair_comm]
    · have hy : partner i x₁ = partner i x₂ := Subtype.ext hy2
      have hx : x₁ = x₂ := by rw [← hpart_inv i x₁, hy, hpart_inv]
      subst hx; rfl
  have hF_bi : ∀ i, (F i).biUnion id = W := by
    intro i
    apply Subset.antisymm
    · intro z hz
      rcases mem_biUnion.mp hz with ⟨p, hp, hzp⟩
      exact (mem_powersetCard.mp (hF_sub i hp)).1 hzp
    · intro z hz
      refine mem_biUnion.mpr ⟨{z, (partner i ⟨z, hz⟩).1}, ?_, by simp⟩
      exact mem_image.mpr ⟨⟨z, hz⟩, mem_attach _ _, rfl⟩
  have hF_card : ∀ i, (F i).card = W.card / 2 := by
    intro i
    have hsum : W.card = 2 * (F i).card := by
      calc W.card = ((F i).biUnion id).card := by rw [hF_bi i]
        _ = ∑ p ∈ F i, p.card := card_biUnion (hF_pw i)
        _ = ∑ _p ∈ F i, 2 := sum_congr rfl fun p hp => (mem_powersetCard.mp (hF_sub i hp)).2
        _ = (F i).card * 2 := by simp
        _ = 2 * (F i).card := Nat.mul_comm _ _
    omega
  have hF_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (F i₁) (F i₂) := by
    intro i₁ i₂ hne
    rw [disjoint_left]
    intro p hp1 hp2
    rcases mem_image.mp hp1 with ⟨x₁, _, rfl⟩
    rcases mem_image.mp hp2 with ⟨x₂, _, heq⟩
    have hx1_in : x₁.1 ∈ ({x₂.1, (partner i₂ x₂).1} : Finset V) :=
      heq ▸ mem_insert_self x₁.1 _
    have hy1_in : (partner i₁ x₁).1 ∈ ({x₂.1, (partner i₂ x₂).1} : Finset V) :=
      heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hx1_in hy1_in
    have hsame_partner : partner i₁ x₁ = partner i₂ x₁ := by
      rcases hx1_in with hx12 | hx1p2
      · have hx : x₁ = x₂ := Subtype.ext hx12
        subst hx
        rcases hy1_in with hp1x | hp1p2
        · exfalso; exact hpart_ne i₁ x₁ hp1x
        · exact Subtype.ext hp1p2
      · have hx : x₁ = partner i₂ x₂ := Subtype.ext hx1p2
        have hx2_eq : partner i₂ x₁ = x₂ := by rw [hx, hpart_inv]
        rcases hy1_in with hp1x2 | hp1p2
        · rw [hx2_eq]; exact Subtype.ext hp1x2
        · exfalso; exact hpart_ne i₁ x₁ (hp1p2.trans hx1p2.symm)
    have hmate_eq : mateZMod t (eCol i₁) (eW x₁) = mateZMod t (eCol i₂) (eW x₁) :=
      eW.symm.injective hsame_partner
    have hexU := existsUnique_mateZMod (t := t) (mateZMod_ne_self t (eCol i₁) (eW x₁)).symm
    have hcol_eq : eCol i₁ = eCol i₂ := hexU.unique rfl hmate_eq.symm
    exact hne (eCol.injective hcol_eq)
  have hF_all : univ.biUnion F = W.powersetCard 2 := by
    apply Subset.antisymm
    · intro p hp
      rcases mem_biUnion.mp hp with ⟨i, _, hpi⟩
      exact hF_sub i hpi
    · intro p hp
      rw [mem_powersetCard] at hp
      rcases card_eq_two.mp hp.2 with ⟨u, v, huv, rfl⟩
      let uW : W := ⟨u, hp.1 (by simp)⟩
      let vW : W := ⟨v, hp.1 (by simp)⟩
      have huvW : eW uW ≠ eW vW := fun h => huv (congrArg Subtype.val (eW.injective h))
      obtain ⟨s, hs, _⟩ := existsUnique_mateZMod huvW
      let i := eCol.symm s
      have hpart_uv : partner i uW = vW := by
        simp [partner, i, hs]
      refine mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
      refine mem_image.mpr ⟨uW, mem_attach _ _, ?_⟩
      rw [hpart_uv]
  exact ⟨F, hF_sub, hF_pw, hF_bi, hF_card, hF_disj, hF_all⟩

end EvenFactorization

/-! ### 3. Elementary Partition-Based Kempe Matching Balancing -/

section KempeBalancing

/-- By `Finset.induction` on any 2-edge set `E_sub ⊆ W.powersetCard 2`, `W` partitions into
pairwise disjoint nonempty parts `parts` such that no edge of `E_sub` crosses between parts and
every `P ∈ parts` satisfies `P.card ≤ (E_sub.filter (· ⊆ P)).card + 1`. -/
theorem exists_component_parts {V : Type*} [DecidableEq V]
    (W : Finset V) {E_sub : Finset (Finset V)} (hE : E_sub ⊆ W.powersetCard 2) :
    ∃ parts : Finset (Finset V),
      (parts : Set (Finset V)).PairwiseDisjoint id ∧
      parts.biUnion id = W ∧
      (∀ P ∈ parts, P.Nonempty) ∧
      (∀ e ∈ E_sub, ∃ P ∈ parts, e ⊆ P) ∧
      (∀ P ∈ parts, P.card ≤ (E_sub.filter (fun e => e ⊆ P)).card + 1) := by
  revert hE
  induction E_sub using Finset.induction with
  | empty =>
    intro _
    let parts0 := W.image (fun w => ({w} : Finset V))
    refine ⟨parts0, ?_, ?_, ?_, ?_, ?_⟩
    · intro P₁ hP₁ P₂ hP₂ hne
      rw [mem_coe, mem_image] at hP₁ hP₂
      rcases hP₁ with ⟨w₁, _, rfl⟩
      rcases hP₂ with ⟨w₂, _, rfl⟩
      rw [Function.onFun, id_eq, id_eq, disjoint_singleton]
      exact fun hw => hne (congrArg _ hw)
    · ext x
      simp [parts0]
    · intro P hP
      rcases mem_image.mp hP with ⟨w, _, rfl⟩
      exact singleton_nonempty w
    · intro e he; exact (notMem_empty e he).elim
    · intro P hP
      rcases mem_image.mp hP with ⟨w, _, rfl⟩
      simp
  | insert e₀ S he₀S ih =>
    intro hE
    have hS_sub : S ⊆ W.powersetCard 2 := Subset.trans (subset_insert e₀ S) hE
    have he₀W : e₀ ∈ W.powersetCard 2 := hE (mem_insert_self e₀ S)
    rw [mem_powersetCard] at he₀W
    rcases card_eq_two.mp he₀W.2 with ⟨u, v, huv, rfl⟩
    obtain ⟨parts', hpw', hbi', hne', hcov', hcard'⟩ := ih hS_sub
    have huW : u ∈ parts'.biUnion id := by rw [hbi']; exact he₀W.1 (by simp)
    have hvW : v ∈ parts'.biUnion id := by rw [hbi']; exact he₀W.1 (by simp)
    rcases mem_biUnion.mp huW with ⟨Pu, hPu, huPu⟩
    rcases mem_biUnion.mp hvW with ⟨Pv, hPv, hvPv⟩
    by_cases hsame : Pu = Pv
    · subst hsame
      refine ⟨parts', hpw', hbi', hne', ?_, ?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl | heS
        · refine ⟨Pu, hPu, ?_⟩
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · exact hcov' e heS
      · intro P hP
        have hle_old := hcard' P hP
        have hmono : S.filter (fun e => e ⊆ P) ⊆ (insert ({u, v} : Finset V) S).filter (fun e => e ⊆ P) :=
          filter_subset_filter _ (subset_insert _ _)
        have := card_le_card hmono
        omega
    · have hdisj_uv : Disjoint Pu Pv := hpw' hPu hPv hsame
      let rest := (parts'.erase Pu).erase Pv
      let Puv := Pu ∪ Pv
      let parts := insert Puv rest
      have hdisj_Puv_rest : ∀ Q ∈ rest, Disjoint Puv Q := by
        intro Q hQ
        have hQ_ne_Pv : Q ≠ Pv := (mem_erase.mp hQ).1
        have hQ_er1 := mem_erase.mp (mem_of_mem_erase hQ)
        have d1 : Disjoint Pu Q := hpw' hPu hQ_er1.2 hQ_er1.1.symm
        have d2 : Disjoint Pv Q := hpw' hPv hQ_er1.2 hQ_ne_Pv.symm
        exact Finset.disjoint_union_left.mpr ⟨d1, d2⟩
      refine ⟨parts, ?_, ?_, ?_, ?_, ?_⟩
      · rw [coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hpw'.subset (Subset.trans (erase_subset _ _) (erase_subset _ _)),
          fun Q hQ _ => hdisj_Puv_rest Q hQ⟩
      · ext x
        simp only [parts, rest, Puv, biUnion_insert, id_eq, mem_union, mem_biUnion]
        rw [← hbi']
        simp only [mem_biUnion, id_eq]
        constructor
        · rintro ((hxPu | hxPv) | ⟨Q, hQ, hxQ⟩)
          · exact ⟨Pu, hPu, hxPu⟩
          · exact ⟨Pv, hPv, hxPv⟩
          · exact ⟨Q, mem_of_mem_erase (mem_of_mem_erase hQ), hxQ⟩
        · rintro ⟨Q, hQ, hxQ⟩
          by_cases hQu : Q = Pu
          · subst hQu; exact Or.inl (Or.inl hxQ)
          · by_cases hQv : Q = Pv
            · subst hQv; exact Or.inl (Or.inr hxQ)
            · exact Or.inr ⟨Q, mem_erase.mpr ⟨hQv, mem_erase.mpr ⟨hQu, hQ⟩⟩, hxQ⟩
      · intro P hP
        rcases mem_insert.mp hP with rfl | hPrest
        · exact (hne' Pu hPu).mono subset_union_left
        · exact hne' P (mem_of_mem_erase (mem_of_mem_erase hPrest))
      · intro e he
        rcases mem_insert.mp he with rfl | heS
        · refine ⟨Puv, mem_insert_self _ _, ?_⟩
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_union_left Pv huPu
          · exact mem_union_right Pu hvPv
        · obtain ⟨Q, hQ, heQ⟩ := hcov' e heS
          by_cases hQu : Q = Pu
          · subst hQu
            exact ⟨Puv, mem_insert_self _ _, Subset.trans heQ subset_union_left⟩
          · by_cases hQv : Q = Pv
            · subst hQv
              exact ⟨Puv, mem_insert_self _ _, Subset.trans heQ subset_union_right⟩
            · exact ⟨Q, mem_insert_of_mem (mem_erase.mpr ⟨hQv, mem_erase.mpr ⟨hQu, hQ⟩⟩), heQ⟩
      · intro P hP
        rcases mem_insert.mp hP with rfl | hPrest
        · -- Bound for merged component `Puv = Pu ∪ Pv`:
          let Eu := S.filter (fun e => e ⊆ Pu)
          let Ev := S.filter (fun e => e ⊆ Pv)
          have hdisj_Eu_Ev : Disjoint Eu Ev := by
            rw [disjoint_left]
            intro e heu hev
            rw [mem_filter] at heu hev
            have he2 : e.card = 2 := (mem_powersetCard.mp (hS_sub heu.1)).2
            obtain ⟨z, hze⟩ := card_pos.mp (by omega : 0 < e.card)
            exact disjoint_left.mp hdisj_uv (heu.2 hze) (hev.2 hze)
          have hsub_ins : insert ({u, v} : Finset V) (Eu ∪ Ev) ⊆
              (insert ({u, v} : Finset V) S).filter (fun e => e ⊆ Puv) := by
            intro e he
            rw [mem_filter]
            rcases mem_insert.mp he with rfl | heUV
            · refine ⟨mem_insert_self _ _, ?_⟩
              intro z hz
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact mem_union_left Pv huPu
              · exact mem_union_right Pu hvPv
            · rcases mem_union.mp heUV with heEu | heEv
              · rw [mem_filter] at heEu
                exact ⟨mem_insert_of_mem heEu.1, Subset.trans heEu.2 subset_union_left⟩
              · rw [mem_filter] at heEv
                exact ⟨mem_insert_of_mem heEv.1, Subset.trans heEv.2 subset_union_right⟩
          have hnot_uv : ({u, v} : Finset V) ∉ Eu ∪ Ev := by
            intro hmem
            rcases mem_union.mp hmem with h1 | h2
            · exact he₀S (mem_filter.mp h1).1
            · exact he₀S (mem_filter.mp h2).1
          have hcard_ins : 1 + Eu.card + Ev.card ≤
              ((insert ({u, v} : Finset V) S).filter (fun e => e ⊆ Puv)).card := by
            have hc1 := card_le_card hsub_ins
            rw [card_insert_of_notMem hnot_uv, card_union_of_disjoint hdisj_Eu_Ev] at hc1
            omega
          have hPu_le : Pu.card ≤ Eu.card + 1 := hcard' Pu hPu
          have hPv_le : Pv.card ≤ Ev.card + 1 := hcard' Pv hPv
          have hPuv_card : Puv.card = Pu.card + Pv.card := card_union_of_disjoint hdisj_uv
          change Puv.card ≤ ((insert ({u, v} : Finset V) S).filter (fun e => e ⊆ Puv)).card + 1
          omega
        · have hP' := mem_of_mem_erase (mem_of_mem_erase hPrest)
          have hle_old := hcard' P hP'
          have hmono : S.filter (fun e => e ⊆ P) ⊆
              (insert ({u, v} : Finset V) S).filter (fun e => e ⊆ P) :=
            filter_subset_filter _ (subset_insert _ _)
          have := card_le_card hmono
          omega

/-- Single Kempe swap between two disjoint matchings `A, B ⊆ W.powersetCard 2` with
`B.card + 2 ≤ A.card`: produces `A', B'` partitioning `A ∪ B` into matchings of sizes
`A.card - 1` and `B.card + 1`. -/
theorem kempe_two_matching_step {V : Type*} [DecidableEq V]
    (W : Finset V) {A B : Finset (Finset V)}
    (hAW : A ⊆ W.powersetCard 2) (hBW : B ⊆ W.powersetCard 2)
    (hdisjAB : Disjoint A B)
    (hpwA : (A : Set (Finset V)).PairwiseDisjoint id)
    (hpwB : (B : Set (Finset V)).PairwiseDisjoint id)
    (hgap : B.card + 2 ≤ A.card) :
    ∃ A' B' : Finset (Finset V),
      A' ⊆ W.powersetCard 2 ∧ B' ⊆ W.powersetCard 2 ∧
      Disjoint A' B' ∧ A' ∪ B' = A ∪ B ∧
      (A' : Set (Finset V)).PairwiseDisjoint id ∧
      (B' : Set (Finset V)).PairwiseDisjoint id ∧
      A'.card = A.card - 1 ∧ B'.card = B.card + 1 := by
  obtain ⟨parts, hpwP, _, _, hcovP, hcardP⟩ :=
    exists_component_parts W (union_subset hAW hBW)
  -- Partition `A` and `B` across `P ∈ parts`:
  have part_sum : ∀ M : Finset (Finset V), M ⊆ A ∪ B →
      M.card = ∑ P ∈ parts, (M.filter (fun e => e ⊆ P)).card := by
    intro M hM
    have hdisj_M : (parts : Set (Finset V)).PairwiseDisjoint (fun P => M.filter (fun e => e ⊆ P)) := by
      intro P₁ hP₁ P₂ hP₂ hne
      rw [Function.onFun, disjoint_left]
      intro e he1 he2
      rw [mem_filter] at he1 he2
      have he2card : e.card = 2 :=
        (mem_powersetCard.mp ((union_subset hAW hBW) (hM he1.1))).2
      obtain ⟨z, hze⟩ := card_pos.mp (by omega : 0 < e.card)
      exact disjoint_left.mp (hpwP hP₁ hP₂ hne) (he1.2 hze) (he2.2 hze)
    have hbi_M : parts.biUnion (fun P => M.filter (fun e => e ⊆ P)) = M := by
      ext e
      simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨_, _, heM, _⟩; exact heM
      · intro heM
        obtain ⟨P, hP, heP⟩ := hcovP e (hM heM)
        exact ⟨P, hP, heM, heP⟩
    rw [← card_biUnion hdisj_M, hbi_M]
  have hAsum := part_sum A subset_union_left
  have hBsum := part_sum B subset_union_right
  -- In every component `P ∈ parts`, `a_P ≤ b_P + 1`:
  have hcomp_le : ∀ P ∈ parts,
      (A.filter (fun e => e ⊆ P)).card ≤ (B.filter (fun e => e ⊆ P)).card + 1 := by
    intro P hP
    let AP := A.filter (fun e => e ⊆ P)
    let BP := B.filter (fun e => e ⊆ P)
    have h2AP : 2 * AP.card ≤ P.card := by
      have hpwAP : (AP : Set (Finset V)).PairwiseDisjoint id := hpwA.subset (filter_subset _ _)
      have hsubAP : AP.biUnion id ⊆ P := by
        intro z hz
        rcases mem_biUnion.mp hz with ⟨e, heAP, hze⟩
        exact (mem_filter.mp heAP).2 hze
      calc 2 * AP.card = AP.card * 2 := Nat.mul_comm _ _
        _ = ∑ _e ∈ AP, 2 := by simp
        _ = ∑ e ∈ AP, e.card := sum_congr rfl fun e he =>
            (mem_powersetCard.mp (hAW (mem_filter.mp he).1)).2.symm
        _ = (AP.biUnion id).card := (card_biUnion hpwAP).symm
        _ ≤ P.card := card_le_card hsubAP
    have hP_le := hcardP P hP
    have hunion_filt : (A ∪ B).filter (fun e => e ⊆ P) = AP ∪ BP := filter_union _ _ _
    have hdisj_AP_BP : Disjoint AP BP :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisjAB
    rw [hunion_filt, card_union_of_disjoint hdisj_AP_BP] at hP_le
    change AP.card ≤ BP.card + 1
    omega
  -- Since `B.card < A.card`, some `P₀ ∈ parts` has `b_{P₀} < a_{P₀}`, hence `a_{P₀} = b_{P₀} + 1`:
  have hex_P₀ : ∃ P₀ ∈ parts,
      (B.filter (fun e => e ⊆ P₀)).card < (A.filter (fun e => e ⊆ P₀)).card := by
    by_contra hall_le
    have hle_sum : ∑ P ∈ parts, (A.filter (fun e => e ⊆ P)).card ≤
        ∑ P ∈ parts, (B.filter (fun e => e ⊆ P)).card := by
      refine sum_le_sum fun P hP => ?_
      by_contra hgt
      exact hall_le ⟨P, hP, Nat.lt_of_not_ge hgt⟩
    omega
  obtain ⟨P₀, hP₀, hlt_P₀⟩ := hex_P₀
  have heq_P₀ : (A.filter (fun e => e ⊆ P₀)).card = (B.filter (fun e => e ⊆ P₀)).card + 1 := by
    have := hcomp_le P₀ hP₀
    omega
  let AP₀ := A.filter (fun e => e ⊆ P₀)
  let BP₀ := B.filter (fun e => e ⊆ P₀)
  let A' := (A \ AP₀) ∪ BP₀
  let B' := (B \ BP₀) ∪ AP₀
  have hAP₀_sub : AP₀ ⊆ A := filter_subset _ _
  have hBP₀_sub : BP₀ ⊆ B := filter_subset _ _
  have hdisj_A_BP₀ : Disjoint (A \ AP₀) BP₀ :=
    Disjoint.mono sdiff_subset hBP₀_sub hdisjAB
  have hdisj_B_AP₀ : Disjoint (B \ BP₀) AP₀ :=
    Disjoint.mono sdiff_subset hAP₀_sub hdisjAB.symm
  refine ⟨A', B', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact union_subset (Subset.trans sdiff_subset hAW) (Subset.trans hBP₀_sub hBW)
  · exact union_subset (Subset.trans sdiff_subset hBW) (Subset.trans hAP₀_sub hAW)
  · rw [disjoint_left]
    intro e heA' heB'
    rcases mem_union.mp heA' with he1 | he2 <;> rcases mem_union.mp heB' with hf1 | hf2
    · exact disjoint_left.mp hdisjAB (sdiff_subset he1) (sdiff_subset hf1)
    · exact (mem_sdiff.mp he1).2 hf2
    · exact (mem_sdiff.mp hf1).2 he2
    · exact disjoint_left.mp hdisjAB (hAP₀_sub hf2) (hBP₀_sub he2)
  · ext e
    simp only [A', B', AP₀, BP₀, mem_union, mem_sdiff, mem_filter]
    tauto
  · -- `A'` is pairwise vertex-disjoint:
    intro e₁ he₁ e₂ he₂ hne
    rw [mem_coe] at he₁ he₂
    have cross_disj : ∀ {x y : Finset V}, x ∈ A \ AP₀ → y ∈ BP₀ → Disjoint x y := by
      intro x y hx hy
      rw [mem_sdiff] at hx
      obtain ⟨Q, hQ, hxQ⟩ := hcovP x (mem_union_left B hx.1)
      have hQ_ne : Q ≠ P₀ := fun h0 => hx.2 (mem_filter.mpr ⟨hx.1, h0 ▸ hxQ⟩)
      exact Disjoint.mono hxQ (mem_filter.mp hy).2 (hpwP hQ hP₀ hQ_ne)
    rcases mem_union.mp he₁ with h1 | h1 <;> rcases mem_union.mp he₂ with h2 | h2
    · exact hpwA (sdiff_subset h1) (sdiff_subset h2) hne
    · exact cross_disj h1 h2
    · exact (cross_disj h2 h1).symm
    · exact hpwB (hBP₀_sub h1) (hBP₀_sub h2) hne
  · -- `B'` is pairwise vertex-disjoint:
    intro e₁ he₁ e₂ he₂ hne
    rw [mem_coe] at he₁ he₂
    have cross_disj : ∀ {x y : Finset V}, x ∈ B \ BP₀ → y ∈ AP₀ → Disjoint x y := by
      intro x y hx hy
      rw [mem_sdiff] at hx
      obtain ⟨Q, hQ, hxQ⟩ := hcovP x (mem_union_right A hx.1)
      have hQ_ne : Q ≠ P₀ := fun h0 => hx.2 (mem_filter.mpr ⟨hx.1, h0 ▸ hxQ⟩)
      exact Disjoint.mono hxQ (mem_filter.mp hy).2 (hpwP hQ hP₀ hQ_ne)
    rcases mem_union.mp he₁ with h1 | h1 <;> rcases mem_union.mp he₂ with h2 | h2
    · exact hpwB (sdiff_subset h1) (sdiff_subset h2) hne
    · exact cross_disj h1 h2
    · exact (cross_disj h2 h1).symm
    · exact hpwA (hAP₀_sub h1) (hAP₀_sub h2) hne
  · have hsplitA := card_sdiff_add_card_eq_card hAP₀_sub
    have heq_P₀' : AP₀.card = BP₀.card + 1 := heq_P₀
    rw [card_union_of_disjoint hdisj_A_BP₀]
    change (A \ AP₀).card + BP₀.card = A.card - 1
    omega
  · have hsplitB := card_sdiff_add_card_eq_card hBP₀_sub
    have heq_P₀' : AP₀.card = BP₀.card + 1 := heq_P₀
    rw [card_union_of_disjoint hdisj_B_AP₀]
    change (B \ BP₀).card + AP₀.card = B.card + 1
    omega

/-- Equitable matching rebalance: any partition `N₀ : Fin q → Finset (Finset V)` (`0 < q`) of
`H₀ ⊆ W.powersetCard 2` into `q` matchings can be rebalanced into a `q`-matching partition `N`
of `H₀` satisfying `∀ c, H₀.card / q ≤ (N c).card`. -/
theorem exists_equitable_matching_partition {V : Type*} [DecidableEq V]
    (W : Finset V) {H₀ : Finset (Finset V)} (hH₀ : H₀ ⊆ W.powersetCard 2)
    {q : ℕ} (_hq : 0 < q)
    (N₀ : Fin q → Finset (Finset V))
    (hpw₀ : ∀ c, (N₀ c : Set (Finset V)).PairwiseDisjoint id)
    (hdisj₀ : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N₀ c₁) (N₀ c₂))
    (hun₀ : univ.biUnion N₀ = H₀) :
    ∃ N : Fin q → Finset (Finset V),
      (∀ c, N c ⊆ H₀) ∧
      (∀ c, (N c : Set (Finset V)).PairwiseDisjoint id) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
      (univ.biUnion N = H₀) ∧
      (∀ c₁ c₂, (N c₁).card ≤ (N c₂).card + 1) ∧
      (∀ c, H₀.card / q ≤ (N c).card) := by
  classical
  let IsValidPart : (Fin q → Finset (Finset V)) → Prop := fun N =>
    (∀ c, (N c : Set (Finset V)).PairwiseDisjoint id) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
    (univ.biUnion N = H₀)
  have hvalid₀ : IsValidPart N₀ := ⟨hpw₀, hdisj₀, hun₀⟩
  suffices hstrong : ∀ E_sq : ℕ, ∀ N : Fin q → Finset (Finset V),
      IsValidPart N → (∑ c : Fin q, (N c).card ^ 2) = E_sq →
      ∃ N' : Fin q → Finset (Finset V), IsValidPart N' ∧
        ∀ c₁ c₂, (N' c₁).card ≤ (N' c₂).card + 1 by
    obtain ⟨N, ⟨hpw, hdisj, hun⟩, hbal⟩ := hstrong _ N₀ hvalid₀ rfl
    have hsub : ∀ c, N c ⊆ H₀ := fun c => hun ▸ subset_biUnion_of_mem N (mem_univ c)
    refine ⟨N, hsub, hpw, hdisj, hun, hbal, ?_⟩
    intro c
    by_contra hlt_div
    have hm_le : (N c).card + 1 ≤ H₀.card / q := by omega
    let m := H₀.card / q
    have hqm : q * m ≤ H₀.card := Nat.mul_div_le H₀.card q
    have hcard_sum : H₀.card = ∑ c' : Fin q, (N c').card := by
      rw [← hun, card_biUnion (fun c₁ _ c₂ _ hne => hdisj c₁ c₂ hne)]
    have hstrict : ∑ c' : Fin q, (N c').card < ∑ _c' : Fin q, m := by
      apply sum_lt_sum
      · intro c' _
        exact le_trans (hbal c' c) hm_le
      · exact ⟨c, mem_univ c, by omega⟩
    have hsum_m : (∑ _c' : Fin q, m) = q * m := by simp
    omega
  intro E_sq
  induction E_sq using Nat.strong_induction_on with
  | h E_sq ih =>
    intro N hval hEq
    by_cases hbal : ∀ c₁ c₂ : Fin q, (N c₁).card ≤ (N c₂).card + 1
    · exact ⟨N, hval, hbal⟩
    · have hex_bad : ∃ c₁ c₂ : Fin q, (N c₂).card + 2 ≤ (N c₁).card := by
        by_contra hno
        apply hbal
        intro c₁ c₂
        by_contra hgt
        exact hno ⟨c₁, c₂, by omega⟩
      obtain ⟨c₁, c₂, hgap⟩ := hex_bad
      have hc12 : c₁ ≠ c₂ := fun h0 => by subst h0; omega
      have hN_sub : ∀ c, N c ⊆ W.powersetCard 2 := fun c =>
        Subset.trans (hval.2.2 ▸ subset_biUnion_of_mem N (mem_univ c)) hH₀
      obtain ⟨A', B', _, _, hdisjAB', hunAB', hpwA', hpwB', hcardA', hcardB'⟩ :=
        kempe_two_matching_step W (hN_sub c₁) (hN_sub c₂)
          (hval.2.1 c₁ c₂ hc12) (hval.1 c₁) (hval.1 c₂) hgap
      let N₁ : Fin q → Finset (Finset V) := fun c =>
        if c = c₁ then A' else if c = c₂ then B' else N c
      have hval₁ : IsValidPart N₁ := by
        refine ⟨?_, ?_, ?_⟩
        · intro c
          dsimp only [N₁]
          by_cases h1 : c = c₁
          · simp only [h1, ↓reduceIte]; exact hpwA'
          · simp only [h1, ↓reduceIte]
            by_cases h2 : c = c₂
            · simp only [h2, ↓reduceIte]; exact hpwB'
            · simp only [h2, ↓reduceIte]; exact hval.1 c
        · intro i j hij
          dsimp only [N₁]
          have hdisj_union_other : ∀ k : Fin q, k ≠ c₁ → k ≠ c₂ → Disjoint (A' ∪ B') (N k) := by
            intro k hk1 hk2
            rw [hunAB']
            exact Finset.disjoint_union_left.mpr
              ⟨hval.2.1 c₁ k hk1.symm, hval.2.1 c₂ k hk2.symm⟩
          by_cases hi1 : i = c₁ <;> by_cases hj1 : j = c₁
          · exfalso; exact hij (hi1.trans hj1.symm)
          · simp only [hi1, hj1, ↓reduceIte]
            by_cases hj2 : j = c₂
            · simp only [hj2, ↓reduceIte]; exact hdisjAB'
            · simp only [hj2, ↓reduceIte]
              exact Disjoint.mono subset_union_left (Subset.refl _)
                (hdisj_union_other j hj1 hj2)
          · simp only [hi1, hj1, ↓reduceIte]
            by_cases hi2 : i = c₂
            · simp only [hi2, ↓reduceIte]; exact hdisjAB'.symm
            · simp only [hi2, ↓reduceIte]
              exact (Disjoint.mono subset_union_left (Subset.refl _)
                (hdisj_union_other i hi1 hi2)).symm
          · simp only [hi1, hj1, ↓reduceIte]
            by_cases hi2 : i = c₂ <;> by_cases hj2 : j = c₂
            · exfalso; exact hij (hi2.trans hj2.symm)
            · simp only [hi2, hj2, ↓reduceIte]
              exact Disjoint.mono subset_union_right (Subset.refl _)
                (hdisj_union_other j hj1 hj2)
            · simp only [hi2, hj2, ↓reduceIte]
              exact (Disjoint.mono subset_union_right (Subset.refl _)
                (hdisj_union_other i hi1 hi2)).symm
            · simp only [hi2, hj2, ↓reduceIte]
              exact hval.2.1 i j hij
        · rw [← hval.2.2]
          ext e
          simp only [N₁, mem_biUnion, mem_univ, true_and]
          constructor
          · rintro ⟨c, hec⟩
            by_cases h1 : c = c₁
            · simp only [h1, ↓reduceIte] at hec
              have : e ∈ N c₁ ∪ N c₂ := hunAB' ▸ mem_union_left B' hec
              rcases mem_union.mp this with h | h
              · exact ⟨c₁, h⟩
              · exact ⟨c₂, h⟩
            · simp only [h1, ↓reduceIte] at hec
              by_cases h2 : c = c₂
              · simp only [h2, ↓reduceIte] at hec
                have : e ∈ N c₁ ∪ N c₂ := hunAB' ▸ mem_union_right A' hec
                rcases mem_union.mp this with h | h
                · exact ⟨c₁, h⟩
                · exact ⟨c₂, h⟩
              · simp only [h2, ↓reduceIte] at hec
                exact ⟨c, hec⟩
          · rintro ⟨c, hec⟩
            by_cases h1 : c = c₁
            · subst h1
              have : e ∈ A' ∪ B' := hunAB'.symm ▸ mem_union_left (N c₂) hec
              rcases mem_union.mp this with h | h
              · exact ⟨c, by simp [h]⟩
              · exact ⟨c₂, by simp [hc12.symm, h]⟩
            · by_cases h2 : c = c₂
              · subst h2
                have : e ∈ A' ∪ B' := hunAB'.symm ▸ mem_union_right (N c₁) hec
                rcases mem_union.mp this with h | h
                · exact ⟨c₁, by simp [h]⟩
                · exact ⟨c, by simp [hc12.symm, h]⟩
              · exact ⟨c, by simp [h1, h2, hec]⟩
      -- Energy strictly decreases:
      have hE_lt : (∑ c : Fin q, (N₁ c).card ^ 2) < E_sq := by
        let restC := ((univ : Finset (Fin q)).erase c₁).erase c₂
        have split_sum : ∀ f : Fin q → ℕ,
            (∑ c : Fin q, f c) = f c₁ + f c₂ + ∑ c ∈ restC, f c := by
          intro f
          have hc1_mem : c₁ ∈ (univ : Finset (Fin q)) := mem_univ c₁
          have hc2_mem : c₂ ∈ (univ : Finset (Fin q)).erase c₁ :=
            mem_erase.mpr ⟨hc12.symm, mem_univ c₂⟩
          rw [← insert_erase hc1_mem, sum_insert (notMem_erase c₁ univ),
            ← insert_erase hc2_mem, sum_insert (notMem_erase c₂ _)]
          ring
        rw [← hEq, split_sum (fun c => (N₁ c).card ^ 2), split_sum (fun c => (N c).card ^ 2)]
        have hN₁_c1 : N₁ c₁ = A' := by simp [N₁]
        have hN₁_c2 : N₁ c₂ = B' := by simp [N₁, hc12.symm]
        have hrest_eq : ∑ c ∈ restC, (N₁ c).card ^ 2 = ∑ c ∈ restC, (N c).card ^ 2 := by
          refine sum_congr rfl fun c hc => ?_
          have hc2_ne : c ≠ c₂ := (mem_erase.mp hc).1
          have hc1_ne : c ≠ c₁ := (mem_erase.mp (mem_of_mem_erase hc)).1
          simp [N₁, hc1_ne, hc2_ne]
        rw [hN₁_c1, hN₁_c2, hrest_eq, hcardA', hcardB']
        obtain ⟨d, hd⟩ : ∃ d, (N c₁).card = (N c₂).card + d + 2 :=
          ⟨(N c₁).card - (N c₂).card - 2, by omega⟩
        have hsub1 : (N c₁).card - 1 = (N c₂).card + d + 1 := by omega
        have hsq : ((N c₂).card + d + 2) ^ 2 + (N c₂).card ^ 2 =
            ((N c₂).card + d + 1) ^ 2 + ((N c₂).card + 1) ^ 2 + 2 * (d + 1) := by ring
        rw [hsub1, hd, hsq]
        omega
      exact ih _ hE_lt N₁ hval₁ rfl

end KempeBalancing

/-! ### 4. Birkhoff–von Neumann & König's Bipartite Edge-Coloring Theorem -/

section KonigBipartite

/-- Birkhoff–von Neumann theorem for `ℕ`-valued doubly-`k`-regular matrices via Hall's Marriage
Theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`). -/
theorem birkhoff_von_neumann_nat {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (M : α → α → ℕ)
    (hrow : ∀ x, ∑ y, M x y = k)
    (hcol : ∀ y, ∑ x, M x y = k) :
    ∃ f : Fin k → α → α,
      (∀ c, Function.Bijective (f c)) ∧
      (∀ x y, ((univ : Finset (Fin k)).filter (fun c => f c x = y)).card = M x y) := by
  induction k generalizing M with
  | zero =>
    refine ⟨fun c => c.elim0, fun c => c.elim0, fun x y => ?_⟩
    have h0 := hrow x
    have hle : M x y ≤ ∑ y', M x y' := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)
    simp only [univ_eq_empty, filter_empty, card_empty]
    omega
  | succ k ih =>
    let t : α → Finset α := fun x => univ.filter (fun y => 0 < M x y)
    have hHall : ∀ S : Finset α, S.card ≤ (S.biUnion t).card := by
      intro S
      let T := S.biUnion t
      have hrow_S : ∀ x ∈ S, ∑ y ∈ T, M x y = k + 1 := by
        intro x hxS
        rw [← hrow x]
        apply sum_subset (subset_univ T)
        intro y _ hyT
        by_contra hpos
        apply hyT
        exact mem_biUnion.mpr ⟨x, hxS, mem_filter.mpr ⟨mem_univ y, Nat.pos_of_ne_zero hpos⟩⟩
      have hcol_T : ∀ y ∈ T, ∑ x ∈ S, M x y ≤ k + 1 := by
        intro y _
        rw [← hcol y]
        exact sum_le_sum_of_subset (subset_univ S)
      have hmul : S.card * (k + 1) ≤ T.card * (k + 1) := by
        calc S.card * (k + 1)
            = ∑ x ∈ S, (k + 1) := by simp
          _ = ∑ x ∈ S, ∑ y ∈ T, M x y := sum_congr rfl fun x hx => (hrow_S x hx).symm
          _ = ∑ y ∈ T, ∑ x ∈ S, M x y := sum_comm
          _ ≤ ∑ _y ∈ T, (k + 1) := sum_le_sum hcol_T
          _ = T.card * (k + 1) := by simp
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
    have hgbij : Function.Bijective g := Finite.injective_iff_bijective.mp hginj
    have hgpos : ∀ x, 0 < M x (g x) := fun x => (mem_filter.mp (hgmem x)).2
    let M' : α → α → ℕ := fun x y => if y = g x then M x y - 1 else M x y
    have hrow' : ∀ x, ∑ y, M' x y = k := by
      intro x
      have h1 := add_sum_erase univ (M x) (mem_univ (g x))
      have h2 := add_sum_erase univ (M' x) (mem_univ (g x))
      have her_eq : ∑ y ∈ univ.erase (g x), M' x y = ∑ y ∈ univ.erase (g x), M x y := by
        refine sum_congr rfl fun y hy => ?_
        have hne : y ≠ g x := (mem_erase.mp hy).1
        simp [M', hne]
      have hgx : M' x (g x) = M x (g x) - 1 := by simp [M']
      have hpos := hgpos x
      have hx_tot := hrow x
      omega
    have hcol' : ∀ y, ∑ x, M' x y = k := by
      intro y
      obtain ⟨x₀, rfl⟩ := hgbij.surjective y
      have h1 := add_sum_erase univ (fun x => M x (g x₀)) (mem_univ x₀)
      have h2 := add_sum_erase univ (fun x => M' x (g x₀)) (mem_univ x₀)
      have her_eq : ∑ x ∈ univ.erase x₀, M' x (g x₀) = ∑ x ∈ univ.erase x₀, M x (g x₀) := by
        refine sum_congr rfl fun x hx => ?_
        have hne_x : x ≠ x₀ := (mem_erase.mp hx).1
        have hne_g : g x₀ ≠ g x := fun h => hne_x (hginj h.symm)
        simp [M', hne_g]
      have hx₀_val : M' x₀ (g x₀) = M x₀ (g x₀) - 1 := by simp [M']
      have hpos := hgpos x₀
      have hy_tot := hcol (g x₀)
      omega
    obtain ⟨f', hf'bij, hf'cnt⟩ := ih M' hrow' hcol'
    let f : Fin (k + 1) → α → α := Fin.cases (motive := fun _ => α → α) g f'
    refine ⟨f, ?_, ?_⟩
    · intro c
      exact Fin.cases hgbij hf'bij c
    · intro x y
      have huniv_succ : (univ : Finset (Fin (k + 1))) =
          insert 0 ((univ : Finset (Fin k)).map ⟨Fin.succ, Fin.succ_injective k⟩) := by
        ext c
        refine Fin.cases (by simp) (fun i => by simp) c
      rw [huniv_succ, filter_insert]
      have hmap_card :
          (((univ : Finset (Fin k)).map ⟨Fin.succ, Fin.succ_injective k⟩).filter
            (fun c => f c x = y)).card =
          ((univ : Finset (Fin k)).filter (fun i => f' i x = y)).card := by
        rw [filter_map, card_map]
        rfl
      have hnot0 : (0 : Fin (k + 1)) ∉
          ((univ : Finset (Fin k)).map ⟨Fin.succ, Fin.succ_injective k⟩).filter
            (fun c => f c x = y) := by
        simp
      by_cases hy : g x = y
      · subst hy
        have h0_true : f 0 x = g x := rfl
        simp only [h0_true, ↓reduceIte]
        rw [card_insert_of_notMem hnot0, hmap_card, hf'cnt x (g x)]
        simp only [M', ↓reduceIte]
        have := hgpos x
        omega
      · have h0_false : ¬ (f 0 x = y) := hy
        simp only [h0_false, ↓reduceIte]
        rw [hmap_card, hf'cnt x y]
        have hy' : y ≠ g x := fun h => hy h.symm
        simp [M', hy']

/-- **König's Bipartite Edge-Coloring Theorem (`konig_bipartite_edge_coloring`)**: Any simple
bipartite relation `rel : L → R → Bool` of maximum left and right degree `≤ k` (`0 < k`) admits a
proper `k`-edge-coloring `ψ : L → R → Fin k`. -/
theorem konig_bipartite_edge_coloring {L R : Type*}
    [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (rel : L → R → Bool) {k : ℕ} (hk : 0 < k)
    (hdegL : ∀ u : L, (univ.filter (fun v : R => rel u v = true)).card ≤ k)
    (hdegR : ∀ v : R, (univ.filter (fun u : L => rel u v = true)).card ≤ k) :
    ∃ ψ : L → R → Fin k,
      (∀ u : L, ∀ v₁ v₂ : R, v₁ ≠ v₂ → rel u v₁ = true → rel u v₂ = true → ψ u v₁ ≠ ψ u v₂) ∧
      (∀ v : R, ∀ u₁ u₂ : L, u₁ ≠ u₂ → rel u₁ v = true → rel u₂ v = true → ψ u₁ v ≠ ψ u₂ v) := by
  let degL : L → ℕ := fun u => (univ.filter (fun v : R => rel u v = true)).card
  let degR : R → ℕ := fun v => (univ.filter (fun u : L => rel u v = true)).card
  let M : (L ⊕ R) → (L ⊕ R) → ℕ
    | .inl u, .inl u' => if u = u' then k - degL u else 0
    | .inl u, .inr v => if rel u v = true then 1 else 0
    | .inr v, .inl u => if rel u v = true then 1 else 0
    | .inr v, .inr v' => if v = v' then k - degR v else 0
  have hsymM : ∀ x y, M x y = M y x := by
    rintro (u | v) (u' | v')
    · dsimp only [M]; by_cases h : u = u' <;> simp [h, eq_comm]
    · rfl
    · rfl
    · dsimp only [M]; by_cases h : v = v' <;> simp [h, eq_comm]
  have hrowM : ∀ x, ∑ y, M x y = k := by
    rintro (u | v)
    · rw [Fintype.sum_sum_type]
      have h1 : (∑ u' : L, M (.inl u) (.inl u')) = k - degL u := by
        simp [M]
      have h2 : (∑ v : R, M (.inl u) (.inr v)) = degL u := by
        dsimp only [M, degL]
        rw [card_eq_sum_ones, sum_filter]
      have hle : degL u ≤ k := hdegL u
      change (∑ x : L, M (.inl u) (.inl x)) + (∑ x : R, M (.inl u) (.inr x)) = k
      rw [h1, h2]
      omega
    · rw [Fintype.sum_sum_type]
      have h1 : (∑ u : L, M (.inr v) (.inl u)) = degR v := by
        dsimp only [M, degR]
        rw [card_eq_sum_ones, sum_filter]
      have h2 : (∑ v' : R, M (.inr v) (.inr v')) = k - degR v := by
        simp [M]
      have hle : degR v ≤ k := hdegR v
      change (∑ x : L, M (.inr v) (.inl x)) + (∑ x : R, M (.inr v) (.inr x)) = k
      rw [h1, h2]
      omega
  have hcolM : ∀ y, ∑ x, M x y = k := by
    intro y
    calc ∑ x, M x y = ∑ x, M y x := sum_congr rfl fun x _ => hsymM x y
      _ = k := hrowM y
  obtain ⟨f, hfbij, hfcnt⟩ := birkhoff_von_neumann_nat k M hrowM hcolM
  let ψ : L → R → Fin k := fun u v =>
    if h : ∃ c : Fin k, f c (.inl u) = .inr v then Classical.choose h else ⟨0, hk⟩
  have hψ_spec : ∀ u v, rel u v = true → f (ψ u v) (.inl u) = .inr v := by
    intro u v hrel
    have hcnt := hfcnt (.inl u) (.inr v)
    dsimp only [M] at hcnt
    simp only [hrel, ↓reduceIte] at hcnt
    obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < ((univ : Finset (Fin k)).filter
      (fun c => f c (.inl u) = .inr v)).card)
    have hex : ∃ c : Fin k, f c (.inl u) = .inr v := ⟨c, (mem_filter.mp hc).2⟩
    dsimp only [ψ]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  refine ⟨ψ, ?_, ?_⟩
  · intro u v₁ v₂ hv_ne hr1 hr2 heq_c
    have h1 := hψ_spec u v₁ hr1
    have h2 := hψ_spec u v₂ hr2
    rw [heq_c] at h1
    have : (Sum.inr v₁ : L ⊕ R) = Sum.inr v₂ := h1.symm.trans h2
    exact hv_ne (Sum.inr.inj this)
  · intro v u₁ u₂ hu_ne hr1 hr2 heq_c
    have h1 := hψ_spec u₁ v hr1
    have h2 := hψ_spec u₂ v hr2
    rw [heq_c] at h1
    have hinj := (hfbij (ψ u₂ v)).injective (h1.trans h2.symm)
    exact hu_ne (Sum.inl.inj hinj)

end KonigBipartite

/-! ### 5. All-$(n, k)$ Branches and Headline Theorem 2A (`chiPrime_Hnk`) -/

section AllNKBranches

/-- Branch `k = n`: `Hnk n n` has the single hyperedge `univ`, so `χ'(H_{n, n}) = 1`. -/
theorem chiPrime_Hnk_self {n : ℕ} (hn : 2 ≤ n) :
    chiPrime (Hnk n n hn le_rfl) = 1 := by
  have htwo_emp : hnkTwoEdges n n = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    rw [hnkTwoEdges, mem_filter] at hp
    apply hp.2
    intro v _
    simp [blockFinset]
  have hedges : (Hnk n n hn le_rfl).edges = {blockFinset n n} := by
    change insert (blockFinset n n) (hnkTwoEdges n n) = {blockFinset n n}
    rw [htwo_emp]
    rfl
  apply chiPrime_eq_of_upper_and_lower
  · exact edgeColorable_mono (by rw [hedges, card_singleton]) (edgeColorable_card_edges _)
  · rw [Nat.sub_self, edgeColorable_zero_iff, hedges]
    exact singleton_ne_empty _
  · omega

/-- Universal degree lower bound for `k < n`: vertex `n - 1 ∉ blockFinset n k` lies on `n - 1`
pairwise-intersecting 2-edges, forcing `n - 1 ≤ χ'(H_{n, k})`. -/
theorem hnk_pred_le_chiPrime {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    n - 1 ≤ chiPrime (Hnk n k hk (le_of_lt hkn)) := by
  let w : Fin n := ⟨n - 1, by omega⟩
  have hw_not : w ∉ blockFinset n k := by
    simp [blockFinset, w]
    omega
  let Star := ((univ : Finset (Fin n)).erase w).image (fun u => ({u, w} : Finset (Fin n)))
  have hStar_sub : Star ⊆ (Hnk n k hk (le_of_lt hkn)).edges := by
    intro p hp
    rcases mem_image.mp hp with ⟨u, hu, rfl⟩
    have huw : u ≠ w := (mem_erase.mp hu).1
    refine mem_insert_of_mem ?_
    rw [hnkTwoEdges, mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, card_pair huw⟩, fun hsub => hw_not (hsub (by simp))⟩
  have hStar_inter : ∀ e ∈ Star, ∀ f ∈ Star, e ≠ f → (e ∩ f).Nonempty := by
    intro e he f hf _
    rcases mem_image.mp he with ⟨u₁, _, rfl⟩
    rcases mem_image.mp hf with ⟨u₂, _, rfl⟩
    exact ⟨w, mem_inter.mpr ⟨by simp, by simp⟩⟩
  have hStar_card : Star.card = n - 1 := by
    rw [card_image_of_injOn]
    · rw [card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin]
    · intro u₁ hu₁ u₂ _ heq
      have heq' : ({u₁, w} : Finset (Fin n)) = {u₂, w} := heq
      have hu1w : u₁ ≠ w := (mem_erase.mp hu₁).1
      have hu1_in : u₁ ∈ ({u₂, w} : Finset (Fin n)) := by rw [← heq']; simp
      simp only [mem_insert, mem_singleton] at hu1_in
      rcases hu1_in with rfl | rfl
      · rfl
      · exact absurd rfl hu1w
  rw [← hStar_card]
  exact card_le_chiPrime_of_pairwise_intersecting hStar_sub hStar_inter

/-- **KPS Theorem 22 (`not_edgeColorable_hnk_of_odd_sub`)**: When `2 ≤ k < n` and `Odd (n - k)`
(`k ≢ n (mod 2)`), `Hnk n k` is **not** `(n - 1)`-edge-colorable. -/
theorem not_edgeColorable_hnk_of_odd_sub {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (hodd_sub : Odd (n - k)) :
    ¬ EdgeColorable (Hnk n k hk (le_of_lt hkn)) (n - 1) := by
  rintro ⟨c, hc⟩
  let H := Hnk n k hk (le_of_lt hkn)
  let E := blockFinset n k
  have hEH : E ∈ H.edges := mem_insert_self _ _
  let c₀ : Fin (n - 1) := c ⟨E, hEH⟩
  let W := (univ : Finset (Fin n)) \ E
  have hWcard : W.card = n - k := by
    rw [card_univ_sdiff, Fintype.card_fin, card_blockFinset (le_of_lt hkn)]
  -- Color class `c₀` restricted outside `E` partitions `W` into 2-edges!
  let M := (subtypeColorClass H c c₀).erase E
  have hM_pw : (M : Set (Finset (Fin n))).PairwiseDisjoint id :=
    (pairwiseDisjoint_subtypeColorClass hc c₀).subset (erase_subset _ _)
  have hM_two_and_sub : ∀ e ∈ M, e.card = 2 ∧ e ⊆ W := by
    intro e heM
    rcases mem_erase.mp heM with ⟨hneE, heCls⟩
    have heH : e ∈ H.edges := subtypeColorClass_subset H c c₀ heCls
    have heTwo : e ∈ hnkTwoEdges n k := by
      rcases mem_insert.mp heH with rfl | hp
      · exact absurd rfl hneE
      · exact hp
    have hc2 : e.card = 2 := (mem_powersetCard.mp (mem_filter.mp heTwo).1).2
    have hdisjE : Disjoint e E :=
      (pairwiseDisjoint_subtypeColorClass hc c₀) heCls
        ((mem_subtypeColorClass_iff H c c₀).mpr ⟨hEH, rfl⟩) hneE
    refine ⟨hc2, fun x hxe => mem_sdiff.mpr ⟨mem_univ x, disjoint_left.mp hdisjE hxe⟩⟩
  -- Every `w ∈ W` has `n - 1` incident 2-edges in `H`, so `c` is surjective at `w` and hits `c₀`:
  have hW_cov : W ⊆ M.biUnion id := by
    intro w hwW
    have hw_not_E : w ∉ E := (mem_sdiff.mp hwW).2
    let Star_w := ((univ : Finset (Fin n)).erase w).attach.image
      (fun u => (⟨{u.1, w}, by
        refine mem_insert_of_mem ?_
        rw [hnkTwoEdges, mem_filter, mem_powersetCard]
        exact ⟨⟨subset_univ _, card_pair (mem_erase.mp u.2).1⟩,
          fun hsub => hw_not_E (hsub (by simp))⟩⟩ : H.edges))
    have hStar_card : Star_w.card = n - 1 := by
      rw [card_image_of_injOn]
      · rw [card_attach, card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin]
      · intro u₁ _ u₂ _ heq
        have hset : ({u₁.1, w} : Finset (Fin n)) = {u₂.1, w} := congrArg Subtype.val heq
        have hu1w : u₁.1 ≠ w := (mem_erase.mp u₁.2).1
        have hu1_in : u₁.1 ∈ ({u₂.1, w} : Finset (Fin n)) := by rw [← hset]; simp
        simp only [mem_insert, mem_singleton] at hu1_in
        rcases hu1_in with h12 | hu1_eq_w
        · exact Subtype.ext h12
        · exact absurd hu1_eq_w hu1w
    have hinj_c : Set.InjOn c Star_w := by
      intro e₁ he₁ e₂ he₂ hce
      by_contra hne
      rcases mem_image.mp (mem_coe.mp he₁) with ⟨u₁, _, rfl⟩
      rcases mem_image.mp (mem_coe.mp he₂) with ⟨u₂, _, rfl⟩
      have hval_ne : ({u₁.1, w} : Finset (Fin n)) ≠ {u₂.1, w} :=
        fun h => hne (Subtype.ext h)
      exact hc _ _ hval_ne ⟨w, mem_inter.mpr ⟨by simp, by simp⟩⟩ hce
    have himg_eq : Star_w.image c = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ, Fintype.card_fin, card_image_of_injOn hinj_c, hStar_card]
    have hc₀_in : c₀ ∈ Star_w.image c := by rw [himg_eq]; exact mem_univ c₀
    rcases mem_image.mp hc₀_in with ⟨⟨e, heH'⟩, heStar, hce₀⟩
    rcases mem_image.mp heStar with ⟨u, _, he_eq⟩
    have he_val : e = {u.1, w} := (congrArg Subtype.val he_eq).symm
    have hwe : w ∈ e := by rw [he_val]; simp
    have he_ne_E : e ≠ E := fun h0 => hw_not_E (h0 ▸ hwe)
    refine mem_biUnion.mpr ⟨e, ?_, hwe⟩
    exact mem_erase.mpr ⟨he_ne_E, (mem_subtypeColorClass_iff H c c₀).mpr ⟨heH', hce₀⟩⟩
  have hM_sub_W : M.biUnion id ⊆ W := by
    intro x hx
    rcases mem_biUnion.mp hx with ⟨e, heM, hxe⟩
    exact (hM_two_and_sub e heM).2 hxe
  have hbi_eq : M.biUnion id = W := Subset.antisymm hM_sub_W hW_cov
  have heven_W : W.card = 2 * M.card := by
    calc W.card = (M.biUnion id).card := by rw [hbi_eq]
      _ = ∑ e ∈ M, e.card := card_biUnion hM_pw
      _ = ∑ _e ∈ M, 2 := sum_congr rfl fun e he => (hM_two_and_sub e he).1
      _ = M.card * 2 := by simp
      _ = 2 * M.card := Nat.mul_comm _ _
  rw [hWcard] at heven_W
  rcases hodd_sub with ⟨t, ht⟩
  omega

/-- **Unified Constructive `(n - 1)`-Coloring Theorem (`edgeColorable_hnk_pred_of_even_sub`)**:
Covers **both** all even `(n, k)` (`2 ≤ k < n`) **and** the entire odd regime
`3 ≤ k < n ≤ k^2 - 2k + 2` via 1-factorization + Kempe balancing + König bipartite coloring! -/
theorem edgeColorable_hnk_pred_of_even_sub {n k : ℕ} (hn3 : 3 ≤ n) (hk : 2 ≤ k) (hkn : k < n)
    (heven_sub : Even (n - k)) (hregime : Even k ∨ n ≤ k * (k - 2) + 2) :
    EdgeColorable (Hnk n k hk (le_of_lt hkn)) (n - 1) := by
  classical
  let H := Hnk n k hk (le_of_lt hkn)
  let E := blockFinset n k
  let W := (univ : Finset (Fin n)) \ E
  let r := n - k
  have hEcard : E.card = k := card_blockFinset (le_of_lt hkn)
  have hWcard : W.card = r := by
    rw [card_univ_sdiff, Fintype.card_fin, hEcard]
  have hr2 : 2 ≤ r := by
    rcases heven_sub with ⟨t, ht⟩
    omega
  have hevenW : Even W.card := hWcard ▸ heven_sub
  -- Step 1: 1-factorize `K_r` on `W` into `r - 1` perfect matchings `F`:
  obtain ⟨F, hF_sub, hF_pw, hF_bi, hF_card, hF_disj, hF_all⟩ :=
    exists_perfect_matching_factorization W (by omega) hevenW
  let i₀ : Fin (W.card - 1) := ⟨0, by omega⟩
  let M₀ := F i₀
  let H₀ := W.powersetCard 2 \ M₀
  let q := n - 2
  have hq_eq : q = r + k - 2 := by omega
  have hq_pos : 0 < q := by omega
  have hr_sub_le_q : W.card - 2 ≤ q := by omega
  -- Pad the remaining `r - 2` perfect matchings `F (succ j)` with `∅` across `Fin q`:
  let N₀ : Fin q → Finset (Finset (Fin n)) := fun c =>
    if hc : c.1 < W.card - 2 then
      F ⟨c.1 + 1, by omega⟩
    else ∅
  have hN₀_pw : ∀ c, (N₀ c : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro c; dsimp only [N₀]; split_ifs with hc
    · exact hF_pw _
    · simp
  have hN₀_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N₀ c₁) (N₀ c₂) := by
    intro c₁ c₂ hne; dsimp only [N₀]
    split_ifs with h1 h2
    · apply hF_disj
      intro heq
      have : c₁.1 + 1 = c₂.1 + 1 := congrArg Fin.val heq
      exact hne (Fin.ext (by omega))
    · simp
    · simp
    · simp
  have hN₀_bi : univ.biUnion N₀ = H₀ := by
    ext p
    simp only [H₀, N₀, mem_biUnion, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨c, hp⟩
      split_ifs at hp with hc
      · refine ⟨hF_sub _ hp, fun hp0 => ?_⟩
        have hne_i : (⟨c.1 + 1, by omega⟩ : Fin (W.card - 1)) ≠ i₀ := by
          intro h0; have := congrArg Fin.val h0; simp [i₀] at this
        exact disjoint_left.mp (hF_disj _ i₀ hne_i) hp hp0
      · exact (notMem_empty p hp).elim
    · rintro ⟨hpW, hp_not0⟩
      rw [← hF_all, mem_biUnion] at hpW
      rcases hpW with ⟨j, _, hpj⟩
      have hj_pos : 0 < j.1 := by
        by_contra hj0
        have hjeq : j = i₀ := Fin.ext (by dsimp [i₀]; omega)
        rw [hjeq] at hpj
        exact hp_not0 hpj
      let c : Fin q := ⟨j.1 - 1, by omega⟩
      refine ⟨c, ?_⟩
      have hc_lt : c.1 < W.card - 2 := by dsimp [c]; omega
      simp only [hc_lt, ↓reduceDIte]
      have hidx : (⟨c.1 + 1, by omega⟩ : Fin (W.card - 1)) = j := Fin.ext (by dsimp [c]; omega)
      rwa [hidx]
  -- Step 2: Kempe-balance `N₀` into an equitable `q`-matching partition `N` of `H₀`:
  obtain ⟨N, hN_sub, hN_pw, hN_disj, hN_bi, _, hN_floor⟩ :=
    exists_equitable_matching_partition W (sdiff_subset (t := M₀)) hq_pos N₀ hN₀_pw hN₀_disj hN₀_bi
  -- Compute `H₀.card = r * (r - 2) / 2` and verify `r - 2 * (N c).card ≤ k` for every `c : Fin q`:
  have hH₀_card : H₀.card = r * (r - 2) / 2 := by
    have hM₀_sub : M₀ ⊆ W.powersetCard 2 := hF_sub i₀
    have hsplit : (W.powersetCard 2 \ M₀).card + M₀.card = (W.powersetCard 2).card :=
      card_sdiff_add_card_eq_card hM₀_sub
    have hW2_bonus : 2 * (W.powersetCard 2).card = r * (r - 2) + r := by
      rw [card_powersetCard, hWcard]
      exact two_mul_choose_two_eq_bonus_add hr2
    rcases heven_sub with ⟨t, ht⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hr_eq : r = 2 * s + 2 := by dsimp [r]; omega
    have hM₀_c : M₀.card = s + 1 := by rw [hF_card i₀, hWcard, hr_eq]; omega
    have hr_sub : r - 2 = 2 * s := by omega
    let S0 := 2 * s * (s + 1)
    have hr_rhs : r * (r - 2) / 2 = S0 := by
      rw [hr_sub, hr_eq]
      have hring : (2 * s + 2) * (2 * s) = 2 * S0 := by dsimp [S0]; ring
      rw [hring, Nat.mul_div_right _ (by omega : 0 < 2)]
    have h2_H₀ : 2 * (W.powersetCard 2 \ M₀).card = 2 * S0 := by
      have hring : (2 * s + 2) * (2 * s) + (2 * s + 2) = 2 * S0 + 2 * (s + 1) := by
        dsimp [S0]; ring
      rw [hr_sub, hr_eq, hring] at hW2_bonus
      omega
    change (W.powersetCard 2 \ M₀).card = r * (r - 2) / 2
    omega
  have hmiss_le_k : ∀ c : Fin q, r ≤ 2 * (N c).card + k := by
    intro c
    have hfl := hN_floor c
    rw [hH₀_card] at hfl
    by_cases hrk : r ≤ k
    · omega
    · by_cases heven_k : Even k
      · rcases heven_k with ⟨mk, rfl⟩
        rcases heven_sub with ⟨mr, hmr⟩
        obtain ⟨sk, rfl⟩ : ∃ sk, mk = sk + 1 := ⟨mk - 1, by omega⟩
        have hsk_lt : sk + 1 < mr := by omega
        let d := mr - (sk + 1)
        have hmr_eq : mr = sk + 1 + d := by omega
        have hr_eq : r = 2 * sk + 2 * d + 2 := by dsimp [r]; omega
        have hr_sub : r - 2 = 2 * sk + 2 * d := by omega
        have hH_val : r * (r - 2) / 2 = 2 * (sk + d) * (sk + d + 1) := by
          rw [hr_sub, hr_eq]
          have hring : (2 * sk + 2 * d + 2) * (2 * sk + 2 * d) =
              2 * (2 * (sk + d) * (sk + d + 1)) := by ring
          rw [hring, Nat.mul_div_right _ (by omega : 0 < 2)]
        have hq_val : q = 4 * sk + 2 * d + 2 := by omega
        have hident : d * (4 * sk + 2 * d + 2) + 2 * sk * (sk + 1) =
            2 * (sk + d) * (sk + d + 1) := by ring
        have hmul_d : d * q ≤ r * (r - 2) / 2 := by
          rw [hq_val, hH_val, ← hident]
          exact Nat.le_add_right _ _
        have hd_le : d ≤ r * (r - 2) / 2 / q :=
          (Nat.le_div_iff_mul_le hq_pos).mpr hmul_d
        have hd_N : d ≤ (N c).card := le_trans hd_le hfl
        omega
      · have hquad_n : n ≤ k * (k - 2) + 2 := by
          rcases hregime with hk_ev | hq_n
          · exact absurd hk_ev heven_k
          · exact hq_n
        have hodd_k : Odd k := Nat.not_even_iff_odd.mp heven_k
        rcases hodd_k with ⟨mk, rfl⟩
        rcases heven_sub with ⟨mr, hmr⟩
        obtain ⟨sk, rfl⟩ : ∃ sk, mk = sk + 1 := ⟨mk - 1, by omega⟩
        have hr_gt : 2 * sk + 3 < r := by omega
        have hmr_ge : sk + 2 ≤ mr := by dsimp [r] at hr_gt; omega
        let d := mr - (sk + 2)
        have hr_eq : r = 2 * sk + 2 * d + 4 := by dsimp [r, d] at *; omega
        have hr_sub : r - 2 = 2 * sk + 2 * d + 2 := by omega
        have hk_sub : 2 * (sk + 1) + 1 - 2 = 2 * sk + 1 := by omega
        have hn_eq : n = 4 * sk + 2 * d + 7 := by dsimp [r] at hr_eq; omega
        let K := sk * (sk + 1)
        have hd_bound : d + 1 ≤ 2 * K := by
          rw [hn_eq, hk_sub] at hquad_n
          have hring : (2 * (sk + 1) + 1) * (2 * sk + 1) + 2 =
              4 * K + 4 * sk + 5 := by dsimp [K]; ring
          rw [hring] at hquad_n
          omega
        let R0 := 2 * (sk + d + 2) * (sk + d + 1)
        have hH_val : r * (r - 2) / 2 = R0 := by
          rw [hr_sub, hr_eq]
          have hring : (2 * sk + 2 * d + 4) * (2 * sk + 2 * d + 2) = 2 * R0 := by
            dsimp [R0]; ring
          rw [hring, Nat.mul_div_right _ (by omega : 0 < 2)]
        have hq_val : q = 4 * sk + 2 * d + 5 := by omega
        let LHS := (d + 1) * (4 * sk + 2 * d + 5)
        have hident : LHS + 2 * K = R0 + (d + 1) := by dsimp [LHS, K, R0]; ring
        have hmul_t : (d + 1) * q ≤ r * (r - 2) / 2 := by
          rw [hq_val, hH_val]
          change LHS ≤ R0
          omega
        have ht_le : d + 1 ≤ r * (r - 2) / 2 / q :=
          (Nat.le_div_iff_mul_le hq_pos).mpr hmul_t
        have ht_N : d + 1 ≤ (N c).card := le_trans ht_le hfl
        omega
  -- Step 3: Missing-color bipartite graph between `W` and `Fin q` has max degree `k`:
  let missing : W → Fin q → Bool := fun w c => decide (w.1 ∉ (N c).biUnion id)
  -- Each `w ∈ W` appears in `r - 2` edges of `H₀` (`r - 1` in `K_W` minus `1` in `M₀`), in distinct
  -- colors of `N`, so `w` misses exactly `q - (r - 2) = k` colors!
  have hdeg_W : ∀ w : W, (univ.filter (fun c : Fin q => missing w c = true)).card = k := by
    intro w
    let seen := (univ : Finset (Fin q)).filter (fun c => w.1 ∈ (N c).biUnion id)
    have hcomp : (univ : Finset (Fin q)).filter (fun c => missing w c = true) = univ \ seen := by
      ext c; simp [missing, seen]
    -- Bijection between `seen` and `{e ∈ H₀ | w.1 ∈ e}`:
    let H₀_w := H₀.filter (fun e => w.1 ∈ e)
    have hseen_card : seen.card = H₀_w.card := by
      symm
      apply card_bij (fun e he =>
        let heH₀ : e ∈ univ.biUnion N := by rw [hN_bi]; exact (mem_filter.mp he).1
        Classical.choose (mem_biUnion.mp heH₀))
      · intro e he
        have he_f := mem_filter.mp he
        have he_bi : e ∈ univ.biUnion N := by rw [hN_bi]; exact he_f.1
        have hspec := Classical.choose_spec (mem_biUnion.mp he_bi)
        exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨e, hspec.2, he_f.2⟩⟩
      · intro e₁ he₁ e₂ he₂ hc_eq
        have he1_f := mem_filter.mp he₁
        have he2_f := mem_filter.mp he₂
        have he1_bi : e₁ ∈ univ.biUnion N := by rw [hN_bi]; exact he1_f.1
        have he2_bi : e₂ ∈ univ.biUnion N := by rw [hN_bi]; exact he2_f.1
        have hs1 := Classical.choose_spec (mem_biUnion.mp he1_bi)
        have hs2 := Classical.choose_spec (mem_biUnion.mp he2_bi)
        set c := Classical.choose (mem_biUnion.mp he1_bi)
        have he2_in_c : e₂ ∈ N c := hc_eq ▸ hs2.2
        by_contra hne_e
        exact disjoint_left.mp (hN_pw c hs1.2 he2_in_c hne_e) he1_f.2 he2_f.2
      · intro c hc
        rw [mem_filter] at hc
        rcases mem_biUnion.mp hc.2 with ⟨e, heNc, hwe⟩
        have heH₀ : e ∈ H₀ := hN_sub c heNc
        refine ⟨e, mem_filter.mpr ⟨heH₀, hwe⟩, ?_⟩
        have he_bi : e ∈ univ.biUnion N := by rw [hN_bi]; exact heH₀
        have hs := Classical.choose_spec (mem_biUnion.mp he_bi)
        by_contra hc_ne
        exact disjoint_left.mp (hN_disj _ c hc_ne) hs.2 heNc
    -- Count `H₀_w`: `{e ∈ W.powersetCard 2 | w.1 ∈ e}` has size `r - 1`, minus `{e ∈ M₀ | w.1 ∈ e}` of size `1`:
    have hKW_w : ((W.powersetCard 2).filter (fun e => w.1 ∈ e)).card = r - 1 := by
      rw [← hWcard, ← card_erase_of_mem w.2]
      symm
      apply card_bij (fun u _ => ({u, w.1} : Finset (Fin n)))
      · intro u hu
        rcases mem_erase.mp hu with ⟨huw, huW⟩
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair huw⟩, by simp⟩
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact huW; exact w.2
      · intro u₁ hu₁ u₂ _ heq
        have hu1w : u₁ ≠ w.1 := (mem_erase.mp hu₁).1
        have hin : u₁ ∈ ({u₂, w.1} : Finset (Fin n)) := heq ▸ mem_insert_self u₁ _
        simp only [mem_insert, mem_singleton] at hin
        rcases hin with rfl | rfl; rfl; exact absurd rfl hu1w
      · intro e he
        rcases mem_filter.mp he with ⟨heP, hwe⟩
        rw [mem_powersetCard] at heP
        rcases card_eq_two.mp heP.2 with ⟨a, b, hab, rfl⟩
        simp only [mem_insert, mem_singleton] at hwe
        rcases hwe with rfl | rfl
        · exact ⟨b, mem_erase.mpr ⟨hab.symm, heP.1 (by simp)⟩, pair_comm b w.1⟩
        · exact ⟨a, mem_erase.mpr ⟨hab, heP.1 (by simp)⟩, rfl⟩
    have hM₀_w : (M₀.filter (fun e => w.1 ∈ e)).card = 1 := by
      have hw_in_M₀ : w.1 ∈ M₀.biUnion id := by rw [hF_bi i₀]; exact w.2
      rcases mem_biUnion.mp hw_in_M₀ with ⟨e₀, he₀M₀, hwe₀⟩
      rw [card_eq_one]
      refine ⟨e₀, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨he₀M₀, hwe₀⟩, ?_⟩⟩
      intro e₁ he₁
      rw [mem_filter] at he₁
      by_contra hne10
      exact disjoint_left.mp (hF_pw i₀ he₁.1 he₀M₀ hne10) he₁.2 hwe₀
    have hH₀_w_eq : H₀_w = ((W.powersetCard 2).filter (fun e => w.1 ∈ e)) \
        (M₀.filter (fun e => w.1 ∈ e)) := by
      ext e
      simp only [H₀_w, H₀, mem_filter, mem_sdiff]
      tauto
    have hM₀_w_sub : M₀.filter (fun e => w.1 ∈ e) ⊆ (W.powersetCard 2).filter (fun e => w.1 ∈ e) :=
      filter_subset_filter _ (hF_sub i₀)
    have hH₀_w_card : H₀_w.card = r - 2 := by
      have hsp := card_sdiff_add_card_eq_card hM₀_w_sub
      rw [← hH₀_w_eq, hKW_w, hM₀_w] at hsp
      omega
    have hsp_seen := card_sdiff_add_card_eq_card (subset_univ seen)
    rw [hcomp]
    rw [card_univ, Fintype.card_fin, hseen_card, hH₀_w_card] at hsp_seen
    omega
  -- Each color `c : Fin q` misses `r - 2 * (N c).card ≤ k` vertices of `W`:
  have hdeg_C : ∀ c : Fin q, (univ.filter (fun w : W => missing w c = true)).card ≤ k := by
    intro c
    let satW := W.filter (fun v => v ∈ (N c).biUnion id)
    have hsat_eq : satW = (N c).biUnion id := by
      ext v
      simp only [satW, mem_filter, mem_biUnion, id_eq]
      constructor
      · exact fun h => h.2
      · rintro ⟨e, heNc, hve⟩
        exact ⟨(mem_powersetCard.mp (sdiff_subset (hN_sub c heNc))).1 hve, e, heNc, hve⟩
    have hsat_card : satW.card = 2 * (N c).card := by
      rw [hsat_eq, card_biUnion (hN_pw c)]
      calc ∑ e ∈ N c, e.card
          = ∑ _e ∈ N c, 2 := sum_congr rfl fun e he =>
              (mem_powersetCard.mp (sdiff_subset (hN_sub c he))).2
        _ = (N c).card * 2 := by simp
        _ = 2 * (N c).card := Nat.mul_comm _ _
    have hmiss_card : (univ.filter (fun w : W => missing w c = true)).card = (W \ satW).card := by
      apply card_bij (fun w _ => w.1)
      · intro w hw
        rw [mem_filter] at hw
        exact mem_sdiff.mpr ⟨w.2, fun hsat => (of_decide_eq_true hw.2) (mem_filter.mp hsat).2⟩
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro v hv
        rw [mem_sdiff] at hv
        refine ⟨⟨v, hv.1⟩, mem_filter.mpr ⟨mem_univ _, decide_eq_true fun hbi => ?_⟩, rfl⟩
        exact hv.2 (mem_filter.mpr ⟨hv.1, hbi⟩)
    have hsub_sat : satW ⊆ W := filter_subset _ W
    have hsp : (W \ satW).card + satW.card = W.card := card_sdiff_add_card_eq_card hsub_sat
    have hbound := hmiss_le_k c
    rw [hmiss_card]
    rw [hsat_card, hWcard] at hsp
    omega
  -- Apply König's bipartite edge-coloring theorem (`Fin k ≃ E`):
  obtain ⟨ψ, hψ_row, hψ_col⟩ := konig_bipartite_edge_coloring missing (by omega : 0 < k)
    (fun w => le_of_eq (hdeg_W w)) hdeg_C
  let eE : E ≃ Fin k := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hEcard, Fintype.card_fin])
  -- For each `w : W`, `c ↦ ψ w c` is injective on the `k` missing colors at `w`, hence surjective onto `Fin k`!
  have hsurj_w : ∀ (w : W) (u : E),
      ∃ c : Fin q, missing w c = true ∧ ψ w c = eE u := by
    intro w u
    let Mw := (univ : Finset (Fin q)).filter (fun c => missing w c = true)
    have hinj : Set.InjOn (ψ w) Mw := by
      intro c₁ hc₁ c₂ hc₂ heq
      by_contra hne
      exact hψ_row w c₁ c₂ hne (mem_filter.mp (mem_coe.mp hc₁)).2
        (mem_filter.mp (mem_coe.mp hc₂)).2 heq
    have himg_eq : Mw.image (ψ w) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ, Fintype.card_fin, card_image_of_injOn hinj, hdeg_W w]
    have hin : eE u ∈ Mw.image (ψ w) := by rw [himg_eq]; exact mem_univ _
    rcases mem_image.mp hin with ⟨c, hcMw, hψc⟩
    exact ⟨c, (mem_filter.mp hcMw).2, hψc⟩
  -- Assemble the global `(n - 1)`-coloring `col : Finset (Fin n) → Fin (n - 1)`:
  -- Color `0` gets `E` and `M₀`; colors `1 + c` (`c : Fin q`) get `N c` and cross-edges `{u, w}`!
  let col : Finset (Fin n) → Fin (n - 1) := fun e =>
    if e = E ∨ e ∈ M₀ then ⟨0, by omega⟩
    else if hH₀ : e ∈ H₀ then
      let he_bi : e ∈ univ.biUnion N := by rw [hN_bi]; exact hH₀
      let c := Classical.choose (mem_biUnion.mp he_bi)
      ⟨c.1 + 1, by omega⟩
    else if hcross : (e ∩ E).card = 1 ∧ (e ∩ W).card = 1 then
      let u₀ := Classical.choose (card_eq_one.mp hcross.1)
      let u : E := ⟨u₀, by
        have h : e ∩ E = {u₀} := Classical.choose_spec (card_eq_one.mp hcross.1)
        have hu₀_in : u₀ ∈ e ∩ E := by rw [h]; exact mem_singleton_self u₀
        exact (mem_inter.mp hu₀_in).2⟩
      let w₀ := Classical.choose (card_eq_one.mp hcross.2)
      let w : W := ⟨w₀, by
        have h : e ∩ W = {w₀} := Classical.choose_spec (card_eq_one.mp hcross.2)
        have hw₀_in : w₀ ∈ e ∩ W := by rw [h]; exact mem_singleton_self w₀
        exact (mem_inter.mp hw₀_in).2⟩
      let c := Classical.choose (hsurj_w w u)
      ⟨c.1 + 1, by omega⟩
    else ⟨0, by omega⟩
  -- Verify `IsEdgeColoring H (n - 1) col`:
  apply IsEdgeColoring.edgeColorable (c := col)
  -- Helper classifying every `e ∈ H.edges`:
  have classify_edge : ∀ e ∈ H.edges,
      (e = E ∧ col e = ⟨0, by omega⟩) ∨
      (e ∈ M₀ ∧ e ⊆ W ∧ col e = ⟨0, by omega⟩) ∨
      (∃ c : Fin q, e ∈ N c ∧ e ⊆ W ∧ col e = ⟨c.1 + 1, by omega⟩) ∨
      (∃ (u : E) (w : W) (c : Fin q), e = {u.1, w.1} ∧ missing w c = true ∧
        ψ w c = eE u ∧ col e = ⟨c.1 + 1, by omega⟩) := by
    intro e he
    rcases mem_insert.mp he with rfl | hp
    · left; refine ⟨rfl, ?_⟩; dsimp only [col, E]; simp
    · rw [hnkTwoEdges, mem_filter, mem_powersetCard] at hp
      rcases hp with ⟨⟨_, hc2⟩, hnotE⟩
      by_cases heW : e ⊆ W
      · have heKW : e ∈ W.powersetCard 2 := mem_powersetCard.mpr ⟨heW, hc2⟩
        by_cases heM₀ : e ∈ M₀
        · right; left; refine ⟨heM₀, heW, ?_⟩; dsimp only [col]; simp [heM₀]
        · right; right; left
          have heH₀ : e ∈ H₀ := mem_sdiff.mpr ⟨heKW, heM₀⟩
          have he_ne_E : ¬ (e = E ∨ e ∈ M₀) := by
            rintro (rfl | hm)
            · exact hnotE (Subset.refl E)
            · exact heM₀ hm
          let he_bi : e ∈ univ.biUnion N := by rw [hN_bi]; exact heH₀
          let c := Classical.choose (mem_biUnion.mp he_bi)
          have hc_mem : e ∈ N c := (Classical.choose_spec (mem_biUnion.mp he_bi)).2
          refine ⟨c, hc_mem, heW, ?_⟩
          dsimp only [col]
          simp only [he_ne_E, ↓reduceIte, heH₀, ↓reduceDIte]
          rfl
      · -- `e` is not `⊆ E` and not `⊆ W = univ \ E`, so `|e| = 2` meets both `E` and `W` in `1`:
        right; right; right
        rcases card_eq_two.mp hc2 with ⟨a, b, hab, rfl⟩
        have hcross : (({a, b} : Finset (Fin n)) ∩ E).card = 1 ∧
            (({a, b} : Finset (Fin n)) ∩ W).card = 1 := by
          by_cases haE : a ∈ E <;> by_cases hbE : b ∈ E
          · exfalso; apply hnotE
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · have hbW : b ∈ W := mem_sdiff.mpr ⟨mem_univ b, hbE⟩
            have ha_notW : a ∉ W := fun h => (mem_sdiff.mp h).2 haE
            have hiE : ({a, b} : Finset (Fin n)) ∩ E = {a} := by
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hzE⟩; rfl; exact absurd hzE hbE
              · rintro rfl; exact ⟨Or.inl rfl, haE⟩
            have hiW : ({a, b} : Finset (Fin n)) ∩ W = {b} := by
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hzW⟩; exact absurd hzW ha_notW; rfl
              · rintro rfl; exact ⟨Or.inr rfl, hbW⟩
            rw [hiE, hiW, card_singleton, card_singleton]
            exact ⟨rfl, rfl⟩
          · have haW : a ∈ W := mem_sdiff.mpr ⟨mem_univ a, haE⟩
            have hb_notW : b ∉ W := fun h => (mem_sdiff.mp h).2 hbE
            have hiE : ({a, b} : Finset (Fin n)) ∩ E = {b} := by
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hzE⟩; exact absurd hzE haE; rfl
              · rintro rfl; exact ⟨Or.inr rfl, hbE⟩
            have hiW : ({a, b} : Finset (Fin n)) ∩ W = {a} := by
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hzW⟩; rfl; exact absurd hzW hb_notW
              · rintro rfl; exact ⟨Or.inl rfl, haW⟩
            rw [hiE, hiW, card_singleton, card_singleton]
            exact ⟨rfl, rfl⟩
          · exfalso; apply heW
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_sdiff.mpr ⟨mem_univ z, haE⟩
            · exact mem_sdiff.mpr ⟨mem_univ z, hbE⟩
        have hnot0 : ¬ (({a, b} : Finset (Fin n)) = E ∨ ({a, b} : Finset (Fin n)) ∈ M₀) := by
          rintro (heqE | hm0)
          · exact hnotE (heqE ▸ Subset.refl E)
          · exact heW (mem_powersetCard.mp (hF_sub i₀ hm0)).1
        have hnotH₀ : ({a, b} : Finset (Fin n)) ∉ H₀ :=
          fun hh0 => heW (mem_powersetCard.mp (sdiff_subset hh0)).1
        let u₀ := Classical.choose (card_eq_one.mp hcross.1)
        have hu₀_eq : ({a, b} : Finset (Fin n)) ∩ E = {u₀} :=
          Classical.choose_spec (card_eq_one.mp hcross.1)
        have hu₀_mem : u₀ ∈ ({a, b} : Finset (Fin n)) ∩ E := by rw [hu₀_eq]; simp
        let w₀ := Classical.choose (card_eq_one.mp hcross.2)
        have hw₀_eq : ({a, b} : Finset (Fin n)) ∩ W = {w₀} :=
          Classical.choose_spec (card_eq_one.mp hcross.2)
        have hw₀_mem : w₀ ∈ ({a, b} : Finset (Fin n)) ∩ W := by rw [hw₀_eq]; simp
        let u : E := ⟨u₀, (mem_inter.mp hu₀_mem).2⟩
        let w : W := ⟨w₀, (mem_inter.mp hw₀_mem).2⟩
        have huw_ne : u.1 ≠ w.1 := fun h0 =>
          (mem_sdiff.mp w.2).2 (h0 ▸ u.2)
        have he_uw : ({a, b} : Finset (Fin n)) = {u.1, w.1} := by
          symm
          apply eq_of_subset_of_card_le
          · intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (mem_inter.mp hu₀_mem).1
            · exact (mem_inter.mp hw₀_mem).1
          · rw [card_pair hab, card_pair huw_ne]
        let c := Classical.choose (hsurj_w w u)
        have hc_spec := Classical.choose_spec (hsurj_w w u)
        refine ⟨u, w, c, he_uw, hc_spec.1, hc_spec.2, ?_⟩
        dsimp only [col]
        simp only [hnot0, ↓reduceIte, hnotH₀, hcross, and_self, ↓reduceDIte]
        rfl
  -- Now verify `col e ≠ col f` for any intersecting `e ≠ f` in `H.edges`:
  intro e he f hf hne ⟨v, hv⟩ hcol_eq
  rw [mem_inter] at hv
  have hdisj_EW : Disjoint E W := disjoint_sdiff_self_right
  rcases classify_edge e he with ⟨rfl, hce⟩ | ⟨heM₀, heW, hce⟩ |
      ⟨c₁, heN₁, heW, hce⟩ | ⟨u₁, w₁, c₁, rfl, hmiss₁, hψ₁, hce⟩ <;>
  rcases classify_edge f hf with ⟨rfl, hcf⟩ | ⟨hfM₀, hfW, hcf⟩ |
      ⟨c₂, hfN₂, hfW, hcf⟩ | ⟨u₂, w₂, c₂, rfl, hmiss₂, hψ₂, hcf⟩
  · exact hne rfl
  · exact disjoint_left.mp hdisj_EW hv.1 (hfW hv.2)
  · rw [hce, hcf] at hcol_eq; have := congrArg Fin.val hcol_eq; simp at this
  · rw [hce, hcf] at hcol_eq; have := congrArg Fin.val hcol_eq; simp at this
  · exact disjoint_left.mp hdisj_EW hv.2 (heW hv.1)
  · exact disjoint_left.mp (hF_pw i₀ heM₀ hfM₀ hne) hv.1 hv.2
  · rw [hce, hcf] at hcol_eq; have := congrArg Fin.val hcol_eq; simp at this
  · rw [hce, hcf] at hcol_eq; have := congrArg Fin.val hcol_eq; simp at this
  · rw [hce, hcf] at hcol_eq; have := congrArg Fin.val hcol_eq; simp at this
  · rw [hce, hcf] at hcol_eq; have := congrArg Fin.val hcol_eq; simp at this
  · have hc_eq : c₁ = c₂ := by
      rw [hce, hcf] at hcol_eq; simp only [Fin.mk.injEq] at hcol_eq; exact Fin.ext (by omega)
    subst hc_eq
    exact disjoint_left.mp (hN_pw c₁ heN₁ hfN₂ hne) hv.1 hv.2
  · have hc_eq : c₁ = c₂ := by
      rw [hce, hcf] at hcol_eq; simp only [Fin.mk.injEq] at hcol_eq; exact Fin.ext (by omega)
    subst hc_eq
    have hvw₂ : v = w₂.1 := by
      have hvW : v ∈ W := heW hv.1
      simp only [mem_insert, mem_singleton] at hv
      rcases hv.2 with rfl | rfl
      · exact absurd u₂.2 (mem_sdiff.mp hvW).2
      · rfl
    subst hvw₂
    exact (of_decide_eq_true hmiss₂) (mem_biUnion.mpr ⟨e, heN₁, hv.1⟩)
  · rw [hce, hcf] at hcol_eq; have := congrArg Fin.val hcol_eq; simp at this
  · rw [hce, hcf] at hcol_eq; have := congrArg Fin.val hcol_eq; simp at this
  · have hc_eq : c₁ = c₂ := by
      rw [hce, hcf] at hcol_eq; simp only [Fin.mk.injEq] at hcol_eq; exact Fin.ext (by omega)
    subst hc_eq
    have hvw₁ : v = w₁.1 := by
      have hvW : v ∈ W := hfW hv.2
      simp only [mem_insert, mem_singleton] at hv
      rcases hv.1 with rfl | rfl
      · exact absurd u₁.2 (mem_sdiff.mp hvW).2
      · rfl
    subst hvw₁
    exact (of_decide_eq_true hmiss₁) (mem_biUnion.mpr ⟨f, hfN₂, hv.2⟩)
  · -- Both `e = {u₁, w₁}` and `f = {u₂, w₂}` are cross-edges with the same color `c₁ = c₂`:
    have hc_eq : c₁ = c₂ := by
      rw [hce, hcf] at hcol_eq; simp only [Fin.mk.injEq] at hcol_eq; exact Fin.ext (by omega)
    subst hc_eq
    simp only [mem_insert, mem_singleton] at hv
    rcases hv.1 with rfl | rfl <;> rcases hv.2 with h2u | h2w
    · -- Shared endpoint in `E`: `u₁ = u₂`, so `w₁ ≠ w₂`, contradicting `hψ_col`:
      have hu_eq : u₁ = u₂ := Subtype.ext h2u
      subst hu_eq
      have hw_ne : w₁ ≠ w₂ := fun hw => hne (by rw [hw])
      exact hψ_col c₁ w₁ w₂ hw_ne hmiss₁ hmiss₂ (hψ₁.trans hψ₂.symm)
    · exact absurd u₁.2 (h2w ▸ (mem_sdiff.mp w₂.2).2)
    · exact absurd u₂.2 (h2u.symm ▸ (mem_sdiff.mp w₁.2).2)
    · -- Shared endpoint in `W`: `w₁ = w₂`, so `u₁ ≠ u₂`, contradicting `ψ w₁ c₁`:
      have hw_eq : w₁ = w₂ := Subtype.ext h2w
      subst hw_eq
      have hu_eq : u₁ = u₂ := eE.injective (hψ₁.symm.trans hψ₂)
      subst hu_eq
      exact hne rfl

/-- **Universal `n`-Colorability of $\mathcal{H}_{n, k}$ (`edgeColorable_hnk_n`)**: For **every**
`3 ≤ n` and **every** `2 ≤ k ≤ n`, `EdgeColorable (Hnk n k hk hkn) n` (`χ'(H_{n, k}) ≤ n`)! -/
theorem edgeColorable_hnk_n {n k : ℕ} (hn3 : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    EdgeColorable (Hnk n k hk hkn) n := by
  classical
  by_cases hkeq : k = n
  · subst hkeq
    have h1 : EdgeColorable (Hnk k k hk le_rfl) 1 := by
      rw [← chiPrime_le_iff, chiPrime_Hnk_self hk]
    exact edgeColorable_mono (by omega : 1 ≤ k) h1
  · have hklt : k < n := lt_of_le_of_ne hkn hkeq
    rcases Nat.even_or_odd n with heven_n | hodd_n
    · -- Even `n`: `(n - 1)`-color `K_n = Hnk n 2` and give `blockFinset n k` color `n - 1`!
      have heven_sub2 : Even (n - 2) := by
        rcases heven_n with ⟨m, rfl⟩
        exact ⟨m - 1, by omega⟩
      have hKn := edgeColorable_hnk_pred_of_even_sub hn3 (le_rfl : 2 ≤ 2) (by omega : 2 < n)
        heven_sub2 (Or.inl even_two)
      obtain ⟨cK, hcK⟩ := (edgeColorable_iff_exists_isEdgeColoring (by omega : 0 < n - 1)).mp hKn
      have hKn_edges : ∀ p : Finset (Fin n), p.card = 2 → p ∈ (Hnk n 2 le_rfl (by omega)).edges := by
        intro p hp2
        by_cases hsub2 : p ⊆ blockFinset n 2
        · have hb2 : (blockFinset n 2).card = 2 := card_blockFinset (by omega)
          have hp_eq : p = blockFinset n 2 := eq_of_subset_of_card_le hsub2 (by omega)
          rw [hp_eq]
          exact mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          rw [hnkTwoEdges, mem_filter, mem_powersetCard]
          exact ⟨⟨subset_univ p, hp2⟩, hsub2⟩
      let col : Finset (Fin n) → Fin n := fun e =>
        if e = blockFinset n k then ⟨n - 1, by omega⟩
        else Fin.castLE (by omega : n - 1 ≤ n) (cK e)
      apply IsEdgeColoring.edgeColorable (c := col)
      intro e he f hf hne hinter
      dsimp only [col]
      by_cases heB : e = blockFinset n k <;> by_cases hfB : f = blockFinset n k
      · exfalso; exact hne (heB.trans hfB.symm)
      · simp only [heB, hfB, ↓reduceIte]
        intro hval
        have := congrArg Fin.val hval
        have hlt := (cK f).2
        dsimp at this
        omega
      · simp only [heB, hfB, ↓reduceIte]
        intro hval
        have := congrArg Fin.val hval
        have hlt := (cK e).2
        dsimp at this
        omega
      · simp only [heB, hfB, ↓reduceIte]
        have he2 : e.card = 2 := by
          rcases mem_insert.mp he with rfl | hp
          · exact absurd rfl heB
          · exact (mem_powersetCard.mp (mem_filter.mp hp).1).2
        have hf2 : f.card = 2 := by
          rcases mem_insert.mp hf with rfl | hp
          · exact absurd rfl hfB
          · exact (mem_powersetCard.mp (mem_filter.mp hp).1).2
        intro hval
        have hceq : cK e = cK f := Fin.ext (by simpa using congrArg Fin.val hval)
        exact hcK e (hKn_edges e he2) f (hKn_edges f hf2) hne hinter hceq
    · -- Odd `n`: Negation-invariant subset `S ⊆ ZMod n` of size `k` + `(x + y) : ZMod n`!
      have : NeZero n := ⟨by omega⟩
      let m := k / 2
      -- Define negation-invariant `S ⊆ ZMod n`:
      -- If `Even k`: `S = {x : ZMod n | x ≠ 0 ∧ (x.val ≤ m ∨ n - m ≤ x.val)}` (`2 * m = k`)
      -- If `Odd k`:  `S = {x : ZMod n | x.val ≤ m ∨ n - m ≤ x.val}` (`2 * m + 1 = k`)
      let S : Finset (ZMod n) :=
        if k % 2 = 0 then
          univ.filter (fun x : ZMod n => x.val ≠ 0 ∧ (x.val ≤ m ∨ n - m ≤ x.val))
        else
          univ.filter (fun x : ZMod n => x.val ≤ m ∨ n - m ≤ x.val)
      have h2m_lt_n : 2 * m < n := by
        rcases hodd_n with ⟨t, rfl⟩
        dsimp [m]
        omega
      have hS_neg : ∀ x : ZMod n, x ∈ S → -x ∈ S := by
        intro x hx
        by_cases h0 : x = 0
        · subst h0; rwa [neg_zero]
        · have hxval_pos : 0 < x.val := Nat.pos_of_ne_zero fun hv0 =>
            h0 (by rw [← ZMod.natCast_zmod_val x, hv0, Nat.cast_zero])
          have hxval_lt : x.val < n := ZMod.val_lt x
          have hneg_val : (-x).val = n - x.val := by
            simp only [ZMod.neg_val, h0, ↓reduceIte]
          dsimp only [S] at hx ⊢
          split_ifs at hx ⊢ with hkmod
          · rw [mem_filter] at hx ⊢
            refine ⟨mem_univ _, ⟨by omega, ?_⟩⟩
            rcases hx.2.2 with hle | hge
            · right; omega
            · left; omega
          · rw [mem_filter] at hx ⊢
            refine ⟨mem_univ _, ?_⟩
            rcases hx.2 with hle | hge
            · right; omega
            · left; omega
      have hS_card : S.card = k := by
        dsimp only [S]
        split_ifs with hkmod
        · -- `S` corresponds to `{i : Fin n | 1 ≤ i.1 ≤ m ∨ n - m ≤ i.1}` of size `m + m = k`:
          let L1 : Finset (ZMod n) := (Icc 1 m).image (fun i : ℕ => (i : ZMod n))
          let L2 : Finset (ZMod n) := (Icc (n - m) (n - 1)).image (fun i : ℕ => (i : ZMod n))
          have hval_cast : ∀ i : ℕ, i < n → ((i : ZMod n)).val = i :=
            fun i hi => ZMod.val_natCast_of_lt hi
          have hS_eq : univ.filter (fun x : ZMod n => x.val ≠ 0 ∧ (x.val ≤ m ∨ n - m ≤ x.val)) =
              L1 ∪ L2 := by
            ext x
            simp only [mem_filter, mem_univ, true_and, mem_union, L1, L2, mem_image, mem_Icc]
            constructor
            · rintro ⟨hne0, hle | hge⟩
              · left; exact ⟨x.val, ⟨by omega, hle⟩, ZMod.natCast_zmod_val x⟩
              · right; have := ZMod.val_lt x; exact ⟨x.val, ⟨hge, by omega⟩, ZMod.natCast_zmod_val x⟩
            · rintro (⟨i, ⟨hi1, him⟩, rfl⟩ | ⟨i, ⟨hi1, hin1⟩, rfl⟩)
              · rw [hval_cast i (by omega)]; exact ⟨by omega, Or.inl him⟩
              · rw [hval_cast i (by omega)]; exact ⟨by omega, Or.inr hi1⟩
          have hdisj12 : Disjoint L1 L2 := by
            rw [disjoint_left]
            intro x hx1 hx2
            rcases mem_image.mp hx1 with ⟨i, hi, rfl⟩
            rcases mem_image.mp hx2 with ⟨j, hj, heq⟩
            rw [mem_Icc] at hi hj
            have : i = j := by
              have hv := congrArg ZMod.val heq
              rw [hval_cast i (by omega), hval_cast j (by omega)] at hv
              exact hv.symm
            omega
          have hL1 : L1.card = m := by
            rw [card_image_of_injOn]
            · simp
            · intro i hi j hj heq
              rw [mem_coe, mem_Icc] at hi hj
              have hv := congrArg ZMod.val heq
              rwa [hval_cast i (by omega), hval_cast j (by omega)] at hv
          have hL2 : L2.card = m := by
            rw [card_image_of_injOn]
            · simp; omega
            · intro i hi j hj heq
              rw [mem_coe, mem_Icc] at hi hj
              have hv := congrArg ZMod.val heq
              rwa [hval_cast i (by omega), hval_cast j (by omega)] at hv
          rw [hS_eq, card_union_of_disjoint hdisj12, hL1, hL2]
          dsimp [m]; omega
        · -- Odd `k`: `{0..m}` (size `m + 1`) ⊔ `{n - m .. n - 1}` (size `m`), total `2 * m + 1 = k`:
          let L1 : Finset (ZMod n) := (Icc 0 m).image (fun i : ℕ => (i : ZMod n))
          let L2 : Finset (ZMod n) := (Icc (n - m) (n - 1)).image (fun i : ℕ => (i : ZMod n))
          have hval_cast : ∀ i : ℕ, i < n → ((i : ZMod n)).val = i :=
            fun i hi => ZMod.val_natCast_of_lt hi
          have hS_eq : univ.filter (fun x : ZMod n => x.val ≤ m ∨ n - m ≤ x.val) = L1 ∪ L2 := by
            ext x
            simp only [mem_filter, mem_univ, true_and, mem_union, L1, L2, mem_image, mem_Icc]
            constructor
            · rintro (hle | hge)
              · left; exact ⟨x.val, ⟨Nat.zero_le _, hle⟩, ZMod.natCast_zmod_val x⟩
              · right; have := ZMod.val_lt x; exact ⟨x.val, ⟨hge, by omega⟩, ZMod.natCast_zmod_val x⟩
            · rintro (⟨i, ⟨_, him⟩, rfl⟩ | ⟨i, ⟨hi1, _⟩, rfl⟩)
              · rw [hval_cast i (by omega)]; exact Or.inl him
              · rw [hval_cast i (by omega)]; exact Or.inr hi1
          have hdisj12 : Disjoint L1 L2 := by
            rw [disjoint_left]
            intro x hx1 hx2
            rcases mem_image.mp hx1 with ⟨i, hi, rfl⟩
            rcases mem_image.mp hx2 with ⟨j, hj, heq⟩
            rw [mem_Icc] at hi hj
            have : i = j := by
              have hv := congrArg ZMod.val heq
              rw [hval_cast i (by omega), hval_cast j (by omega)] at hv
              exact hv.symm
            omega
          have hL1 : L1.card = m + 1 := by
            rw [card_image_of_injOn]
            · simp
            · intro i hi j hj heq
              rw [mem_coe, mem_Icc] at hi hj
              have hv := congrArg ZMod.val heq
              rwa [hval_cast i (by omega), hval_cast j (by omega)] at hv
          have hL2 : L2.card = m := by
            rw [card_image_of_injOn]
            · simp; omega
            · intro i hi j hj heq
              rw [mem_coe, mem_Icc] at hi hj
              have hv := congrArg ZMod.val heq
              rwa [hval_cast i (by omega), hval_cast j (by omega)] at hv
          rw [hS_eq, card_union_of_disjoint hdisj12, hL1, hL2]
          dsimp [m]; omega
      -- Bijection `σ : Fin n ≃ ZMod n` mapping `blockFinset n k` onto `S`:
      let E := blockFinset n k
      have hE_card : E.card = S.card := by rw [card_blockFinset hkn, hS_card]
      have hEc_card : ((univ : Finset (Fin n)) \ E).card = ((univ : Finset (ZMod n)) \ S).card := by
        rw [card_univ_sdiff, card_univ_sdiff, Fintype.card_fin, ZMod.card, hE_card]
      let eIn : E ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hE_card])
      let eOut : ((univ : Finset (Fin n)) \ E : Finset (Fin n)) ≃
          ((univ : Finset (ZMod n)) \ S : Finset (ZMod n)) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hEc_card])
      let σ : Fin n → ZMod n := fun v =>
        if hv : v ∈ E then (eIn ⟨v, hv⟩).1
        else (eOut ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩).1
      have hσ_mem_iff : ∀ v : Fin n, σ v ∈ S ↔ v ∈ E := by
        intro v; dsimp only [σ]; split_ifs with hv
        · exact ⟨fun _ => hv, fun _ => (eIn ⟨v, hv⟩).2⟩
        · exact ⟨fun hs => False.elim ((mem_sdiff.mp (eOut ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩).2).2 hs),
            fun h => False.elim (hv h)⟩
      have hσ_inj : Function.Injective σ := by
        intro v₁ v₂ heq
        by_cases h1 : v₁ ∈ E <;> by_cases h2 : v₂ ∈ E
        · dsimp only [σ] at heq
          simp only [h1, h2, ↓reduceDIte] at heq
          exact congrArg Subtype.val (eIn.injective (Subtype.ext heq))
        · exfalso
          have hs1 : σ v₁ ∈ S := (hσ_mem_iff v₁).mpr h1
          exact h2 ((hσ_mem_iff v₂).mp (heq ▸ hs1))
        · exfalso
          have hs2 : σ v₂ ∈ S := (hσ_mem_iff v₂).mpr h2
          exact h1 ((hσ_mem_iff v₁).mp (heq.symm ▸ hs2))
        · dsimp only [σ] at heq
          simp only [h1, h2, ↓reduceDIte] at heq
          exact congrArg Subtype.val (eOut.injective (Subtype.ext heq))
      -- Color `E` by `0 : Fin n`, and every 2-edge `p` by `(∑ v ∈ p, σ v).val`:
      let col : Finset (Fin n) → Fin n := fun e =>
        if e = E then ⟨0, by omega⟩
        else ⟨(∑ v ∈ e, σ v).val, ZMod.val_lt _⟩
      apply IsEdgeColoring.edgeColorable (c := col)
      intro e he f hf hne ⟨v, hv⟩ hcol_eq
      rw [mem_inter] at hv
      dsimp only [col] at hcol_eq
      by_cases heE : e = E <;> by_cases hfE : f = E
      · exact hne (heE.trans hfE.symm)
      · subst heE
        simp only [↓reduceIte, hfE] at hcol_eq
        have hfP : f ∈ hnkTwoEdges n k := by
          rcases mem_insert.mp hf with rfl | hp; exact absurd rfl hfE; exact hp
        rcases mem_filter.mp hfP with ⟨hf2, hnot_sub⟩
        rcases card_eq_two.mp (mem_powersetCard.mp hf2).2 with ⟨a, b, hab, rfl⟩
        have hsum_zero : ∑ z ∈ ({a, b} : Finset (Fin n)), σ z = 0 := by
          have hv0 : (∑ z ∈ ({a, b} : Finset (Fin n)), σ z).val = 0 :=
            (congrArg Fin.val hcol_eq).symm
          rw [← ZMod.natCast_zmod_val (∑ z ∈ ({a, b} : Finset (Fin n)), σ z), hv0, Nat.cast_zero]
        rw [sum_pair hab] at hsum_zero
        have hb_neg : σ b = -σ a := eq_neg_of_add_eq_zero_right hsum_zero
        have ha_neg : σ a = -σ b := eq_neg_of_add_eq_zero_left hsum_zero
        simp only [mem_insert, mem_singleton] at hv
        apply hnot_sub
        rcases hv.2 with rfl | rfl
        · have haS : σ v ∈ S := (hσ_mem_iff v).mpr hv.1
          have hbE : b ∈ E := (hσ_mem_iff b).mp (hb_neg ▸ hS_neg (σ v) haS)
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact hv.1; exact hbE
        · have hbS : σ v ∈ S := (hσ_mem_iff v).mpr hv.1
          have haE : a ∈ E := (hσ_mem_iff a).mp (ha_neg ▸ hS_neg (σ v) hbS)
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact haE; exact hv.1
      · subst hfE
        simp only [heE, ↓reduceIte] at hcol_eq
        have heP : e ∈ hnkTwoEdges n k := by
          rcases mem_insert.mp he with rfl | hp; exact absurd rfl heE; exact hp
        rcases mem_filter.mp heP with ⟨he2, hnot_sub⟩
        rcases card_eq_two.mp (mem_powersetCard.mp he2).2 with ⟨a, b, hab, rfl⟩
        have hsum_zero : ∑ z ∈ ({a, b} : Finset (Fin n)), σ z = 0 := by
          have hv0 : (∑ z ∈ ({a, b} : Finset (Fin n)), σ z).val = 0 :=
            congrArg Fin.val hcol_eq
          rw [← ZMod.natCast_zmod_val (∑ z ∈ ({a, b} : Finset (Fin n)), σ z), hv0, Nat.cast_zero]
        rw [sum_pair hab] at hsum_zero
        have hb_neg : σ b = -σ a := eq_neg_of_add_eq_zero_right hsum_zero
        have ha_neg : σ a = -σ b := eq_neg_of_add_eq_zero_left hsum_zero
        simp only [mem_insert, mem_singleton] at hv
        apply hnot_sub
        rcases hv.1 with rfl | rfl
        · have haS : σ v ∈ S := (hσ_mem_iff v).mpr hv.2
          have hbE : b ∈ E := (hσ_mem_iff b).mp (hb_neg ▸ hS_neg (σ v) haS)
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact hv.2; exact hbE
        · have hbS : σ v ∈ S := (hσ_mem_iff v).mpr hv.2
          have haE : a ∈ E := (hσ_mem_iff a).mp (ha_neg ▸ hS_neg (σ v) hbS)
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact haE; exact hv.2
      · -- Two distinct 2-edges sharing `v`:
        simp only [heE, hfE, ↓reduceIte] at hcol_eq
        have hval_eq : (∑ z ∈ e, σ z).val = (∑ z ∈ f, σ z).val := by
          simpa using congrArg Fin.val hcol_eq
        have hsum_eq : ∑ z ∈ e, σ z = ∑ z ∈ f, σ z := by
          rw [← ZMod.natCast_zmod_val (∑ z ∈ e, σ z), ← ZMod.natCast_zmod_val (∑ z ∈ f, σ z),
            hval_eq]
        have he2 : e.card = 2 := by
          rcases mem_insert.mp he with rfl | hp; exact absurd rfl heE
          exact (mem_powersetCard.mp (mem_filter.mp hp).1).2
        have hf2 : f.card = 2 := by
          rcases mem_insert.mp hf with rfl | hp; exact absurd rfl hfE
          exact (mem_powersetCard.mp (mem_filter.mp hp).1).2
        have her_e : (e.erase v).card = 1 := by rw [card_erase_of_mem hv.1, he2]
        have her_f : (f.erase v).card = 1 := by rw [card_erase_of_mem hv.2, hf2]
        rcases card_eq_one.mp her_e with ⟨u₁, hu₁⟩
        rcases card_eq_one.mp her_f with ⟨u₂, hu₂⟩
        have he_pair : e = insert v {u₁} := by rw [← hu₁, insert_erase hv.1]
        have hf_pair : f = insert v {u₂} := by rw [← hu₂, insert_erase hv.2]
        have hvu1 : v ≠ u₁ := fun h0 => (notMem_erase v e) (hu₁ ▸ h0 ▸ mem_singleton_self v)
        have hvu2 : v ≠ u₂ := fun h0 => (notMem_erase v f) (hu₂ ▸ h0 ▸ mem_singleton_self v)
        rw [he_pair, hf_pair, sum_pair hvu1, sum_pair hvu2] at hsum_eq
        have hu_eq : u₁ = u₂ := hσ_inj (add_left_cancel hsum_eq)
        subst hu_eq
        exact hne (he_pair.trans hf_pair.symm)

/-- Lower bound for odd `(n, k)` above the quadratic threshold `n ≥ k * (k - 2) + 3`:
directly follows from Theorem 2B (`odd_block_extremality_bound`). -/
theorem not_edgeColorable_hnk_of_odd_gt_quad {n k : ℕ}
    (hodd_n : Odd n) (hodd_k : Odd k) (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (hgt : k * (k - 2) + 3 ≤ n) :
    ¬ EdgeColorable (Hnk n k (by omega) hkn) (n - 1) := by
  apply odd_block_extremality_bound (Hnk n k (by omega) hkn)
    (hnk_isPairCovering (by omega) hkn) (Fintype.card_fin n) hodd_n (by omega)
  rw [hnk_largeEdges_of_ge_three hk3 hkn, hnk_oddLargeEdges_of_odd hk3 hkn hodd_k,
    sum_singleton, card_singleton, card_blockFinset hkn]
  exact hgt

/-- **Headline Theorem 2A (`chiPrime_Hnk`)**: Complete closed-form chromatic index of
$\mathcal{H}_{n, k}$ for **all** `3 ≤ n` and **all** `2 ≤ k ≤ n`:
- `k = n` $\implies$ `1`
- `k < n` and (`Odd (n - k)` or (`Odd n ∧ Odd k ∧ k * (k - 2) + 3 ≤ n`)) $\implies$ `n`
- Otherwise $\implies$ `n - 1`. -/
theorem chiPrime_Hnk {n k : ℕ} (hn3 : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    chiPrime (Hnk n k hk hkn) =
      if k = n then 1
      else if Odd (n - k) ∨ (Odd n ∧ Odd k ∧ k * (k - 2) + 3 ≤ n) then n
      else n - 1 := by
  split_ifs with hkeq htight
  · subst hkeq
    exact chiPrime_Hnk_self (by omega)
  · have hklt : k < n := lt_of_le_of_ne hkn hkeq
    apply chiPrime_eq_of_upper_and_lower (edgeColorable_hnk_n hn3 hk hkn) ?_ (by omega)
    rcases htight with hodd_sub | ⟨hodd_n, hodd_k, hgt⟩
    · exact not_edgeColorable_hnk_of_odd_sub hk hklt hodd_sub
    · have hk3 : 3 ≤ k := by
        rcases hodd_k with ⟨m, rfl⟩
        omega
      exact not_edgeColorable_hnk_of_odd_gt_quad hodd_n hodd_k hk3 hkn hgt
  · have hklt : k < n := lt_of_le_of_ne hkn hkeq
    have heven_sub : Even (n - k) := Nat.not_odd_iff_even.mp (fun ho => htight (Or.inl ho))
    have hregime : Even k ∨ n ≤ k * (k - 2) + 2 := by
      by_cases hek : Even k
      · exact Or.inl hek
      · right
        have hok : Odd k := Nat.not_even_iff_odd.mp hek
        have hon : Odd n := by
          rcases hok with ⟨mk, rfl⟩
          rcases heven_sub with ⟨mr, hmr⟩
          exact ⟨mk + mr, by omega⟩
        by_contra hgt
        exact htight (Or.inr ⟨hon, hok, by omega⟩)
    have hup := edgeColorable_hnk_pred_of_even_sub hn3 hk hklt heven_sub hregime
    have hlo := hnk_pred_le_chiPrime hk hklt
    have hle := (chiPrime_le_iff _ (n - 1)).mpr hup
    omega

/-! ### 6. Explicit Odd-Gap & Sharp-Transition Instantiations ($k = 5$, $n \in \{11, 13, 15, 17, 19\}$) -/

theorem chiPrime_Hnk_11_5 : chiPrime (Hnk 11 5 (by decide) (by decide)) = 10 := by
  rw [chiPrime_Hnk (by decide) (by decide) (by decide)]
  decide

theorem chiPrime_Hnk_13_5 : chiPrime (Hnk 13 5 (by decide) (by decide)) = 12 := by
  rw [chiPrime_Hnk (by decide) (by decide) (by decide)]
  decide

theorem chiPrime_Hnk_15_5 : chiPrime (Hnk 15 5 (by decide) (by decide)) = 14 := by
  rw [chiPrime_Hnk (by decide) (by decide) (by decide)]
  decide

/-- Sharp top of the $k = 5$ quadratic gap ($k^2 - 2k + 2 = 17$): `χ'(H_{17, 5}) = 16 = n - 1`. -/
theorem chiPrime_Hnk_17_5 : chiPrime (Hnk 17 5 (by decide) (by decide)) = 16 := by
  rw [chiPrime_Hnk (by decide) (by decide) (by decide)]
  decide

/-- First odd `n` past $k^2 - 2k + 2 = 17$ ($n = 19$): `χ'(H_{19, 5}) = 19 = n`. -/
theorem chiPrime_Hnk_19_5 : chiPrime (Hnk 19 5 (by decide) (by decide)) = 19 := by
  rw [chiPrime_Hnk (by decide) (by decide) (by decide)]
  decide

end AllNKBranches

end ErdosFaberLovasz
