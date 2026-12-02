/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosFaberLovasz.ThreeUniform

import Mathlib.Tactic

/-!
# Generalized All-$r$ Minimum-Rank EFL, 3-Uniform Structural Lemmas, and Infinite Families

Pure-kernel Lean 4 formalization extending `Basic`, `MatchingCapacity`, `SingleBlockHnk`,
`MinRankFour`, and `ThreeUniform` across five axes (zero `sorry`, zero `native_decide`):

1. **All-$r$ Minimum-Rank List-EFL & Brooks-Free $n = r^2$ Affine-Plane Resolution**:
   - Proves exact floor-degeneracy List-EFL (`minRankR_listEdgeColorable_of_ne_sq`) for **every**
     `r ≥ 3` and **every** `1 ≤ n ≤ r^2 + r - 2` with `n ≠ r^2`, plus exact sharpness of the
     degeneracy wall at `n = r^2 + r - 1` (`minRankR_backDegree_wall`).
   - Proves the finite-geometry Playfair parallelism theorem (`affinePlane_chiPrime`): every
     `r`-uniform linear space on `r^2` vertices (`r ≥ 2`) has exact chromatic index `r + 1`.
   - Eliminates all `≥ (r + 1)`-edges at `n = r^2` for **every** `r ≥ 3` via a sharp complement
     double-counting inequality (`intersecting_edges_lt_sq_of_gt_rank`), yielding a unified
     **Brooks-free** proof of `EdgeColorable H (r * r)` (`minRankR_colorable_sq`) and hence
     `EdgeColorable H n` (`chiPrime H ≤ n`) for all `r ≥ 3` and all `1 ≤ n ≤ r^2 + r - 2`
     (`minRankR_colorable_le`).
   - Closes `n = 9` (`threeUniform_colorable_9`, `threeUniform_colorable_le_10`,
     `minRankThree_colorable_le_10`, `minRankFive_colorable_le_28`).
2. **3-Uniform Structural Lemmas Beyond `n = 10` (`n ∈ {11, 12, 13, 14}`)**:
   - Pair-packing bound `3 * H.edges.card ≤ n.choose 2` (`threeUniform_card_edges_le`) and
     `STS(13)` characterization (`threeUniform_isPairCovering_iff_card_edges`).
   - Max-Cut Halving Lemma (`exists_bipartition_half_lineDegree`), yielding at `n ≤ 14` a
     bipartition with `Δ ≤ 7` on both sides (`threeUniform_bipartition_deg_le_7_n14`), an
     immediate Brooks-free `16`-coloring (`threeUniform_colorable_16_n14`), and Brooks-free
     `14`-colorability whenever `Δ(L(H)) ≤ 13` (`threeUniform_colorable_14_of_lineDegree_le_13`).
   - **Dirac Critical-Order Lemma** (`no_critical_hypergraph_on_succ`): no `t`-critical linear
     hypergraph (`t ≥ 1`) has `t + 1` edges.
   - Universal all-`n` Fano degree-sum law (`fano_sum_lineDegree_le`), yielding immediate degree
     obstructions at `n = 11` (`≤ 8`), `n = 12` (`≤ 10`), and `n = 14` (`≤ 13` when a pure-`W`
     triple exists, plus `fano_pureW_lineDegree_le_12_n14`).
3. **All-Odd-`k ≥ 3` Phase-Transition & Gap-Width Theorems + `k = 7` Sharp Boundary**:
   - `chiPrime_Hnk_odd_gap_all`, `chiPrime_Hnk_odd_gap_max`, `chiPrime_Hnk_odd_jump_min`,
     `chiPrime_Hnk_odd_boundary_jump_three` (universal `+3` jump across consecutive odd `n`),
     `kps_odd_gap_card` (exact quadratic count `(k - 3) * (k - 1) / 2`), and concrete `k = 7`
     boundary witnesses `chiPrime_Hnk_37_7` (`= 36`) and `chiPrime_Hnk_39_7` (`= 39`).
4. **Exact-Margin Dominance & Arbitrary-Margin Infinite Family**:
   - Exact dominance identity `odd_block_dominates_kps18_by_even_count` (margin = `|E_{≥ 4, even}|`).
   - Explicit infinite family `disjoint4BlocksSpace m n` (`m ≥ 2`, odd `n ∈ [8m + 2, 9m + 1]`)
     where odd-block extremality proves `n ≤ chiPrime` while KPS Theorem 18 fails by unbounded
     margin `m - 1` at `n = 8m + 3` (`disjoint4BlocksSpace_thm2B_vs_kps18`,
     `disjoint4BlocksSpace_arbitrary_margin`).
5. **All-`k ≥ 3` Palette-Disjoint Two-Stage Obstruction**:
   - Proves `K_n \ E(K_k)` is overfull (`kn_minus_kk_overfull`), has exact chromatic index `n`
     (`chiPrime_hnk_twoEdgeShadow_eq_n`), and forces `χ'(E_{≥ 3}) + χ'(G_2) = n + 1 > n`
     (`two_stage_palette_disjoint_obstruction_general`) for **every** `k ≥ 3` and **every** odd
     `n ≥ k * (k - 1) + 2`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace ErdosFaberLovasz

open Finset

/-! ### 1. Generalized All-$r$ Minimum-Rank List-EFL & Brooks-Free $n = r^2$ Affine-Plane Resolution -/

section MinRankR

variable {V : Type*} [DecidableEq V]

/-- Sánchez-Arroyo / Faber sub-square back-degree bound: whenever `1 ≤ n < m^2` (`2 ≤ m`),
`m * ((n - m) / (m - 1)) < n`. -/
theorem minRankR_backDegree_lt_of_lt_sq {n m : ℕ} (hn1 : 1 ≤ n) (hm2 : 2 ≤ m)
    (hlt : n < m * m) :
    m * ((n - m) / (m - 1)) < n := by
  by_cases hmn : m ≤ n
  · set q := (n - m) / (m - 1)
    have hq_mul : q * (m - 1) ≤ n - m := Nat.div_mul_le_self (n - m) (m - 1)
    have hq_lt : q < m := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < m - 1)]
      have hmul : m * (m - 1) + m = m * m := by
        calc m * (m - 1) + m = m * (m - 1) + m * 1 := by ring
          _ = m * ((m - 1) + 1) := (Nat.mul_add m (m - 1) 1).symm
          _ = m * m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      omega
    have hmq : m * q = q * (m - 1) + q := by
      calc m * q = ((m - 1) + 1) * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
        _ = (m - 1) * q + q := by ring
        _ = q * (m - 1) + q := by rw [Nat.mul_comm]
    omega
  · have hzero : n - m = 0 := by omega
    rw [hzero, Nat.zero_div, Nat.mul_zero]
    omega

/-- All-`r` floor-degeneracy window (`r ≥ 3`): for every `1 ≤ n ≤ r^2 + r - 2` with `n ≠ r^2`
and every `m ≥ r`, the greedy backward degree satisfies `m * ((n - m) / (m - 1)) < n`. -/
theorem minRankR_backDegree_lt_of_le_window {r n m : ℕ} (hr3 : 3 ≤ r) (hn1 : 1 ≤ n)
    (hn_hi : n ≤ r * r + r - 2) (hne : n ≠ r * r) (hmr : r ≤ m) :
    m * ((n - m) / (m - 1)) < n := by
  by_cases hlt : n < m * m
  · exact minRankR_backDegree_lt_of_lt_sq hn1 (by omega) hlt
  · have hm_eq_r : m = r := by
      by_contra hne_mr
      have hm_ge : r + 1 ≤ m := by omega
      have hsq : (r + 1) * (r + 1) ≤ m * m := Nat.mul_le_mul hm_ge hm_ge
      have hexp : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
      omega
    subst m
    have hn_gt : r * r < n := by omega
    have hq_le : (n - r) / (r - 1) ≤ r := by
      have hlt_mul : n - r < (r + 1) * (r - 1) := by
        have hident : (r + 1) * (r - 1) + 1 = r * r := by
          calc (r + 1) * (r - 1) + 1 = r * (r - 1) + (r - 1) + 1 := by ring
            _ = r * (r - 1) + ((r - 1) + 1) := by ring
            _ = r * (r - 1) + r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
            _ = r * ((r - 1) + 1) := by ring
            _ = r * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
        have hrr : 9 ≤ r * r := by nlinarith
        omega
      have hdiv_lt : (n - r) / (r - 1) < r + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < r - 1)).mpr hlt_mul
      omega
    have hmul_le : r * ((n - r) / (r - 1)) ≤ r * r := Nat.mul_le_mul_left r hq_le
    omega

/-- Exact sharpness of the floor-degeneracy wall at `n = r^2 + r - 1` (`r ≥ 2`):
`r * ((n - r) / (r - 1)) = r^2 + r = n + 1 > n`. -/
theorem minRankR_backDegree_wall {r : ℕ} (hr2 : 2 ≤ r) :
    r * ((r * r + r - 1 - r) / (r - 1)) = r * r + r := by
  have hsub : r * r + r - 1 - r = (r + 1) * (r - 1) := by
    have hident : (r + 1) * (r - 1) + 1 = r * r := by
      calc (r + 1) * (r - 1) + 1 = r * (r - 1) + ((r - 1) + 1) := by ring
        _ = r * (r - 1) + r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
        _ = r * ((r - 1) + 1) := by ring
        _ = r * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
    omega
  rw [hsub, Nat.mul_div_cancel _ (by omega : 0 < r - 1)]
  ring

/-- **Generalized List-EFL (`minRankR_listEdgeColorable_of_ne_sq`)**: For **every** `r ≥ 3` and
**every** `1 ≤ n ≤ r^2 + r - 2` with `n ≠ r^2`, every linear hypergraph `H` on `n` vertices with
`∀ e ∈ H.edges, r ≤ e.card` satisfies `ListEdgeColorable H n` (`χ'_ℓ(H) ≤ n`). -/
theorem minRankR_listEdgeColorable_of_ne_sq [Fintype V] (H : LinearHypergraph V)
    {r n : ℕ} (hr3 : 3 ≤ r) (hn : Fintype.card V = n) (hn1 : 1 ≤ n)
    (hn_hi : n ≤ r * r + r - 2) (hne : n ≠ r * r)
    (hrank : ∀ e ∈ H.edges, r ≤ e.card) :
    ListEdgeColorable H n := by
  apply listEdgeColorable_of_backward_lt H
  intro e he
  rw [hn]
  exact minRankR_backDegree_lt_of_le_window hr3 hn1 hn_hi hne (hrank e he)

theorem minRankR_degeneracy_colorable_of_ne_sq [Fintype V] (H : LinearHypergraph V)
    {r n : ℕ} (hr3 : 3 ≤ r) (hn : Fintype.card V = n) (hn1 : 1 ≤ n)
    (hn_hi : n ≤ r * r + r - 2) (hne : n ≠ r * r)
    (hrank : ∀ e ∈ H.edges, r ≤ e.card) :
    EdgeColorable H n :=
  (minRankR_listEdgeColorable_of_ne_sq H hr3 hn hn1 hn_hi hne hrank).edgeColorable

/-- For any vertex `v ∈ univ \ e`, the neighbors `f ∈ S` (`S ⊆ H.edges.erase e`, `∀ f ∈ S, r ≤ |f|`)
that intersect `e` and contain `v` map `f \ e \ {v}` pairwise disjointly into `(univ \ e).erase v`
with size `≥ r - 2`, forcing `|N_v| * (r - 2) ≤ |V| - |e| - 1`. -/
theorem intersecting_edges_compl_deg_le [Fintype V] (H : LinearHypergraph V)
    {e : Finset V} (he : e ∈ H.edges) {S : Finset (Finset V)} (hS : S ⊆ H.edges.erase e)
    {r : ℕ} (hr3 : 3 ≤ r) (hrank : ∀ f ∈ S, r ≤ f.card)
    {v : V} (hv : v ∈ (univ : Finset V) \ e) :
    ((S.filter (fun f => (e ∩ f).Nonempty)).filter (fun f => v ∈ f)).card * (r - 2) ≤
      Fintype.card V - e.card - 1 := by
  let Nv := (S.filter (fun f => (e ∩ f).Nonempty)).filter (fun f => v ∈ f)
  have hdisj : (Nv : Set (Finset V)).PairwiseDisjoint (fun f => (f \ e).erase v) := by
    intro f₁ h1 f₂ h2 hne
    rw [mem_coe, mem_filter, mem_filter] at h1 h2
    have h1H := (mem_erase.mp (hS h1.1.1)).2
    have h2H := (mem_erase.mp (hS h2.1.1)).2
    rw [Function.onFun, disjoint_left]
    intro z hz1 hz2
    rw [mem_erase, mem_sdiff] at hz1 hz2
    exact hne (H.unique_edge_of_pair hz1.1.symm h1H h2H h1.2 hz1.2.1 h2.2 hz2.2.1)
  have hsub : Nv.biUnion (fun f => (f \ e).erase v) ⊆ ((univ : Finset V) \ e).erase v := by
    intro z hz
    rcases mem_biUnion.mp hz with ⟨f, _, hzf⟩
    rw [mem_erase, mem_sdiff] at hzf ⊢
    exact ⟨hzf.1, mem_univ z, hzf.2.2⟩
  have hcard_target : (((univ : Finset V) \ e).erase v).card = Fintype.card V - e.card - 1 := by
    rw [card_erase_of_mem hv, card_compl_finset]
  calc Nv.card * (r - 2)
      = ∑ _f ∈ Nv, (r - 2) := by simp
    _ ≤ ∑ f ∈ Nv, ((f \ e).erase v).card := by
      refine sum_le_sum fun f hf => ?_
      rw [mem_filter, mem_filter] at hf
      have hf_er := mem_erase.mp (hS hf.1.1)
      have hlin := H.linear e he f hf_er.2 hf_er.1.symm
      have hfr := hrank f hf.1.1
      have hfe_split : (f \ e).card + (f ∩ e).card = f.card := card_sdiff_add_card_inter f e
      rw [inter_comm] at hfe_split
      have hv_fe : v ∈ f \ e := mem_sdiff.mpr ⟨hf.2, (mem_sdiff.mp hv).2⟩
      rw [card_erase_of_mem hv_fe]
      omega
    _ = (Nv.biUnion (fun f => (f \ e).erase v)).card := (card_biUnion hdisj).symm
    _ ≤ (((univ : Finset V) \ e).erase v).card := card_le_card hsub
    _ = Fintype.card V - e.card - 1 := hcard_target

/-- **All-`r` Large-Edge Elimination at `n = r^2`**: For **every** `r ≥ 3`, on `|V| = r^2`, any
hyperedge `e ∈ H.edges` of size `|e| ≥ r + 1` meets **strictly fewer than `r^2`** hyperedges of
any `S ⊆ H.edges.erase e` whose members have size `≥ r`. -/
theorem intersecting_edges_lt_sq_of_gt_rank [Fintype V] (H : LinearHypergraph V)
    {r : ℕ} (hr3 : 3 ≤ r) (hn : Fintype.card V = r * r)
    {e : Finset V} (he : e ∈ H.edges) (he_gt : r + 1 ≤ e.card)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges.erase e)
    (hrank : ∀ f ∈ S, r ≤ f.card) :
    (S.filter (fun f => (e ∩ f).Nonempty)).card < r * r := by
  by_cases he_eq : e.card = r + 1
  · have hle := intersecting_edges_le H he hS (by omega : 2 ≤ r) hrank
    rw [hn, he_eq] at hle
    have hdiv : (r * r - (r + 1)) / (r - 1) ≤ r - 1 := by
      have hlt_mul : r * r - (r + 1) < r * (r - 1) := by
        have hident : r * (r - 1) + r = r * r := by
          calc r * (r - 1) + r = r * ((r - 1) + 1) := by ring
            _ = r * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
        have hrr_ge : r + 1 ≤ r * r := by nlinarith
        omega
      have hdiv_lt : (r * r - (r + 1)) / (r - 1) < r :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < r - 1)).mpr hlt_mul
      omega
    have hprod : (r + 1) * ((r * r - (r + 1)) / (r - 1)) ≤ (r + 1) * (r - 1) :=
      Nat.mul_le_mul_left (r + 1) hdiv
    have hident2 : (r + 1) * (r - 1) + 1 = r * r := by
      calc (r + 1) * (r - 1) + 1 = r * (r - 1) + ((r - 1) + 1) := by ring
        _ = r * (r - 1) + r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
        _ = r * ((r - 1) + 1) := by ring
        _ = r * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
    omega
  · -- Case `|e| ≥ r + 2`: double-count pairs `(f, v)` with `f ∈ N`, `v ∈ f \ e ⊆ univ \ e`.
    have he_ge : r + 2 ≤ e.card := by omega
    let N := S.filter (fun f => (e ∩ f).Nonempty)
    have hNv_le_r : ∀ v ∈ (univ : Finset V) \ e, (N.filter (fun f => v ∈ f)).card ≤ r := by
      intro v hv
      have hmul := intersecting_edges_compl_deg_le H he hS hr3 hrank hv
      rw [hn] at hmul
      change (N.filter (fun f => v ∈ f)).card * (r - 2) ≤ r * r - e.card - 1 at hmul
      have hident : (r + 1) * (r - 2) + (r + 2) = r * r := by
        calc (r + 1) * (r - 2) + (r + 2)
            = r * (r - 2) + ((r - 2) + 2) + r := by ring
          _ = r * (r - 2) + r + r := by rw [Nat.sub_add_cancel (by omega : 2 ≤ r)]
          _ = r * ((r - 2) + 2) := by ring
          _ = r * r := by rw [Nat.sub_add_cancel (by omega : 2 ≤ r)]
      have hrr_ge : r + 2 ≤ r * r := by nlinarith
      have he_lt : e.card < r * r := by
        have hpos : 0 < ((univ : Finset V) \ e).card := card_pos.mpr ⟨v, hv⟩
        rw [card_compl_finset, hn] at hpos
        omega
      have hlt_prod : (N.filter (fun f => v ∈ f)).card * (r - 2) < (r + 1) * (r - 2) := by
        omega
      have hlt_r1 : (N.filter (fun f => v ∈ f)).card < r + 1 :=
        Nat.lt_of_mul_lt_mul_right hlt_prod
      omega
    have hdouble : ∑ f ∈ N, (f \ e).card = ∑ v ∈ (univ : Finset V) \ e, (N.filter (fun f => v ∈ f)).card := by
      have hf_eq : ∀ f : Finset V, (f \ e).card =
          ∑ v ∈ (univ : Finset V) \ e, if v ∈ f then 1 else 0 := by
        intro f
        have hfilt : ((univ : Finset V) \ e).filter (fun v => v ∈ f) = f \ e := by
          ext v; simp [and_comm]
        rw [← hfilt, card_eq_sum_ones, sum_filter]
      calc ∑ f ∈ N, (f \ e).card
          = ∑ f ∈ N, ∑ v ∈ (univ : Finset V) \ e, if v ∈ f then 1 else 0 :=
            sum_congr rfl fun f _ => hf_eq f
        _ = ∑ v ∈ (univ : Finset V) \ e, ∑ f ∈ N, if v ∈ f then 1 else 0 := sum_comm
        _ = ∑ v ∈ (univ : Finset V) \ e, (N.filter (fun f => v ∈ f)).card := by
            refine sum_congr rfl fun v _ => ?_
            rw [← sum_filter, card_eq_sum_ones]
    have h_lhs : N.card * (r - 1) ≤ ∑ f ∈ N, (f \ e).card := by
      calc N.card * (r - 1) = ∑ _f ∈ N, (r - 1) := by simp
        _ ≤ ∑ f ∈ N, (f \ e).card := by
          refine sum_le_sum fun f hf => ?_
          rw [mem_filter] at hf
          have hf_er := mem_erase.mp (hS hf.1)
          have hlin := H.linear e he f hf_er.2 hf_er.1.symm
          have hfr := hrank f hf.1
          have hsp := card_sdiff_add_card_inter f e
          rw [inter_comm] at hsp
          omega
    have h_rhs : ∑ v ∈ (univ : Finset V) \ e, (N.filter (fun f => v ∈ f)).card ≤
        (r * r - (r + 2)) * r := by
      calc ∑ v ∈ (univ : Finset V) \ e, (N.filter (fun f => v ∈ f)).card
          ≤ ∑ _v ∈ (univ : Finset V) \ e, r := sum_le_sum hNv_le_r
        _ = ((univ : Finset V) \ e).card * r := by simp
        _ = (r * r - e.card) * r := by rw [card_compl_finset, hn]
        _ ≤ (r * r - (r + 2)) * r := Nat.mul_le_mul_right r (Nat.sub_le_sub_left he_ge (r * r))
    have hstrict : (r * r - (r + 2)) * r < r * r * (r - 1) := by
      have hle_rr : r + 2 ≤ r * r := by nlinarith
      have h1 : (r * r - (r + 2)) * r + (r + 2) * r = r * r * r := by
        calc (r * r - (r + 2)) * r + (r + 2) * r
            = ((r * r - (r + 2)) + (r + 2)) * r := (Nat.add_mul _ _ _).symm
          _ = r * r * r := by rw [Nat.sub_add_cancel hle_rr]
      have h2 : r * r * (r - 1) + r * r = r * r * r := by
        calc r * r * (r - 1) + r * r = r * r * ((r - 1) + 1) := by ring
          _ = r * r * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have h3 : r * r < (r + 2) * r := by nlinarith
      omega
    have hmul_lt : N.card * (r - 1) < r * r * (r - 1) := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- In any finite affine plane of order `r ≥ 2` (an `r`-uniform linear space on `r^2` vertices),
every vertex lies on exactly `r + 1` lines. -/
theorem affinePlane_vertex_degree [Fintype V] (H : LinearHypergraph V)
    {r : ℕ} (hr2 : 2 ≤ r) (hn : Fintype.card V = r * r)
    (hcov : H.IsPairCovering) (hreg : ∀ e ∈ H.edges, e.card = r) (v : V) :
    (H.edges.filter (fun e => v ∈ e)).card = r + 1 := by
  let Star := H.edges.filter (fun e => v ∈ e)
  have hdisj : (Star : Set (Finset V)).PairwiseDisjoint (fun e => e.erase v) := by
    intro e₁ h1 e₂ h2 hne
    rw [mem_coe, mem_filter] at h1 h2
    rw [Function.onFun, disjoint_left]
    intro z hz1 hz2
    rw [mem_erase] at hz1 hz2
    exact hne (H.unique_edge_of_pair hz1.1.symm h1.1 h2.1 h1.2 hz1.2 h2.2 hz2.2)
  have hbi : Star.biUnion (fun e => e.erase v) = (univ : Finset V).erase v := by
    apply Subset.antisymm
    · intro z hz
      rcases mem_biUnion.mp hz with ⟨e, _, hze⟩
      exact mem_erase.mpr ⟨(mem_erase.mp hze).1, mem_univ z⟩
    · intro z hz
      rcases mem_erase.mp hz with ⟨hzv, _⟩
      obtain ⟨e, heH, hve, hze⟩ := hcov v z hzv.symm
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heH, hve⟩, mem_erase.mpr ⟨hzv, hze⟩⟩
  have hcard_lhs : (Star.biUnion (fun e => e.erase v)).card = Star.card * (r - 1) := by
    rw [card_biUnion hdisj]
    calc ∑ e ∈ Star, (e.erase v).card
        = ∑ _e ∈ Star, (r - 1) := by
          refine sum_congr rfl fun e he => ?_
          rw [mem_filter] at he
          rw [card_erase_of_mem he.2, hreg e he.1]
      _ = Star.card * (r - 1) := by simp
  have hcard_rhs : ((univ : Finset V).erase v).card = (r + 1) * (r - 1) := by
    rw [card_erase_of_mem (mem_univ v), card_univ, hn]
    have hident : (r + 1) * (r - 1) + 1 = r * r := by
      calc (r + 1) * (r - 1) + 1 = r * (r - 1) + ((r - 1) + 1) := by ring
        _ = r * (r - 1) + r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
        _ = r * ((r - 1) + 1) := by ring
        _ = r * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
    omega
  rw [hbi] at hcard_lhs
  have hmul_eq : Star.card * (r - 1) = (r + 1) * (r - 1) := hcard_lhs.symm.trans hcard_rhs
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) hmul_eq

/-- Every finite affine plane of order `r ≥ 2` has exactly `r * (r + 1)` lines. -/
theorem affinePlane_card_edges [Fintype V] (H : LinearHypergraph V)
    {r : ℕ} (hr2 : 2 ≤ r) (hn : Fintype.card V = r * r)
    (hcov : H.IsPairCovering) (hreg : ∀ e ∈ H.edges, e.card = r) :
    H.edges.card = r * (r + 1) := by
  have h1 : ∑ e ∈ H.edges, e.card = H.edges.card * r := by
    calc ∑ e ∈ H.edges, e.card = ∑ _e ∈ H.edges, r := sum_congr rfl fun e he => hreg e he
      _ = H.edges.card * r := by simp
  have h2 : ∑ e ∈ H.edges, e.card = ∑ v : V, (H.edges.filter (fun e => v ∈ e)).card := by
    have hf_eq : ∀ e : Finset V, e.card = ∑ v : V, if v ∈ e then 1 else 0 := by
      intro e
      calc e.card = (univ.filter (fun v => v ∈ e)).card := by congr 1; ext v; simp
        _ = ∑ v : V, if v ∈ e then 1 else 0 := by rw [card_eq_sum_ones, sum_filter]
    calc ∑ e ∈ H.edges, e.card
        = ∑ e ∈ H.edges, ∑ v : V, if v ∈ e then 1 else 0 := sum_congr rfl fun e _ => hf_eq e
      _ = ∑ v : V, ∑ e ∈ H.edges, if v ∈ e then 1 else 0 := sum_comm
      _ = ∑ v : V, (H.edges.filter (fun e => v ∈ e)).card := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, card_eq_sum_ones]
  have h3 : ∑ v : V, (H.edges.filter (fun e => v ∈ e)).card = r * (r + 1) * r := by
    calc ∑ v : V, (H.edges.filter (fun e => v ∈ e)).card
        = ∑ _v : V, (r + 1) := sum_congr rfl fun v _ => affinePlane_vertex_degree H hr2 hn hcov hreg v
      _ = r * r * (r + 1) := by simp [hn]
      _ = r * (r + 1) * r := by ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (h1.symm.trans (h2.trans h3))

/-- **Finite-Geometry Playfair Parallelism (`affinePlane_edgeColorable_succ`)**: Every `r`-uniform
linear space on `r^2` vertices (`r ≥ 2`) partitions into `r + 1` parallel classes of `r` disjoint
lines and is therefore `(r + 1)`-edge-colorable. -/
theorem affinePlane_edgeColorable_succ [Fintype V] (H : LinearHypergraph V)
    {r : ℕ} (hr2 : 2 ≤ r) (hn : Fintype.card V = r * r)
    (hcov : H.IsPairCovering) (hreg : ∀ e ∈ H.edges, e.card = r) :
    EdgeColorable H (r + 1) := by
  classical
  have hdeg : ∀ v : V, (H.edges.filter (fun e => v ∈ e)).card = r + 1 :=
    affinePlane_vertex_degree H hr2 hn hcov hreg
  have hcard : H.edges.card = r * (r + 1) := affinePlane_card_edges H hr2 hn hcov hreg
  let N : Finset V → Finset (Finset V) := fun e => (H.edges.erase e).filter (fun f => (e ∩ f).Nonempty)
  -- Every line `e ∈ H.edges` meets exactly `r * r` other lines (`r` through each `x ∈ e`, disjointly):
  have hN_card : ∀ e ∈ H.edges, (N e).card = r * r := by
    intro e heH
    have hdisj : (e : Set V).PairwiseDisjoint (fun x => (H.edges.erase e).filter (fun f => x ∈ f)) := by
      intro x₁ hx1 x₂ hx2 hne
      rw [Function.onFun, disjoint_left]
      intro f hf1 hf2
      rw [mem_filter] at hf1 hf2
      exact (mem_erase.mp hf1.1).1
        (H.unique_edge_of_pair hne (mem_of_mem_erase hf1.1) heH hf1.2 hf2.2 hx1 hx2)
    have hbi : e.biUnion (fun x => (H.edges.erase e).filter (fun f => x ∈ f)) = N e := by
      ext f
      simp only [N, mem_biUnion, mem_filter]
      constructor
      · rintro ⟨x, hxe, hfer, hxf⟩
        exact ⟨hfer, ⟨x, mem_inter.mpr ⟨hxe, hxf⟩⟩⟩
      · rintro ⟨hfer, ⟨x, hx⟩⟩
        rw [mem_inter] at hx
        exact ⟨x, hx.1, hfer, hx.2⟩
    have hper_x : ∀ x ∈ e, ((H.edges.erase e).filter (fun f => x ∈ f)).card = r := by
      intro x hxe
      have heq : (H.edges.erase e).filter (fun f => x ∈ f) =
          (H.edges.filter (fun f => x ∈ f)).erase e := by
        ext f; simp only [mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨heH, hxe⟩), hdeg x]
      omega
    rw [← hbi, card_biUnion hdisj]
    calc ∑ x ∈ e, ((H.edges.erase e).filter (fun f => x ∈ f)).card
        = ∑ _x ∈ e, r := sum_congr rfl hper_x
      _ = r * r := by simp [hreg e heH]
  let par : Finset V → Finset (Finset V) := fun e => H.edges \ N e
  have hpar_card : ∀ e ∈ H.edges, (par e).card = r := by
    intro e heH
    have hsub : N e ⊆ H.edges := Subset.trans (filter_subset _ _) (erase_subset e H.edges)
    have hsp := card_sdiff_add_card_eq_card hsub
    have hN := hN_card e heH
    have hrr : r * (r + 1) = r * r + r := by ring
    change (H.edges \ N e).card = r
    omega
  have hpar_self : ∀ e ∈ H.edges, e ∈ par e := fun e heH => mem_sdiff.mpr ⟨heH, by simp [N]⟩
  have hpar_disj_self : ∀ e ∈ H.edges, ∀ f ∈ (par e).erase e, Disjoint e f := by
    intro e _ f hf
    rcases mem_erase.mp hf with ⟨hfe, hfpar⟩
    rcases mem_sdiff.mp hfpar with ⟨hfH, hfNot⟩
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    exact hfNot (mem_filter.mpr ⟨mem_erase.mpr ⟨hfe, hfH⟩, hne⟩)
  have hpar_pw : ∀ e ∈ H.edges, (par e : Set (Finset V)).PairwiseDisjoint id := by
    intro e heH
    let P' := (par e).erase e
    have hP'_card : P'.card = r - 1 := by
      rw [card_erase_of_mem (hpar_self e heH), hpar_card e heH]
    have hcov_compl : (univ : Finset V) \ e ⊆ P'.biUnion id := by
      intro y hy
      have hy_not_e : y ∉ e := (mem_sdiff.mp hy).2
      let Sy := H.edges.filter (fun f => y ∈ f)
      let Sy_meet := Sy.filter (fun f => (e ∩ f).Nonempty)
      have hmeet_le : Sy_meet.card ≤ r := by
        have hcov_x : Sy_meet ⊆ e.biUnion (fun x => Sy.filter (fun f => x ∈ f)) := by
          intro f hf
          rcases mem_filter.mp hf with ⟨hfSy, ⟨x, hx⟩⟩
          rw [mem_inter] at hx
          exact mem_biUnion.mpr ⟨x, hx.1, mem_filter.mpr ⟨hfSy, hx.2⟩⟩
        calc Sy_meet.card
            ≤ (e.biUnion (fun x => Sy.filter (fun f => x ∈ f))).card := card_le_card hcov_x
          _ ≤ ∑ x ∈ e, (Sy.filter (fun f => x ∈ f)).card := card_biUnion_le
          _ ≤ ∑ _x ∈ e, 1 := by
            refine sum_le_sum fun x hxe => ?_
            rw [card_le_one]
            intro f₁ hf1 f₂ hf2
            rw [mem_filter, mem_filter] at hf1 hf2
            have hxy : y ≠ x := fun h0 => hy_not_e (h0 ▸ hxe)
            exact H.unique_edge_of_pair hxy hf1.1.1 hf2.1.1 hf1.1.2 hf1.2 hf2.1.2 hf2.2
          _ = r := by simp [hreg e heH]
      have hSy_card : Sy.card = r + 1 := hdeg y
      have hdiff_ne : (Sy \ Sy_meet).Nonempty := by
        apply card_pos.mp
        have hsp := card_sdiff_add_card_eq_card (filter_subset _ Sy : Sy_meet ⊆ Sy)
        change (Sy \ Sy_meet).card + Sy_meet.card = Sy.card at hsp
        omega
      obtain ⟨f, hf_diff⟩ := hdiff_ne
      rw [mem_sdiff] at hf_diff
      have hfSy := mem_filter.mp hf_diff.1
      have hf_not_meet : ¬ (e ∩ f).Nonempty := fun hm =>
        hf_diff.2 (mem_filter.mpr ⟨hf_diff.1, hm⟩)
      have hf_ne_e : f ≠ e := fun h0 => hy_not_e (h0 ▸ hfSy.2)
      refine mem_biUnion.mpr ⟨f, ?_, hfSy.2⟩
      exact mem_erase.mpr ⟨hf_ne_e, mem_sdiff.mpr ⟨hfSy.1, fun hN => hf_not_meet (mem_filter.mp hN).2⟩⟩
    have hP'_sub : P'.biUnion id ⊆ (univ : Finset V) \ e := by
      intro z hz
      rcases mem_biUnion.mp hz with ⟨f, hfP', hzf⟩
      exact mem_sdiff.mpr ⟨mem_univ z, disjoint_right.mp (hpar_disj_self e heH f hfP') hzf⟩
    have hbi_eq : P'.biUnion id = (univ : Finset V) \ e := Subset.antisymm hP'_sub hcov_compl
    have hcompl_card : ((univ : Finset V) \ e).card = (r - 1) * r := by
      rw [card_compl_finset, hn, hreg e heH]
      have hident : (r - 1) * r + r = r * r := by
        calc (r - 1) * r + r = ((r - 1) + 1) * r := by ring
          _ = r * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      omega
    have hsum_P' : ∑ f ∈ P', f.card = (r - 1) * r := by
      calc ∑ f ∈ P', f.card
          = ∑ _f ∈ P', r := sum_congr rfl fun f hf =>
              hreg f (mem_sdiff.mp (mem_of_mem_erase hf)).1
        _ = (r - 1) * r := by simp [P', hP'_card]
    have hP'_pw : (P' : Set (Finset V)).PairwiseDisjoint id :=
      pairwiseDisjoint_of_card_biUnion_eq_sum (by rw [hbi_eq, hcompl_card, hsum_P'])
    have hins : par e = insert e P' := (insert_erase (hpar_self e heH)).symm
    rw [hins, coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨hP'_pw, fun f hfP' _ => hpar_disj_self e heH f hfP'⟩
  have hpar_eq : ∀ e ∈ H.edges, ∀ f ∈ par e, par f = par e := by
    intro e heH f hfpar
    have hfH : f ∈ H.edges := (mem_sdiff.mp hfpar).1
    have hsub : par e ⊆ par f := by
      intro g hgpar
      have hgH : g ∈ H.edges := (mem_sdiff.mp hgpar).1
      refine mem_sdiff.mpr ⟨hgH, fun hgN => ?_⟩
      rcases mem_filter.mp hgN with ⟨hg_er, ⟨z, hz⟩⟩
      have hgf_ne : g ≠ f := (mem_erase.mp hg_er).1
      rw [mem_inter] at hz
      exact disjoint_left.mp (hpar_pw e heH hfpar hgpar hgf_ne.symm) hz.1 hz.2
    exact (eq_of_subset_of_card_le hsub (by rw [hpar_card e heH, hpar_card f hfH])).symm
  let classes := H.edges.image par
  have hclasses_disj : (classes : Set (Finset (Finset V))).PairwiseDisjoint id := by
    intro C₁ hC1 C₂ hC2 hne
    rw [mem_coe, mem_image] at hC1 hC2
    rcases hC1 with ⟨e₁, he1H, rfl⟩
    rcases hC2 with ⟨e₂, he2H, rfl⟩
    rw [Function.onFun, id_eq, id_eq, disjoint_left]
    intro g hg1 hg2
    exact hne ((hpar_eq e₁ he1H g hg1).symm.trans (hpar_eq e₂ he2H g hg2))
  have hclasses_union : classes.biUnion id = H.edges := by
    ext e
    simp only [classes, mem_biUnion, mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨a, _, rfl⟩, hea⟩; exact (mem_sdiff.mp hea).1
    · intro heH; exact ⟨par e, ⟨e, heH, rfl⟩, hpar_self e heH⟩
  have hclasses_card : classes.card = r + 1 := by
    have htot : r * (r + 1) = classes.card * r := by
      calc r * (r + 1) = H.edges.card := hcard.symm
        _ = (classes.biUnion id).card := by rw [hclasses_union]
        _ = ∑ C ∈ classes, C.card := card_biUnion hclasses_disj
        _ = ∑ _C ∈ classes, r := by
          refine sum_congr rfl fun C hC => ?_
          rcases mem_image.mp hC with ⟨e, heH, rfl⟩
          exact hpar_card e heH
        _ = classes.card * r := by simp
    have hmul : classes.card * r = (r + 1) * r := by rw [← htot]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) hmul
  let eqv := classes.equivFin
  refine edgeColorable_mono (by rw [hclasses_card] : classes.card ≤ r + 1) ?_
  refine ⟨fun ⟨e, heH⟩ => eqv ⟨par e, mem_image_of_mem par heH⟩, ?_⟩
  intro ⟨e₁, he1H⟩ ⟨e₂, he2H⟩ hne ⟨v, hv⟩ heq_c
  dsimp only at hne hv heq_c
  have hpar_same : par e₁ = par e₂ := congrArg Subtype.val (eqv.injective heq_c)
  have he2_in : e₂ ∈ par e₁ := hpar_same ▸ hpar_self e₂ he2H
  rw [mem_inter] at hv
  exact disjoint_left.mp (hpar_pw e₁ he1H (hpar_self e₁ he1H) he2_in hne) hv.1 hv.2

/-- Exact chromatic index of any finite affine plane of order `r ≥ 2`: `χ'(AG(2, r)) = r + 1`. -/
theorem affinePlane_chiPrime [Fintype V] (H : LinearHypergraph V)
    {r : ℕ} (hr2 : 2 ≤ r) (hn : Fintype.card V = r * r)
    (hcov : H.IsPairCovering) (hreg : ∀ e ∈ H.edges, e.card = r) :
    chiPrime H = r + 1 := by
  have hup := (chiPrime_le_iff H (r + 1)).mpr (affinePlane_edgeColorable_succ H hr2 hn hcov hreg)
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by rw [hn]; nlinarith : 0 < Fintype.card V)
  let Star := H.edges.filter (fun e => v₀ ∈ e)
  have hlo : r + 1 ≤ chiPrime H := by
    rw [← affinePlane_vertex_degree H hr2 hn hcov hreg v₀]
    exact card_le_chiPrime_of_pairwise_intersecting (filter_subset _ _) fun e he f hf _ =>
      ⟨v₀, mem_inter.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp hf).2⟩⟩
  omega

/-- **Brooks-Free Unified `n = r^2` Resolution (`minRankR_colorable_sq`)**: For **every** `r ≥ 3`,
every simple linear hypergraph `H` on `r^2` vertices with `∀ e ∈ H.edges, r ≤ e.card` satisfies
`EdgeColorable H (r * r)` — proved purely combinatorially via affine-plane Playfair parallelism
without invoking Brooks' Theorem! -/
theorem minRankR_colorable_sq [Fintype V] (H : LinearHypergraph V)
    {r : ℕ} (hr3 : 3 ≤ r) (hn : Fintype.card V = r * r)
    (hrank : ∀ e ∈ H.edges, r ≤ e.card) :
    EdgeColorable H (r * r) := by
  classical
  by_contra hnot
  let badPred : ℕ → Prop := fun m =>
    ∃ S : Finset (Finset V), ∃ hS : S ⊆ H.edges, S.card = m ∧
      ¬ EdgeColorable (H.restrict S hS) (r * r)
  have hex : ∃ m, badPred m := ⟨H.edges.card, H.edges, Subset.refl _, rfl, hnot⟩
  let m₀ := Nat.find hex
  obtain ⟨S, hS, hScard, hSnot⟩ := Nat.find_spec hex
  have hSmin : ∀ S' : Finset (Finset V), ∀ hS' : S' ⊆ H.edges, S'.card < m₀ →
      EdgeColorable (H.restrict S' hS') (r * r) := by
    intro S' hS' hlt
    by_contra hbad'
    exact Nat.find_min hex hlt ⟨S', hS', rfl, hbad'⟩
  have hSne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hSnot (edgeColorable_mono (Nat.zero_le _) ((edgeColorable_zero_iff (H.restrict ∅ hS)).mpr rfl))
  let NS : Finset V → Finset (Finset V) := fun e => (S.erase e).filter (fun f => (e ∩ f).Nonempty)
  -- Step 1: Every `e ∈ S` meets at least `r * r` other edges of `S`:
  have hdeg_ge : ∀ e ∈ S, r * r ≤ (NS e).card := by
    intro e heS
    by_contra hlt
    have hS'_sub : S.erase e ⊆ H.edges := Subset.trans (erase_subset e S) hS
    have hS'_lt : (S.erase e).card < m₀ := by
      change (S.erase e).card < Nat.find hex
      rw [← hScard]
      exact card_erase_lt_of_mem heS
    obtain ⟨c', hc'⟩ := hSmin (S.erase e) hS'_sub hS'_lt
    let used : Finset (Fin (r * r)) :=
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
    have havail : ((univ : Finset (Fin (r * r))) \ used).Nonempty := by
      apply card_pos.mp
      have hcard_u : (univ : Finset (Fin (r * r))).card = r * r := by simp
      have hle_add : (univ : Finset (Fin (r * r))).card ≤ ((univ \ used) ∪ used).card :=
        card_le_card (by intro x _; simp)
      have hunion_le := card_union_le (univ \ used) used
      omega
    obtain ⟨col₀, hcol₀⟩ := havail
    rw [mem_sdiff] at hcol₀
    apply hSnot
    refine ⟨fun ⟨f, hfS⟩ => if hf0 : f = e then col₀ else c' ⟨f, mem_erase.mpr ⟨hf0, hfS⟩⟩, ?_⟩
    intro ⟨f₁, hf1⟩ ⟨f₂, hf2⟩ hne hinter
    dsimp only at hne hinter ⊢
    by_cases h1 : f₁ = e <;> by_cases h2 : f₂ = e <;> simp only [h1, h2, ↓reduceDIte]
    · exfalso; exact hne (h1.trans h2.symm)
    · subst h1; intro heq; apply hcol₀.2; rw [heq]
      exact mem_image.mpr ⟨⟨f₂, mem_erase.mpr ⟨h2, hf2⟩⟩,
        mem_filter.mpr ⟨mem_attach _ _, hinter⟩, rfl⟩
    · subst h2; intro heq; apply hcol₀.2; rw [← heq]; rw [inter_comm] at hinter
      exact mem_image.mpr ⟨⟨f₁, mem_erase.mpr ⟨h1, hf1⟩⟩,
        mem_filter.mpr ⟨mem_attach _ _, hinter⟩, rfl⟩
    · exact hc' ⟨f₁, mem_erase.mpr ⟨h1, hf1⟩⟩ ⟨f₂, mem_erase.mpr ⟨h2, hf2⟩⟩ hne hinter
  -- Step 2: Every `e ∈ S` has exact size `r` (`≥ r + 1` eliminated by `intersecting_edges_lt_sq_of_gt_rank`):
  have hS_reg : ∀ e ∈ S, e.card = r := by
    intro e heS
    have her : r ≤ e.card := hrank e (hS heS)
    by_contra hne_r
    have hgt : r + 1 ≤ e.card := by omega
    have hlt := intersecting_edges_lt_sq_of_gt_rank H hr3 hn (hS heS) hgt
      (erase_subset_erase e hS) (fun f hf => hrank f (hS (mem_of_mem_erase hf)))
    have hge := hdeg_ge e heS
    change r * r ≤ ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card at hge
    omega
  -- Step 3: Exact saturation forces `H.restrict S hS` to be pair-covering (an affine plane of order `r`):
  have hNS_eq : ∀ e ∈ S, (NS e).card = r * r := by
    intro e heS
    have hge := hdeg_ge e heS
    have hle := intersecting_edges_le H (hS heS) (erase_subset_erase e hS) (by omega : 2 ≤ r)
      (fun f hf => by rw [hS_reg f (mem_of_mem_erase hf)])
    rw [hn, hS_reg e heS] at hle
    have hdiv : (r * r - r) / (r - 1) = r := by
      have hsub : r * r - r = r * (r - 1) := by
        have hident : r * (r - 1) + r = r * r := by
          calc r * (r - 1) + r = r * ((r - 1) + 1) := by ring
            _ = r * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
        omega
      rw [hsub, Nat.mul_div_cancel _ (by omega : 0 < r - 1)]
    rw [hdiv] at hle
    change r * r ≤ ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card at hge
    change ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card = r * r
    omega
  have hv_cov : ∀ e ∈ S, ∀ x ∈ e, ∀ y : V, y ≠ x → ∃ f ∈ S, x ∈ f ∧ y ∈ f := by
    intro e heS x hxe y hyx
    let S' := S.erase e
    have hcov_N : NS e ⊆ e.biUnion (fun z => S'.filter (fun f => z ∈ f)) := by
      intro f hf
      rcases mem_filter.mp hf with ⟨hfer, ⟨z, hz⟩⟩
      rw [mem_inter] at hz
      exact mem_biUnion.mpr ⟨z, hz.1, mem_filter.mpr ⟨hfer, hz.2⟩⟩
    have hdiv : (r * r - r) / (r - 1) = r := by
      have hsub : r * r - r = r * (r - 1) := by
        have hident : r * (r - 1) + r = r * r := by
          calc r * (r - 1) + r = r * ((r - 1) + 1) := by ring
            _ = r * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
        omega
      rw [hsub, Nat.mul_div_cancel _ (by omega : 0 < r - 1)]
    have hper_z : ∀ z ∈ e, (S'.filter (fun f => z ∈ f)).card ≤ r := by
      intro z hze
      have hle := intersecting_edges_through_vertex_le H (hS heS) (erase_subset_erase e hS)
        (by omega : 2 ≤ r) (fun f hf => by rw [hS_reg f (mem_of_mem_erase hf)]) hze
      rw [hn, hS_reg e heS, hdiv] at hle
      exact hle
    have hsum_ge : r * r ≤ ∑ z ∈ e, (S'.filter (fun f => z ∈ f)).card := by
      calc r * r = (NS e).card := (hNS_eq e heS).symm
        _ ≤ (e.biUnion (fun z => S'.filter (fun f => z ∈ f))).card := card_le_card hcov_N
        _ ≤ ∑ z ∈ e, (S'.filter (fun f => z ∈ f)).card := card_biUnion_le
    have hsum_eq : ∑ _z ∈ e, r = r * r := by simp [hS_reg e heS]
    have hxr : (S'.filter (fun f => x ∈ f)).card = r := by
      by_contra hne_r
      have hlt_r : (S'.filter (fun f => x ∈ f)).card < r := lt_of_le_of_ne (hper_z x hxe) hne_r
      have hstrict : ∑ z ∈ e, (S'.filter (fun f => z ∈ f)).card < ∑ _z ∈ e, r :=
        sum_lt_sum hper_z ⟨x, hxe, hlt_r⟩
      omega
    have hSx : (S.filter (fun f => x ∈ f)).card = r + 1 := by
      have hins : S.filter (fun f => x ∈ f) = insert e (S'.filter (fun f => x ∈ f)) := by
        ext f; simp only [S', mem_filter, mem_insert, mem_erase]
        constructor
        · intro ⟨hfS, hxf⟩
          by_cases hfe : f = e; exact Or.inl hfe; exact Or.inr ⟨⟨hfe, hfS⟩, hxf⟩
        · rintro (rfl | ⟨⟨_, hfS⟩, hxf⟩); exact ⟨heS, hxe⟩; exact ⟨hfS, hxf⟩
      rw [hins, card_insert_of_notMem (by simp [S']), hxr]
    let Star := S.filter (fun f => x ∈ f)
    have hdisj_petals : (Star : Set (Finset V)).PairwiseDisjoint (fun f => f.erase x) := by
      intro f₁ h1 f₂ h2 hne
      rw [mem_coe, mem_filter] at h1 h2
      rw [Function.onFun, disjoint_left]
      intro z hz1 hz2; rw [mem_erase] at hz1 hz2
      exact hne (H.unique_edge_of_pair hz1.1.symm (hS h1.1) (hS h2.1) h1.2 hz1.2 h2.2 hz2.2)
    have hsub_petals : Star.biUnion (fun f => f.erase x) ⊆ (univ : Finset V).erase x := by
      intro z hz; rcases mem_biUnion.mp hz with ⟨_, _, hzf⟩
      exact mem_erase.mpr ⟨(mem_erase.mp hzf).1, mem_univ z⟩
    have hcard_petals : (Star.biUnion (fun f => f.erase x)).card = (r + 1) * (r - 1) := by
      rw [card_biUnion hdisj_petals]
      calc ∑ f ∈ Star, (f.erase x).card
          = ∑ _f ∈ Star, (r - 1) := sum_congr rfl fun f hf => by
              rw [mem_filter] at hf
              rw [card_erase_of_mem hf.2, hS_reg f hf.1]
        _ = (r + 1) * (r - 1) := by simp [Star, hSx]
    have hcard_ux : ((univ : Finset V).erase x).card = (r + 1) * (r - 1) := by
      rw [card_erase_of_mem (mem_univ x), card_univ, hn]
      have hident : (r + 1) * (r - 1) + 1 = r * r := by
        calc (r + 1) * (r - 1) + 1 = r * (r - 1) + ((r - 1) + 1) := by ring
          _ = r * (r - 1) + r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
          _ = r * ((r - 1) + 1) := by ring
          _ = r * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      omega
    have heq_ux : Star.biUnion (fun f => f.erase x) = (univ : Finset V).erase x :=
      eq_of_subset_of_card_le hsub_petals (by omega)
    have hy_in : y ∈ Star.biUnion (fun f => f.erase x) := by
      rw [heq_ux]; exact mem_erase.mpr ⟨hyx, mem_univ y⟩
    rcases mem_biUnion.mp hy_in with ⟨f, hfStar, hyf⟩
    rw [mem_filter] at hfStar
    exact ⟨f, hfStar.1, hfStar.2, mem_of_mem_erase hyf⟩
  obtain ⟨e₀, he0S⟩ := hSne
  obtain ⟨x₀, hx0e0⟩ := card_pos.mp (by rw [hS_reg e₀ he0S]; omega)
  have hS_cov : (H.restrict S hS).IsPairCovering := by
    intro u v huv
    by_cases hu0 : u = x₀
    · subst hu0
      exact hv_cov e₀ he0S u hx0e0 v huv.symm
    · obtain ⟨f_u, hfuS, _, hufu⟩ := hv_cov e₀ he0S x₀ hx0e0 u hu0
      exact hv_cov f_u hfuS u hufu v huv.symm
  -- Step 4: Apply `affinePlane_edgeColorable_succ` to get `(r + 1)`-colorability (`r + 1 ≤ r * r`), contradiction!
  have hcol_succ : EdgeColorable (H.restrict S hS) (r + 1) :=
    affinePlane_edgeColorable_succ (H.restrict S hS) (by omega) hn hS_cov hS_reg
  exact hSnot (edgeColorable_mono (by nlinarith : r + 1 ≤ r * r) hcol_succ)

/-- **Unified All-`r` Minimum-Rank EFL (`minRankR_colorable_le`)**: For **every** `r ≥ 3` and
**every** `1 ≤ n ≤ r^2 + r - 2`, every simple linear hypergraph `H` on `n` vertices with
`∀ e ∈ H.edges, r ≤ e.card` satisfies `EdgeColorable H n` (`chiPrime H ≤ n`). -/
theorem minRankR_colorable_le [Fintype V] (H : LinearHypergraph V)
    {r n : ℕ} (hr3 : 3 ≤ r) (hn : Fintype.card V = n) (hn1 : 1 ≤ n)
    (hn_hi : n ≤ r * r + r - 2) (hrank : ∀ e ∈ H.edges, r ≤ e.card) :
    EdgeColorable H n := by
  by_cases hsq : n = r * r
  · subst hsq
    exact minRankR_colorable_sq H hr3 hn hrank
  · exact minRankR_degeneracy_colorable_of_ne_sq H hr3 hn hn1 hn_hi hsq hrank

theorem minRankR_chiPrime_le [Fintype V] (H : LinearHypergraph V)
    {r n : ℕ} (hr3 : 3 ≤ r) (hn : Fintype.card V = n) (hn1 : 1 ≤ n)
    (hn_hi : n ≤ r * r + r - 2) (hrank : ∀ e ∈ H.edges, r ≤ e.card) :
    chiPrime H ≤ n :=
  (chiPrime_le_iff H n).mpr (minRankR_colorable_le H hr3 hn hn1 hn_hi hrank)

/-- **Brooks-Free Elementary `AG(2, 3)` Proof of 3-Uniform EFL at `n = 9`**: Closes the `n = 9` gap
in `ThreeUniform.lean`'s `threeUniform_colorable_small_greedy`. -/
theorem threeUniform_colorable_9 [Fintype V] (H : LinearHypergraph V)
    (hn9 : Fintype.card V = 9) (h3 : ∀ e ∈ H.edges, e.card = 3) :
    EdgeColorable H 9 :=
  minRankR_colorable_sq H (r := 3) (by decide) hn9 (fun e he => by rw [h3 e he])

/-- Unconditional 3-uniform EFL across **all `1 ≤ n ≤ 10`** (including `n = 9`, Brooks-free). -/
theorem threeUniform_colorable_le_10 [Fintype V] (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn1 : 1 ≤ n) (hn10 : n ≤ 10)
    (h3 : ∀ e ∈ H.edges, e.card = 3) :
    EdgeColorable H n :=
  minRankR_colorable_le H (r := 3) (by decide) hn hn1 (by omega) (fun e he => by rw [h3 e he])

theorem threeUniform_chiPrime_le_10 [Fintype V] (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn1 : 1 ≤ n) (hn10 : n ≤ 10)
    (h3 : ∀ e ∈ H.edges, e.card = 3) :
    chiPrime H ≤ n :=
  (chiPrime_le_iff H n).mpr (threeUniform_colorable_le_10 H hn hn1 hn10 h3)

/-- Unconditional minimum-rank-3 EFL across **all `1 ≤ n ≤ 10`** (strictly stronger than 3-uniform). -/
theorem minRankThree_colorable_le_10 [Fintype V] (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn1 : 1 ≤ n) (hn10 : n ≤ 10)
    (hrank : ∀ e ∈ H.edges, 3 ≤ e.card) :
    EdgeColorable H n :=
  minRankR_colorable_le H (r := 3) (by decide) hn hn1 (by omega) hrank

/-- Concrete `r = 5` instantiation: minimum-rank-5 EFL across **all `1 ≤ n ≤ 28`** (including
`n = 25` via `AG(2, 5)` Playfair parallelism and List-EFL on `n ∈ {1..24, 26, 27, 28}`). -/
theorem minRankFive_colorable_le_28 [Fintype V] (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn1 : 1 ≤ n) (hn28 : n ≤ 28)
    (hrank : ∀ e ∈ H.edges, 5 ≤ e.card) :
    EdgeColorable H n :=
  minRankR_colorable_le H (r := 5) (by decide) hn hn1 (by omega) hrank

end MinRankR

/-! ### 2. 3-Uniform Structural Lemmas Beyond `n = 10` (Max-Cut, Dirac Criticality, & All-`n` Fano Sum) -/

section ThreeUniformBeyond10

variable {V : Type*} [DecidableEq V]

/-- Pair-packing bound for 3-uniform linear hypergraphs: `3 * |E| ≤ n.choose 2`
(hence `≤ 18` at `n = 11` and `≤ 26` at `n = 13`). -/
theorem threeUniform_card_edges_le [Fintype V] (H : LinearHypergraph V)
    (h3 : ∀ e ∈ H.edges, e.card = 3) :
    3 * H.edges.card ≤ (Fintype.card V).choose 2 := by
  have hle := H.sum_choose_two_le
  have hsum : ∑ e ∈ H.edges, e.card.choose 2 = 3 * H.edges.card := by
    calc ∑ e ∈ H.edges, e.card.choose 2
        = ∑ _e ∈ H.edges, 3 := sum_congr rfl fun e he => by rw [h3 e he]; decide
      _ = H.edges.card * 3 := by simp
      _ = 3 * H.edges.card := Nat.mul_comm _ _
  omega

/-- A 3-uniform linear hypergraph on `n` vertices is a Steiner Triple System (`H.IsPairCovering`)
iff `3 * |E| = n.choose 2` (specifically `|E| = 26` at `n = 13`). -/
theorem threeUniform_isPairCovering_iff_card_edges [Fintype V] (H : LinearHypergraph V)
    (h3 : ∀ e ∈ H.edges, e.card = 3) :
    H.IsPairCovering ↔ 3 * H.edges.card = (Fintype.card V).choose 2 := by
  rw [H.isPairCovering_iff_sum_choose_two_eq]
  have hsum : ∑ e ∈ H.edges, e.card.choose 2 = 3 * H.edges.card := by
    calc ∑ e ∈ H.edges, e.card.choose 2
        = ∑ _e ∈ H.edges, 3 := sum_congr rfl fun e he => by rw [h3 e he]; decide
      _ = H.edges.card * 3 := by simp
      _ = 3 * H.edges.card := Nat.mul_comm _ _
  rw [hsum]

/-- **Max-Cut Halving Lemma (`exists_bipartition_half_lineDegree`)**: Every subset `S ⊆ H.edges`
admits a bipartition `S₁ ⊆ S` (`S₂ = S \ S₁`) such that every `e ∈ S₁` meets at most
`d_S(e) / 2` other edges of `S₁`, and every `e ∈ S₂` meets at most `d_S(e) / 2` other edges of `S₂`. -/
theorem exists_bipartition_half_lineDegree {S : Finset (Finset V)} :
    ∃ S₁ : Finset (Finset V), S₁ ⊆ S ∧
      (∀ e ∈ S₁, ((S₁.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤
        ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card / 2) ∧
      (∀ e ∈ S \ S₁, (((S \ S₁).erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤
        ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card / 2) := by
  classical
  let cutVal : Finset (Finset V) → ℕ := fun A =>
    ∑ e ∈ A, ((S \ A).filter (fun f => (e ∩ f).Nonempty)).card
  have hne : S.powerset.Nonempty := ⟨∅, empty_mem_powerset S⟩
  obtain ⟨S₁, hS1_pow, hmax⟩ := S.powerset.exists_max_image cutVal hne
  have hS1_sub : S₁ ⊆ S := mem_powerset.mp hS1_pow
  -- Symmetry helper: `cutVal A = cutVal (S \ A)` for every `A ⊆ S`:
  have hcut_symm : ∀ A ⊆ S, cutVal A = cutVal (S \ A) := by
    intro A hA
    have hss : S \ (S \ A) = A := Finset.sdiff_sdiff_eq_self hA
    dsimp only [cutVal]
    rw [hss]
    calc ∑ e ∈ A, ((S \ A).filter (fun f => (e ∩ f).Nonempty)).card
        = ∑ e ∈ A, ∑ f ∈ S \ A, if (e ∩ f).Nonempty then 1 else 0 :=
          sum_congr rfl fun e _ => by rw [card_eq_sum_ones, sum_filter]
      _ = ∑ f ∈ S \ A, ∑ e ∈ A, if (e ∩ f).Nonempty then 1 else 0 := sum_comm
      _ = ∑ f ∈ S \ A, ∑ e ∈ A, if (f ∩ e).Nonempty then 1 else 0 :=
          sum_congr rfl fun f _ => sum_congr rfl fun e _ => by rw [inter_comm]
      _ = ∑ f ∈ S \ A, (A.filter (fun e => (f ∩ e).Nonempty)).card :=
          sum_congr rfl fun f _ => by rw [← sum_filter, card_eq_sum_ones]
  -- Core flip identity: moving `e ∈ A` out of `A ⊆ S` yields
  -- `cutVal (A.erase e) + d_{S \ A}(e) = cutVal A + d_{A.erase e}(e)`:
  have hflip : ∀ (A : Finset (Finset V)), A ⊆ S → ∀ e ∈ A,
      cutVal (A.erase e) + ((S \ A).filter (fun f => (e ∩ f).Nonempty)).card =
        cutVal A + ((A.erase e).filter (fun f => (e ∩ f).Nonempty)).card := by
    intro A hA e heA
    have hcomp_eq : S \ A.erase e = insert e (S \ A) := by
      ext f
      simp only [mem_sdiff, mem_erase, mem_insert]
      constructor
      · intro ⟨hfS, hnot⟩
        by_cases hfe : f = e
        · exact Or.inl hfe
        · exact Or.inr ⟨hfS, fun hfA => hnot ⟨hfe, hfA⟩⟩
      · rintro (rfl | ⟨hfS, hfNotA⟩)
        · exact ⟨hA heA, fun h => h.1 rfl⟩
        · exact ⟨hfS, fun h => hfNotA h.2⟩
    have he_not_SA : e ∉ S \ A := fun h => (mem_sdiff.mp h).2 heA
    have hsum_er : cutVal (A.erase e) =
        ∑ a ∈ A.erase e, ((S \ A).filter (fun f => (a ∩ f).Nonempty)).card +
        ((A.erase e).filter (fun f => (e ∩ f).Nonempty)).card := by
      dsimp only [cutVal]
      rw [hcomp_eq]
      have hterm : ∀ a ∈ A.erase e,
          ((insert e (S \ A)).filter (fun f => (a ∩ f).Nonempty)).card =
          ((S \ A).filter (fun f => (a ∩ f).Nonempty)).card +
            (if (e ∩ a).Nonempty then 1 else 0) := by
        intro a _
        rw [filter_insert]
        by_cases hint : (a ∩ e).Nonempty
        · have hint' : (e ∩ a).Nonempty := by rwa [inter_comm]
          have hnot_f : e ∉ (S \ A).filter (fun f => (a ∩ f).Nonempty) :=
            fun h => he_not_SA (mem_filter.mp h).1
          simp only [hint, hint', ↓reduceIte, card_insert_of_notMem hnot_f]
        · have hint' : ¬ (e ∩ a).Nonempty := by rwa [inter_comm]
          simp only [hint, hint', ↓reduceIte, Nat.add_zero]
      rw [sum_congr rfl hterm, sum_add_distrib, ← sum_filter, card_eq_sum_ones]
    have hsum_A : cutVal A =
        ((S \ A).filter (fun f => (e ∩ f).Nonempty)).card +
        ∑ a ∈ A.erase e, ((S \ A).filter (fun f => (a ∩ f).Nonempty)).card := by
      dsimp only [cutVal]
      exact (add_sum_erase A (fun a => ((S \ A).filter (fun f => (a ∩ f).Nonempty)).card) heA).symm
    omega
  -- Degree partition identity for `A ⊆ S` and `e ∈ A`:
  have hdeg_split : ∀ (A : Finset (Finset V)), A ⊆ S → ∀ e ∈ A,
      ((A.erase e).filter (fun f => (e ∩ f).Nonempty)).card +
        ((S \ A).filter (fun f => (e ∩ f).Nonempty)).card =
        ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card := by
    intro A hA e _
    have hdisj : Disjoint ((A.erase e).filter (fun f => (e ∩ f).Nonempty))
        ((S \ A).filter (fun f => (e ∩ f).Nonempty)) := by
      rw [disjoint_left]
      intro f hf1 hf2
      exact (mem_sdiff.mp (mem_filter.mp hf2).1).2 (mem_of_mem_erase (mem_filter.mp hf1).1)
    have hunion : ((A.erase e).filter (fun f => (e ∩ f).Nonempty)) ∪
        ((S \ A).filter (fun f => (e ∩ f).Nonempty)) =
        (S.erase e).filter (fun f => (e ∩ f).Nonempty) := by
      ext f
      simp only [mem_union, mem_filter, mem_erase, mem_sdiff]
      constructor
      · rintro (⟨⟨hfe, hfA⟩, hint⟩ | ⟨⟨hfS, hfNotA⟩, hint⟩)
        · exact ⟨⟨hfe, hA hfA⟩, hint⟩
        · exact ⟨⟨fun h0 => hfNotA (h0 ▸ ‹e ∈ A›), hfS⟩, hint⟩
      · rintro ⟨⟨hfe, hfS⟩, hint⟩
        by_cases hfA : f ∈ A
        · exact Or.inl ⟨⟨hfe, hfA⟩, hint⟩
        · exact Or.inr ⟨⟨hfS, hfA⟩, hint⟩
    rw [← card_union_of_disjoint hdisj, hunion]
  refine ⟨S₁, hS1_sub, ?_, ?_⟩
  · intro e heS1
    have hle_max : cutVal (S₁.erase e) ≤ cutVal S₁ :=
      hmax (S₁.erase e) (mem_powerset.mpr (Subset.trans (erase_subset e S₁) hS1_sub))
    have hfl := hflip S₁ hS1_sub e heS1
    have hsp := hdeg_split S₁ hS1_sub e heS1
    omega
  · intro e heS2
    have hS2_sub : S \ S₁ ⊆ S := sdiff_subset
    have hle_max : cutVal ((S \ S₁).erase e) ≤ cutVal (S \ S₁) := by
      rw [← hcut_symm S₁ hS1_sub]
      exact hmax ((S \ S₁).erase e) (mem_powerset.mpr (Subset.trans (erase_subset e _) hS2_sub))
    have hfl := hflip (S \ S₁) hS2_sub e heS2
    have hsp := hdeg_split (S \ S₁) hS2_sub e heS2
    omega

/-- At `n ≤ 14`, Max-Cut partitions any 3-uniform linear hypergraph into two subhypergraphs of
maximum line-graph degree `≤ 7` (the key structural decomposition of Theorem 1A at `n = 13, 14`). -/
theorem threeUniform_bipartition_deg_le_7_n14 [Fintype V] (H : LinearHypergraph V)
    (hn14 : Fintype.card V ≤ 14) (h3 : ∀ e ∈ H.edges, e.card = 3) :
    ∃ (S₁ : Finset (Finset V)) (hS1 : S₁ ⊆ H.edges),
      (∀ e ∈ S₁, (H.restrict S₁ hS1).lineDegree e ≤ 7) ∧
      (∀ e ∈ H.edges \ S₁, (H.restrict (H.edges \ S₁) sdiff_subset).lineDegree e ≤ 7) := by
  obtain ⟨S₁, hS1, h1, h2⟩ := exists_bipartition_half_lineDegree (S := H.edges)
  refine ⟨S₁, hS1, ?_, ?_⟩
  · intro e he
    have hle := h1 e he
    have hdeg := threeUniform_lineDegree_le H h3 (hS1 he)
    change ((H.edges.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤
      3 * ((Fintype.card V - 3) / 2) at hdeg
    change ((S₁.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ 7
    omega
  · intro e he
    have hle := h2 e he
    have hdeg := threeUniform_lineDegree_le H h3 (sdiff_subset he)
    change ((H.edges.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤
      3 * ((Fintype.card V - 3) / 2) at hdeg
    change (((H.edges \ S₁).erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ 7
    omega

/-- Combining two colorings on a bipartition `S₁ ⊔ (H.edges \ S₁)` yields a `(k₁ + k₂)`-coloring. -/
theorem edgeColorable_add_of_bipartition (H : LinearHypergraph V)
    {S₁ : Finset (Finset V)} (hS1 : S₁ ⊆ H.edges) {k₁ k₂ : ℕ}
    (hc1 : EdgeColorable (H.restrict S₁ hS1) k₁)
    (hc2 : EdgeColorable (H.restrict (H.edges \ S₁) sdiff_subset) k₂) :
    EdgeColorable H (k₁ + k₂) := by
  classical
  rcases hc1 with ⟨c₁, hc1⟩
  rcases hc2 with ⟨c₂, hc2⟩
  refine ⟨fun ⟨e, heH⟩ =>
    if he1 : e ∈ S₁ then ⟨(c₁ ⟨e, he1⟩).1, by omega⟩
    else ⟨k₁ + (c₂ ⟨e, mem_sdiff.mpr ⟨heH, he1⟩⟩).1, by omega⟩, ?_⟩
  intro ⟨e₁, he1H⟩ ⟨e₂, he2H⟩ hne hinter
  dsimp only at hne hinter ⊢
  by_cases h1 : e₁ ∈ S₁ <;> by_cases h2 : e₂ ∈ S₁ <;> simp only [h1, h2, ↓reduceDIte]
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact hc1 ⟨e₁, h1⟩ ⟨e₂, h2⟩ hne hinter (Fin.ext hval)
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have := (c₁ ⟨e₁, h1⟩).2
    omega
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have := (c₁ ⟨e₂, h2⟩).2
    omega
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact hc2 ⟨e₁, mem_sdiff.mpr ⟨he1H, h1⟩⟩ ⟨e₂, mem_sdiff.mpr ⟨he2H, h2⟩⟩
      hne hinter (Fin.ext (by omega))

/-- Brooks-free greedy coloring from maximum line-graph degree: if `∀ e ∈ H.edges, H.lineDegree e < c`,
then `ListEdgeColorable H c` and `EdgeColorable H c`. -/
theorem listEdgeColorable_of_lineDegree_lt (H : LinearHypergraph V) {c : ℕ}
    (hdeg : ∀ e ∈ H.edges, H.lineDegree e < c) :
    ListEdgeColorable H c := by
  intro L hL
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
    · obtain ⟨e₀, he0S⟩ := nonempty_iff_ne_empty.mpr hemp
      have he0H : e₀ ∈ H.edges := hS he0S
      let S' := S.erase e₀
      have hS'sub : S' ⊆ H.edges := Subset.trans (erase_subset e₀ S) hS
      have hS'card : S'.card < m := by rw [← hScard]; exact card_erase_lt_of_mem he0S
      obtain ⟨col', hmem', hprop'⟩ := ih S'.card hS'card S' rfl hS'sub
      let N := S'.filter (fun f => (e₀ ∩ f).Nonempty)
      have hN_lt : N.card < c := by
        have hle : N.card ≤ H.lineDegree e₀ :=
          card_le_card (filter_subset_filter _ (erase_subset_erase e₀ hS))
        exact lt_of_le_of_lt hle (hdeg e₀ he0H)
      let used : Finset ℕ := S'.attach.filter (fun f => (e₀ ∩ f.1).Nonempty) |>.image col'
      have hused_le : used.card ≤ N.card := by
        calc used.card
            ≤ (S'.attach.filter (fun f => (e₀ ∩ f.1).Nonempty)).card := card_image_le
          _ = N.card := by
            apply card_bij (fun f _ => f.1)
            · intro f hf; rw [mem_filter] at hf ⊢; exact ⟨f.2, hf.2⟩
            · intro f₁ _ f₂ _ h; exact Subtype.ext h
            · intro f hf; rw [mem_filter] at hf
              exact ⟨⟨f, hf.1⟩, mem_filter.mpr ⟨mem_attach _ _, hf.2⟩, rfl⟩
      have havail : (L e₀ \ used).Nonempty := by
        apply card_pos.mp
        have hLc := hL e₀ he0H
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
      · intro ⟨f, hfS⟩; dsimp only; split_ifs with hf0
        · subst hf0; exact hcol₀.1
        · exact hmem' ⟨f, mem_erase.mpr ⟨hf0, hfS⟩⟩
      · intro ⟨f₁, hf1⟩ ⟨f₂, hf2⟩ hne hinter
        dsimp only at hne hinter ⊢
        by_cases h1 : f₁ = e₀ <;> by_cases h2 : f₂ = e₀ <;> simp only [h1, h2, ↓reduceDIte]
        · exfalso; exact hne (h1.trans h2.symm)
        · subst h1; intro heq; apply hcol₀.2; rw [heq]
          exact mem_image.mpr ⟨⟨f₂, mem_erase.mpr ⟨h2, hf2⟩⟩,
            mem_filter.mpr ⟨mem_attach _ _, hinter⟩, rfl⟩
        · subst h2; intro heq; apply hcol₀.2; rw [← heq]; rw [inter_comm] at hinter
          exact mem_image.mpr ⟨⟨f₁, mem_erase.mpr ⟨h1, hf1⟩⟩,
            mem_filter.mpr ⟨mem_attach _ _, hinter⟩, rfl⟩
        · exact hprop' ⟨f₁, mem_erase.mpr ⟨h1, hf1⟩⟩ ⟨f₂, mem_erase.mpr ⟨h2, hf2⟩⟩ hne hinter

/-- Brooks-free Max-Cut bound at `n ≤ 14`: every 3-uniform linear hypergraph on `≤ 14` vertices is
unconditionally `16`-edge-colorable (beating Chang–Lawler `19` and Hegde–Dara `17`). -/
theorem threeUniform_colorable_16_n14 [Fintype V] (H : LinearHypergraph V)
    (hn14 : Fintype.card V ≤ 14) (h3 : ∀ e ∈ H.edges, e.card = 3) :
    EdgeColorable H 16 := by
  obtain ⟨S₁, hS1, h1, h2⟩ := threeUniform_bipartition_deg_le_7_n14 H hn14 h3
  have hc1 : EdgeColorable (H.restrict S₁ hS1) 8 :=
    (listEdgeColorable_of_lineDegree_lt _ (fun e he => by have := h1 e he; omega)).edgeColorable
  have hc2 : EdgeColorable (H.restrict (H.edges \ S₁) sdiff_subset) 8 :=
    (listEdgeColorable_of_lineDegree_lt _ (fun e he => by have := h2 e he; omega)).edgeColorable
  exact edgeColorable_add_of_bipartition H hS1 hc1 hc2

/-- Brooks-free `14`-colorability at `n ≤ 14` whenever `Δ(L(H)) ≤ 13` (Max-Cut yields `Δ ≤ 6` on
both sides, hence `7 + 7 = 14`). -/
theorem threeUniform_colorable_14_of_lineDegree_le_13 (H : LinearHypergraph V)
    (hdeg : ∀ e ∈ H.edges, H.lineDegree e ≤ 13) :
    EdgeColorable H 14 := by
  obtain ⟨S₁, hS1, h1, h2⟩ := exists_bipartition_half_lineDegree (S := H.edges)
  have hc1 : EdgeColorable (H.restrict S₁ hS1) 7 :=
    (listEdgeColorable_of_lineDegree_lt _ (fun e he => by
      have hle := h1 e he
      have hd := hdeg e (hS1 he)
      change ((S₁.erase e).filter (fun f => (e ∩ f).Nonempty)).card < 7
      change ((H.edges.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ 13 at hd
      omega)).edgeColorable
  have hc2 : EdgeColorable (H.restrict (H.edges \ S₁) sdiff_subset) 7 :=
    (listEdgeColorable_of_lineDegree_lt _ (fun e he => by
      have hle := h2 e he
      have hd := hdeg e (sdiff_subset he)
      change (((H.edges \ S₁).erase e).filter (fun f => (e ∩ f).Nonempty)).card < 7
      change ((H.edges.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ 13 at hd
      omega)).edgeColorable
  exact edgeColorable_add_of_bipartition H hS1 hc1 hc2

/-- **Dirac's Critical-Order Lemma (1952)**: For every `t ≥ 1`, no
`t`-edge-critical linear hypergraph has `t + 1` edges — if `|S| = t + 1` and every single-edge
deletion `S.erase e` is `(t - 1)`-edge-colorable, then `S` itself is `(t - 1)`-edge-colorable! -/
theorem no_critical_hypergraph_on_succ (H : LinearHypergraph V)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges) {t : ℕ} (ht1 : 1 ≤ t) (hcard : S.card = t + 1)
    (hdel : ∀ e ∈ S, EdgeColorable (H.restrict (S.erase e) (Subset.trans (erase_subset e S) hS)) (t - 1)) :
    EdgeColorable (H.restrict S hS) (t - 1) := by
  classical
  -- Helper: if some `e₀ ∈ S` has `≤ t - 2` intersecting neighbors in `S.erase e₀`, extend coloring of `S.erase e₀`:
  have extend_of_deg_le : ∀ e₀ ∈ S,
      ((S.erase e₀).filter (fun f => (e₀ ∩ f).Nonempty)).card < t - 1 →
      EdgeColorable (H.restrict S hS) (t - 1) := by
    intro e₀ he0S hlt
    obtain ⟨c', hc'⟩ := hdel e₀ he0S
    let used : Finset (Fin (t - 1)) :=
      (S.erase e₀).attach.filter (fun f => (e₀ ∩ f.1).Nonempty) |>.image c'
    have hused_le : used.card ≤ ((S.erase e₀).filter (fun f => (e₀ ∩ f).Nonempty)).card := by
      calc used.card
          ≤ ((S.erase e₀).attach.filter (fun f => (e₀ ∩ f.1).Nonempty)).card := card_image_le
        _ = ((S.erase e₀).filter (fun f => (e₀ ∩ f).Nonempty)).card := by
          apply card_bij (fun f _ => f.1)
          · intro f hf; rw [mem_filter] at hf ⊢; exact ⟨f.2, hf.2⟩
          · intro f₁ _ f₂ _ h; exact Subtype.ext h
          · intro f hf; rw [mem_filter] at hf
            exact ⟨⟨f, hf.1⟩, mem_filter.mpr ⟨mem_attach _ _, hf.2⟩, rfl⟩
    have havail : ((univ : Finset (Fin (t - 1))) \ used).Nonempty := by
      apply card_pos.mp
      have hcu : (univ : Finset (Fin (t - 1))).card = t - 1 := by simp
      have hle_a : (univ : Finset (Fin (t - 1))).card ≤ ((univ \ used) ∪ used).card :=
        card_le_card (by intro x _; simp)
      have hun := card_union_le (univ \ used) used
      omega
    obtain ⟨col₀, hcol₀⟩ := havail
    rw [mem_sdiff] at hcol₀
    refine ⟨fun ⟨f, hfS⟩ => if hf0 : f = e₀ then col₀ else c' ⟨f, mem_erase.mpr ⟨hf0, hfS⟩⟩, ?_⟩
    intro ⟨f₁, hf1⟩ ⟨f₂, hf2⟩ hne hinter
    dsimp only at hne hinter ⊢
    by_cases h1 : f₁ = e₀ <;> by_cases h2 : f₂ = e₀ <;> simp only [h1, h2, ↓reduceDIte]
    · exfalso; exact hne (h1.trans h2.symm)
    · subst h1; intro heq; apply hcol₀.2; rw [heq]
      exact mem_image.mpr ⟨⟨f₂, mem_erase.mpr ⟨h2, hf2⟩⟩,
        mem_filter.mpr ⟨mem_attach _ _, hinter⟩, rfl⟩
    · subst h2; intro heq; apply hcol₀.2; rw [← heq]; rw [inter_comm] at hinter
      exact mem_image.mpr ⟨⟨f₁, mem_erase.mpr ⟨h1, hf1⟩⟩,
        mem_filter.mpr ⟨mem_attach _ _, hinter⟩, rfl⟩
    · exact hc' ⟨f₁, mem_erase.mpr ⟨h1, hf1⟩⟩ ⟨f₂, mem_erase.mpr ⟨h2, hf2⟩⟩ hne hinter
  -- Find a first disjoint pair `{a, b}` in `S` (if none exists, `S.erase e` is a `t`-clique, impossible):
  by_cases hpair1 : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ (a ∩ b).Nonempty
  · rcases hpair1 with ⟨a, haS, b, hbS, hab, hdisj_ab⟩
    -- Look for a second disjoint pair in `S \ {a}` (if none exists, `S.erase a` is a `t`-clique, impossible):
    by_cases hpair2 : ∃ c ∈ S.erase a, ∃ d ∈ S.erase a, c ≠ d ∧ ¬ (c ∩ d).Nonempty
    · rcases hpair2 with ⟨c, hcSa, d, hdSa, hcd, hdisj_cd⟩
      have hcS : c ∈ S := mem_of_mem_erase hcSa
      have hdS : d ∈ S := mem_of_mem_erase hdSa
      have hca : c ≠ a := (mem_erase.mp hcSa).1
      have hda : d ≠ a := (mem_erase.mp hdSa).1
      -- Case 1: `b ∈ {c, d}`, so `b` is disjoint from BOTH `a` and the other element (`≤ t - 2` neighbors!):
      by_cases hbc : b = c
      · subst hbc
        apply extend_of_deg_le b hbS
        have hsub_er : (S.erase b).filter (fun f => (b ∩ f).Nonempty) ⊆ ((S.erase b).erase a).erase d := by
          intro f hf
          rcases mem_filter.mp hf with ⟨hfer, hint⟩
          refine mem_erase.mpr ⟨fun hfd => hdisj_cd (hfd ▸ hint), mem_erase.mpr ⟨fun hfa => ?_, hfer⟩⟩
          subst hfa; rw [inter_comm] at hint; exact hdisj_ab hint
        have ha_in : a ∈ S.erase b := mem_erase.mpr ⟨hab, haS⟩
        have hd_in : d ∈ (S.erase b).erase a := mem_erase.mpr ⟨hda, mem_erase.mpr ⟨hcd.symm, hdS⟩⟩
        have hpos_d : 0 < ((S.erase b).erase a).card := card_pos.mpr ⟨d, hd_in⟩
        rw [card_erase_of_mem ha_in, card_erase_of_mem hbS, hcard] at hpos_d
        have hle := card_le_card hsub_er
        rw [card_erase_of_mem hd_in, card_erase_of_mem ha_in, card_erase_of_mem hbS, hcard] at hle
        omega
      · by_cases hbd : b = d
        · subst hbd
          apply extend_of_deg_le b hbS
          have hsub_er : (S.erase b).filter (fun f => (b ∩ f).Nonempty) ⊆ ((S.erase b).erase a).erase c := by
            intro f hf
            rcases mem_filter.mp hf with ⟨hfer, hint⟩
            refine mem_erase.mpr ⟨fun hfc => ?_, mem_erase.mpr ⟨fun hfa => ?_, hfer⟩⟩
            · subst hfc; rw [inter_comm] at hint; exact hdisj_cd hint
            · subst hfa; rw [inter_comm] at hint; exact hdisj_ab hint
          have ha_in : a ∈ S.erase b := mem_erase.mpr ⟨hab, haS⟩
          have hc_in : c ∈ (S.erase b).erase a := mem_erase.mpr ⟨hca, mem_erase.mpr ⟨hcd, hcS⟩⟩
          have hpos_c : 0 < ((S.erase b).erase a).card := card_pos.mpr ⟨c, hc_in⟩
          rw [card_erase_of_mem ha_in, card_erase_of_mem hbS, hcard] at hpos_c
          have hle := card_le_card hsub_er
          rw [card_erase_of_mem hc_in, card_erase_of_mem ha_in, card_erase_of_mem hbS, hcard] at hle
          omega
        · -- Case 2: `a, b, c, d` are 4 distinct edges with `a ∩ b = ∅` and `c ∩ d = ∅`!
          -- Color `{a, b}` by `0`, `{c, d}` by `1`, and `S \ {a, b, c, d}` (`card = t - 3`) by `2 .. t - 2`!
          let R := S \ {a, b, c, d}
          have h4_sub : ({a, b, c, d} : Finset (Finset V)) ⊆ S := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          have h4_card : ({a, b, c, d} : Finset (Finset V)).card = 4 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            · simp [hcd]
            · simp [hbc, hbd]
            · simp [hab, hca.symm, hda.symm]
          have hR_card : R.card + 4 = t + 1 := by
            have hsp := card_sdiff_add_card_eq_card h4_sub
            change R.card + ({a, b, c, d} : Finset (Finset V)).card = S.card at hsp
            omega
          have ht3 : 3 ≤ t := by omega
          let eqR := R.equivFin
          refine ⟨fun ⟨f, hfS⟩ =>
            if h1 : f = a ∨ f = b then ⟨0, by omega⟩
            else if h2 : f = c ∨ f = d then ⟨1, by omega⟩
            else ⟨2 + (eqR ⟨f, mem_sdiff.mpr ⟨hfS, by
              intro hf4; simp only [mem_insert, mem_singleton] at hf4
              rcases hf4 with rfl | rfl | rfl | rfl
              · exact h1 (Or.inl rfl)
              · exact h1 (Or.inr rfl)
              · exact h2 (Or.inl rfl)
              · exact h2 (Or.inr rfl)⟩⟩).1, by
              have hltR := (eqR ⟨f, mem_sdiff.mpr ⟨hfS, by
                intro hf4; simp only [mem_insert, mem_singleton] at hf4
                rcases hf4 with rfl | rfl | rfl | rfl
                · exact h1 (Or.inl rfl)
                · exact h1 (Or.inr rfl)
                · exact h2 (Or.inl rfl)
                · exact h2 (Or.inr rfl)⟩⟩).2
              omega⟩, ?_⟩
          intro ⟨f₁, hf1⟩ ⟨f₂, hf2⟩ hne hinter
          dsimp only at hne hinter ⊢
          by_cases h1ab : f₁ = a ∨ f₁ = b <;> by_cases h2ab : f₂ = a ∨ f₂ = b
          · exfalso
            rcases h1ab with rfl | rfl <;> rcases h2ab with rfl | rfl
            · exact hne rfl
            · exact hdisj_ab hinter
            · rw [inter_comm] at hinter; exact hdisj_ab hinter
            · exact hne rfl
          · simp only [h1ab, h2ab, ↓reduceDIte]
            split_ifs <;> intro heq <;> have hval := congrArg Fin.val heq <;> dsimp only at hval <;> omega
          · simp only [h1ab, h2ab, ↓reduceDIte]
            split_ifs <;> intro heq <;> have hval := congrArg Fin.val heq <;> dsimp only at hval <;> omega
          · simp only [h1ab, h2ab, ↓reduceDIte]
            by_cases h1cd : f₁ = c ∨ f₁ = d <;> by_cases h2cd : f₂ = c ∨ f₂ = d
            · exfalso
              rcases h1cd with rfl | rfl <;> rcases h2cd with rfl | rfl
              · exact hne rfl
              · exact hdisj_cd hinter
              · rw [inter_comm] at hinter; exact hdisj_cd hinter
              · exact hne rfl
            · simp only [h1cd, h2cd, ↓reduceDIte]
              intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
            · simp only [h1cd, h2cd, ↓reduceDIte]
              intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
            · simp only [h1cd, h2cd, ↓reduceDIte]
              intro heq
              have hval := congrArg Fin.val heq
              dsimp only at hval
              have hfin : eqR ⟨f₁, mem_sdiff.mpr ⟨hf1, by
                intro hf4; simp only [mem_insert, mem_singleton] at hf4
                rcases hf4 with rfl | rfl | rfl | rfl
                · exact h1ab (Or.inl rfl)
                · exact h1ab (Or.inr rfl)
                · exact h1cd (Or.inl rfl)
                · exact h1cd (Or.inr rfl)⟩⟩ =
                  eqR ⟨f₂, mem_sdiff.mpr ⟨hf2, by
                    intro hf4; simp only [mem_insert, mem_singleton] at hf4
                    rcases hf4 with rfl | rfl | rfl | rfl
                    · exact h2ab (Or.inl rfl)
                    · exact h2ab (Or.inr rfl)
                    · exact h2cd (Or.inl rfl)
                    · exact h2cd (Or.inr rfl)⟩⟩ := Fin.ext (by omega)
              exact hne (congrArg Subtype.val (eqR.injective hfin))
    · -- `S.erase a` is a `t`-clique, contradicting `(t - 1)`-colorability of `S.erase a`!
      exfalso
      have hclique : ∀ x ∈ S.erase a, ∀ y ∈ S.erase a, x ≠ y → (x ∩ y).Nonempty := by
        intro x hx y hy hxy
        by_contra hnot
        exact hpair2 ⟨x, hx, y, hy, hxy, hnot⟩
      have hle := card_le_of_pairwise_intersecting (Subset.refl (S.erase a)) hclique (hdel a haS)
      rw [card_erase_of_mem haS, hcard] at hle
      omega
  · -- `S` itself is a `(t + 1)`-clique, so `S.erase e` is a `t`-clique, contradicting `hdel`!
    exfalso
    obtain ⟨e₀, he0S⟩ := card_pos.mp (by omega : 0 < S.card)
    have hclique : ∀ x ∈ S.erase e₀, ∀ y ∈ S.erase e₀, x ≠ y → (x ∩ y).Nonempty := by
      intro x hx y hy hxy
      by_contra hnot
      exact hpair1 ⟨x, mem_of_mem_erase hx, y, mem_of_mem_erase hy, hxy, hnot⟩
    have hle := card_le_of_pairwise_intersecting (Subset.refl (S.erase e₀)) hclique (hdel e₀ he0S)
    rw [card_erase_of_mem he0S, hcard] at hle
    omega

/-- **Universal All-`n` Fano Subplane Degree-Sum Law (`fano_sum_lineDegree_le`)**:
In ANY 3-uniform linear hypergraph `H` on `n` vertices containing a Fano subplane `F` on `U`
(`W := univ \ U`), setting `pureW := (H.edges \ F).filter (fun e => e ⊆ W)`:
`∑ ℓ ∈ F, H.lineDegree ℓ + 9 * pureW.card ≤ 42 + 3 * (n - 7).choose 2`. -/
theorem fano_sum_lineDegree_le [Fintype V] (H : LinearHypergraph V)
    (h3 : ∀ e ∈ H.edges, e.card = 3)
    {U : Finset V} {F : Finset (Finset V)} (hF : IsFanoSubplane H U F) :
    (∑ ℓ ∈ F, H.lineDegree ℓ) + 9 * ((H.edges \ F).filter (fun e => e ⊆ (univ : Finset V) \ U)).card ≤
      42 + 3 * (Fintype.card V - 7).choose 2 := by
  let W := (univ : Finset V) \ U
  have hWcard : W.card = Fintype.card V - 7 := by rw [card_compl_finset, hF.1]
  let E' := H.edges \ F
  let E'_act := E'.filter (fun e => (e ∩ U).Nonempty)
  let pureW := E'.filter (fun e => e ⊆ W)
  have hdisj_ap : Disjoint E'_act pureW := by
    rw [disjoint_left]
    intro e hact hpure
    rcases (mem_filter.mp hact).2 with ⟨u, hu⟩
    rw [mem_inter] at hu
    exact (mem_sdiff.mp ((mem_filter.mp hpure).2 hu.1)).2 hu.2
  have hpair_pack : E'_act.card + 3 * pureW.card ≤ (Fintype.card V - 7).choose 2 := by
    let P := E'_act ∪ pureW
    have hdisj_pairs : (P : Set (Finset V)).PairwiseDisjoint (fun e => (e ∩ W).powersetCard 2) := by
      intro e₁ h1 e₂ h2 hne
      have h1H : e₁ ∈ H.edges := by
        rcases mem_union.mp h1 with ha | hp
        · exact (mem_sdiff.mp (mem_filter.mp ha).1).1
        · exact (mem_sdiff.mp (mem_filter.mp hp).1).1
      have h2H : e₂ ∈ H.edges := by
        rcases mem_union.mp h2 with ha | hp
        · exact (mem_sdiff.mp (mem_filter.mp ha).1).1
        · exact (mem_sdiff.mp (mem_filter.mp hp).1).1
      exact Disjoint.mono (powersetCard_mono inter_subset_left)
        (powersetCard_mono inter_subset_left) (H.disjoint_powersetCard_two h1H h2H hne)
    have hsub_W2 : P.biUnion (fun e => (e ∩ W).powersetCard 2) ⊆ W.powersetCard 2 := by
      intro p hp
      rcases mem_biUnion.mp hp with ⟨e, _, hpe⟩
      exact powersetCard_mono inter_subset_right hpe
    have hsum_act : ∑ e ∈ E'_act, ((e ∩ W).powersetCard 2).card = E'_act.card := by
      calc ∑ e ∈ E'_act, ((e ∩ W).powersetCard 2).card
          = ∑ _e ∈ E'_act, 1 := by
            refine sum_congr rfl fun e he => ?_
            rw [mem_filter] at he
            have h1U : (e ∩ U).card = 1 :=
              le_antisymm (hF.outside_inter_le_one he.1) (card_pos.mpr he.2)
            have h2W : (e ∩ W).card = 2 := by
              have hsp := card_sdiff_add_card_inter e U
              have heq_W : e ∩ W = e \ U := by ext x; simp [W]
              rw [heq_W]; have := h3 e (mem_sdiff.mp he.1).1; omega
            rw [card_powersetCard, h2W]; decide
        _ = E'_act.card := by simp
    have hsum_pure : ∑ e ∈ pureW, ((e ∩ W).powersetCard 2).card = 3 * pureW.card := by
      calc ∑ e ∈ pureW, ((e ∩ W).powersetCard 2).card
          = ∑ _e ∈ pureW, 3 := by
            refine sum_congr rfl fun e he => ?_
            rw [mem_filter] at he
            have heW : e ∩ W = e := inter_eq_left.mpr he.2
            rw [card_powersetCard, heW, h3 e (mem_sdiff.mp he.1).1]; decide
        _ = pureW.card * 3 := by simp
        _ = 3 * pureW.card := Nat.mul_comm _ _
    calc E'_act.card + 3 * pureW.card
        = (∑ e ∈ E'_act, ((e ∩ W).powersetCard 2).card) +
          (∑ e ∈ pureW, ((e ∩ W).powersetCard 2).card) := by rw [hsum_act, hsum_pure]
      _ = ∑ e ∈ P, ((e ∩ W).powersetCard 2).card := (sum_union hdisj_ap).symm
      _ = (P.biUnion (fun e => (e ∩ W).powersetCard 2)).card := (card_biUnion hdisj_pairs).symm
      _ ≤ (W.powersetCard 2).card := card_le_card hsub_W2
      _ = (Fintype.card V - 7).choose 2 := by rw [card_powersetCard, hWcard]
  have hsum_U : ∑ u ∈ U, (E'.filter (fun e => u ∈ e)).card = E'_act.card := by
    have hdisj_U : (U : Set V).PairwiseDisjoint (fun u => E'.filter (fun e => u ∈ e)) := by
      intro u₁ hu1 u₂ hu2 hne
      rw [Function.onFun, disjoint_left]
      intro e he1 he2; rw [mem_filter] at he1 he2
      have hsub : ({u₁, u₂} : Finset V) ⊆ e ∩ U := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨he1.2, hu1⟩
        · exact mem_inter.mpr ⟨he2.2, hu2⟩
      have h2 : 2 ≤ (e ∩ U).card := card_pair hne ▸ card_le_card hsub
      have h1 := hF.outside_inter_le_one he1.1
      omega
    rw [← card_biUnion hdisj_U]
    congr 1; ext e
    simp only [E'_act, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨u, huU, heE', hue⟩; exact ⟨heE', ⟨u, mem_inter.mpr ⟨hue, huU⟩⟩⟩
    · rintro ⟨heE', ⟨u, hu⟩⟩; rw [mem_inter] at hu; exact ⟨u, hu.2, heE', hu.1⟩
  have hdeg_ℓ : ∀ ℓ ∈ F, H.lineDegree ℓ ≤ 6 + ∑ u ∈ ℓ, (E'.filter (fun e => u ∈ e)).card := by
    intro ℓ hℓF
    have hsub : (H.edges.erase ℓ).filter (fun f => (ℓ ∩ f).Nonempty) ⊆
        (F.erase ℓ) ∪ ℓ.biUnion (fun u => E'.filter (fun e => u ∈ e)) := by
      intro f hf
      rcases mem_filter.mp hf with ⟨hfer, ⟨u, hu⟩⟩
      rw [mem_erase] at hfer; rw [mem_inter] at hu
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
  have hdouble : ∑ ℓ ∈ F, ∑ u ∈ ℓ, (E'.filter (fun e => u ∈ e)).card =
      3 * ∑ u ∈ U, (E'.filter (fun e => u ∈ e)).card := by
    have h1 : ∑ ℓ ∈ F, ∑ u ∈ ℓ, (E'.filter (fun e => u ∈ e)).card =
        ∑ ℓ ∈ F, ∑ u ∈ U, if u ∈ ℓ then (E'.filter (fun e => u ∈ e)).card else 0 := by
      refine sum_congr rfl fun ℓ hℓF => ?_
      rw [← sum_filter]; congr 1; ext u; simp only [mem_filter]
      exact ⟨fun huℓ => ⟨(hF.2.2.2 ℓ hℓF).1 huℓ, huℓ⟩, fun h => h.2⟩
    rw [h1, sum_comm, mul_sum]
    refine sum_congr rfl fun u huU => ?_
    rw [← sum_filter, sum_const, hF.vertex_degree_three huU, smul_eq_mul]
  have htot : ∑ ℓ ∈ F, H.lineDegree ℓ ≤ 42 + 3 * E'_act.card := by
    calc ∑ ℓ ∈ F, H.lineDegree ℓ
        ≤ ∑ ℓ ∈ F, (6 + ∑ u ∈ ℓ, (E'.filter (fun e => u ∈ e)).card) := sum_le_sum hdeg_ℓ
      _ = (∑ _ℓ ∈ F, 6) + ∑ ℓ ∈ F, ∑ u ∈ ℓ, (E'.filter (fun e => u ∈ e)).card := sum_add_distrib
      _ = 42 + 3 * E'_act.card := by simp [hF.2.2.1, hdouble, hsum_U]
  change (∑ ℓ ∈ F, H.lineDegree ℓ) + 9 * pureW.card ≤ 42 + 3 * (Fintype.card V - 7).choose 2
  omega

/-- Immediate Fano degree obstruction at `n = 11`: `∃ ℓ ∈ F, H.lineDegree ℓ ≤ 8 < 11`. -/
theorem exists_fano_triple_lineDegree_le_8_n11 [Fintype V] (H : LinearHypergraph V)
    (hn11 : Fintype.card V = 11) (h3 : ∀ e ∈ H.edges, e.card = 3)
    {U : Finset V} {F : Finset (Finset V)} (hF : IsFanoSubplane H U F) :
    ∃ ℓ ∈ F, H.lineDegree ℓ ≤ 8 := by
  have hsum := fano_sum_lineDegree_le H h3 hF
  rw [hn11] at hsum
  have hch : (11 - 7).choose 2 = 6 := by decide
  rw [hch] at hsum
  by_contra hall
  have hge : 63 ≤ ∑ ℓ ∈ F, H.lineDegree ℓ := by
    calc 63 = ∑ _ℓ ∈ F, 9 := by simp [hF.2.2.1]
      _ ≤ ∑ ℓ ∈ F, H.lineDegree ℓ := sum_le_sum fun ℓ hℓF => by
          by_contra hlt; exact hall ⟨ℓ, hℓF, by omega⟩
  omega

/-- Immediate Fano degree obstruction at `n = 12`: `∃ ℓ ∈ F, H.lineDegree ℓ ≤ 10 < 12`. -/
theorem exists_fano_triple_lineDegree_le_10_n12 [Fintype V] (H : LinearHypergraph V)
    (hn12 : Fintype.card V = 12) (h3 : ∀ e ∈ H.edges, e.card = 3)
    {U : Finset V} {F : Finset (Finset V)} (hF : IsFanoSubplane H U F) :
    ∃ ℓ ∈ F, H.lineDegree ℓ ≤ 10 := by
  have hsum := fano_sum_lineDegree_le H h3 hF
  rw [hn12] at hsum
  have hch : (12 - 7).choose 2 = 10 := by decide
  rw [hch] at hsum
  by_contra hall
  have hge : 77 ≤ ∑ ℓ ∈ F, H.lineDegree ℓ := by
    calc 77 = ∑ _ℓ ∈ F, 11 := by simp [hF.2.2.1]
      _ ≤ ∑ ℓ ∈ F, H.lineDegree ℓ := sum_le_sum fun ℓ hℓF => by
          by_contra hlt; exact hall ⟨ℓ, hℓF, by omega⟩
  omega

/-- Sharp `n = 14` Fano dichotomy: whenever a 3-uniform linear hypergraph on `14` vertices
contains a Fano subplane `F` on `U` AND at least one pure-`W` triple `e ⊆ univ \ U`, some Fano
triple has degree `≤ 13 < 14`. -/
theorem exists_fano_triple_lineDegree_le_13_n14_of_pureW [Fintype V] (H : LinearHypergraph V)
    (hn14 : Fintype.card V = 14) (h3 : ∀ e ∈ H.edges, e.card = 3)
    {U : Finset V} {F : Finset (Finset V)} (hF : IsFanoSubplane H U F)
    {e₀ : Finset V} (he0 : e₀ ∈ H.edges) (he0W : e₀ ⊆ (univ : Finset V) \ U) :
    ∃ ℓ ∈ F, H.lineDegree ℓ ≤ 13 := by
  have hsum := fano_sum_lineDegree_le H h3 hF
  rw [hn14] at hsum
  have hch : (14 - 7).choose 2 = 21 := by decide
  rw [hch] at hsum
  have he0_notF : e₀ ∉ F := by
    intro he0F
    obtain ⟨x, hxe0⟩ := card_pos.mp (by rw [h3 e₀ he0]; omega)
    exact (mem_sdiff.mp (he0W hxe0)).2 ((hF.2.2.2 e₀ he0F).1 hxe0)
  have hpure_pos : 1 ≤ ((H.edges \ F).filter (fun e => e ⊆ (univ : Finset V) \ U)).card :=
    card_pos.mpr ⟨e₀, mem_filter.mpr ⟨mem_sdiff.mpr ⟨he0, he0_notF⟩, he0W⟩⟩
  by_contra hall
  have hge : 98 ≤ ∑ ℓ ∈ F, H.lineDegree ℓ := by
    calc 98 = ∑ _ℓ ∈ F, 14 := by simp [hF.2.2.1]
      _ ≤ ∑ ℓ ∈ F, H.lineDegree ℓ := sum_le_sum fun ℓ hℓF => by
          by_contra hlt; exact hall ⟨ℓ, hℓF, by omega⟩
  omega

/-- Pure-`W` elimination at `n = 14`: if `H` is 3-uniform on `14` vertices containing a Fano
subplane `F` on `U`, then EVERY triple `e ⊆ univ \ U` satisfies `H.lineDegree e ≤ 12 < 14`. -/
theorem fano_pureW_lineDegree_le_12_n14 [Fintype V] (H : LinearHypergraph V)
    (hn14 : Fintype.card V = 14) (h3 : ∀ e ∈ H.edges, e.card = 3)
    {U : Finset V} {F : Finset (Finset V)} (hF : IsFanoSubplane H U F)
    {e : Finset V} (he : e ∈ H.edges) (heW : e ⊆ (univ : Finset V) \ U) :
    H.lineDegree e ≤ 12 := by
  let W := (univ : Finset V) \ U
  have hW7 : W.card = 7 := by rw [card_compl_finset, hn14, hF.1]
  let E' := H.edges \ F
  have hsub_N : (H.edges.erase e).filter (fun f => (e ∩ f).Nonempty) ⊆
      e.biUnion (fun w => (E'.erase e).filter (fun f => w ∈ f)) := by
    intro f hf
    rcases mem_filter.mp hf with ⟨hfer, ⟨w, hw⟩⟩
    rw [mem_erase] at hfer; rw [mem_inter] at hw
    have hfNotF : f ∉ F := fun hfF =>
      (mem_sdiff.mp (heW hw.1)).2 ((hF.2.2.2 f hfF).1 hw.2)
    exact mem_biUnion.mpr ⟨w, hw.1,
      mem_filter.mpr ⟨mem_erase.mpr ⟨hfer.1, mem_sdiff.mpr ⟨hfer.2, hfNotF⟩⟩, hw.2⟩⟩
  have hper_w : ∀ w ∈ e, ((E'.erase e).filter (fun f => w ∈ f)).card ≤ 4 := by
    intro w hwe
    let Ew := (E'.erase e).filter (fun f => w ∈ f)
    have hmeet : ∀ f ∈ Ew, ((f.erase w) ∩ (W \ e)).Nonempty := by
      intro f hfEw
      rcases mem_filter.mp hfEw with ⟨hfer, hwf⟩
      have hfE' : f ∈ E' := mem_of_mem_erase hfer
      have hfe_ne : f ≠ e := (mem_erase.mp hfer).1
      have hfH : f ∈ H.edges := (mem_sdiff.mp hfE').1
      have hfU_le1 : (f ∩ U).card ≤ 1 := hF.outside_inter_le_one hfE'
      have hfW_ge2 : 2 ≤ (f ∩ W).card := by
        have hsp := card_sdiff_add_card_inter f U
        have heq_W : f ∩ W = f \ U := by ext z; simp [W]
        rw [heq_W]; have := h3 f hfH; omega
      have hfw_er : 1 ≤ ((f ∩ W).erase w).card := by
        by_cases hwin : w ∈ f ∩ W
        · rw [card_erase_of_mem hwin]; omega
        · rw [erase_eq_of_notMem hwin]; omega
      obtain ⟨z, hz⟩ := card_pos.mp hfw_er
      rcases mem_erase.mp hz with ⟨hzw, hzI⟩
      rcases mem_inter.mp hzI with ⟨hzf, hzW⟩
      have hz_not_e : z ∉ e := fun hze =>
        hfe_ne (H.unique_edge_of_pair hzw hfH he hzf hwf hze hwe)
      exact ⟨z, mem_inter.mpr ⟨mem_erase.mpr ⟨hzw, hzf⟩, mem_sdiff.mpr ⟨hzW, hz_not_e⟩⟩⟩
    have hdisj : (Ew : Set (Finset V)).PairwiseDisjoint (fun f => (f.erase w) ∩ (W \ e)) := by
      intro f₁ h1 f₂ h2 hne
      rw [mem_coe, mem_filter] at h1 h2
      rw [Function.onFun, disjoint_left]
      intro z hz1 hz2; rw [mem_inter, mem_erase] at hz1 hz2
      exact hne (H.unique_edge_of_pair hz1.1.1.symm
        (mem_sdiff.mp (mem_of_mem_erase h1.1)).1
        (mem_sdiff.mp (mem_of_mem_erase h2.1)).1
        h1.2 hz1.1.2 h2.2 hz2.1.2)
    have hsub_We : Ew.biUnion (fun f => (f.erase w) ∩ (W \ e)) ⊆ W \ e := by
      intro z hz; rcases mem_biUnion.mp hz with ⟨_, _, hzI⟩; exact (mem_inter.mp hzI).2
    have hWe4 : (W \ e).card = 4 := by
      have hsp := card_sdiff_add_card_eq_card (heW : e ⊆ W)
      change (W \ e).card + e.card = W.card at hsp
      have := h3 e he
      omega
    calc Ew.card = ∑ _f ∈ Ew, 1 := by simp
      _ ≤ ∑ f ∈ Ew, ((f.erase w) ∩ (W \ e)).card := sum_le_sum fun f hf => card_pos.mpr (hmeet f hf)
      _ = (Ew.biUnion (fun f => (f.erase w) ∩ (W \ e))).card := (card_biUnion hdisj).symm
      _ ≤ (W \ e).card := card_le_card hsub_We
      _ = 4 := hWe4
  calc H.lineDegree e
      ≤ (e.biUnion (fun w => (E'.erase e).filter (fun f => w ∈ f))).card := card_le_card hsub_N
    _ ≤ ∑ w ∈ e, ((E'.erase e).filter (fun f => w ∈ f)).card := card_biUnion_le
    _ ≤ ∑ _w ∈ e, 4 := sum_le_sum hper_w
    _ = 12 := by simp [h3 e he]

end ThreeUniformBeyond10

/-! ### 3. Theorem 2A: All-Odd-$k \ge 3$ Phase-Transition & Gap-Width Theorems + $k = 7$ Boundary -/

section Theorem2ABoundary

/-- Complete all-odd-`(n, k)` Class-1 gap theorem: for EVERY odd `k ≥ 3` and EVERY odd `n` with
`k < n ≤ k * (k - 2) + 2`, `χ'(H_{n, k}) = n - 1`. -/
theorem chiPrime_Hnk_odd_gap_all {n k : ℕ} (hodd_n : Odd n) (hodd_k : Odd k)
    (hk3 : 3 ≤ k) (hkn : k < n) (hle : n ≤ k * (k - 2) + 2) :
    chiPrime (Hnk n k (by omega) (le_of_lt hkn)) = n - 1 := by
  rw [chiPrime_Hnk (by omega) (by omega) (le_of_lt hkn)]
  have hne : k ≠ n := by omega
  have heven_sub : ¬ Odd (n - k) := by
    rw [Nat.not_odd_iff_even]
    rcases hodd_n with ⟨a, rfl⟩
    rcases hodd_k with ⟨b, rfl⟩
    exact ⟨a - b, by omega⟩
  have hnot_gt : ¬ (k * (k - 2) + 3 ≤ n) := by omega
  simp [hne, heven_sub, hnot_gt]

theorem k_lt_quad_add_two {k : ℕ} (hk3 : 3 ≤ k) : k < k * (k - 2) + 2 := by
  have h1 : 1 ≤ k - 2 := by omega
  have hle : k ≤ k * (k - 2) := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * (k - 2) := Nat.mul_le_mul_left k h1
  omega

/-- **Sharp Top of the Odd Quadratic Gap (`chiPrime_Hnk_odd_gap_max`)**: For EVERY odd `k ≥ 3`,
setting `n_max(k) := k * (k - 2) + 2` (odd, `> k`), `χ'(H_{n_max(k), k}) = k * (k - 2) + 1`. -/
theorem chiPrime_Hnk_odd_gap_max {k : ℕ} (hodd_k : Odd k) (hk3 : 3 ≤ k) :
    chiPrime (Hnk (k * (k - 2) + 2) k (by omega) (le_of_lt (k_lt_quad_add_two hk3))) =
      k * (k - 2) + 1 := by
  have hodd_n : Odd (k * (k - 2) + 2) := by
    rcases hodd_k with ⟨m, rfl⟩
    refine ⟨2 * m * m, ?_⟩
    have hsub : 2 * m + 1 - 2 = 2 * m - 1 := by omega
    have hm2 : 1 ≤ 2 * m := by omega
    rw [hsub]
    zify [hm2]
    ring
  have hkn : k < k * (k - 2) + 2 := k_lt_quad_add_two hk3
  have h := chiPrime_Hnk_odd_gap_all hodd_n hodd_k hk3 hkn le_rfl
  simpa using h

/-- **Sharp Phase-Transition Jump (`chiPrime_Hnk_odd_jump_min`)**: For EVERY odd `k ≥ 3`,
at the very next odd order `n_jump(k) := k * (k - 2) + 4`, `χ'(H_{n_jump(k), k}) = k * (k - 2) + 4`. -/
theorem chiPrime_Hnk_odd_jump_min {k : ℕ} (hodd_k : Odd k) (hk3 : 3 ≤ k) :
    chiPrime (Hnk (k * (k - 2) + 4) k (by omega) (by have := k_lt_quad_add_two hk3; omega)) =
      k * (k - 2) + 4 := by
  have hodd_n : Odd (k * (k - 2) + 4) := by
    rcases hodd_k with ⟨m, rfl⟩
    refine ⟨2 * m * m + 1, ?_⟩
    have hsub : 2 * m + 1 - 2 = 2 * m - 1 := by omega
    have hm2 : 1 ≤ 2 * m := by omega
    rw [hsub]
    zify [hm2]
    ring
  have hkn : k < k * (k - 2) + 4 := by have := k_lt_quad_add_two hk3; omega
  rw [chiPrime_Hnk (by omega) (by omega) (le_of_lt hkn)]
  have hne : k ≠ k * (k - 2) + 4 := by omega
  have hgt : k * (k - 2) + 3 ≤ k * (k - 2) + 4 := by omega
  simp [hne, hodd_n, hodd_k, hgt]

/-- **Universal `+3` Boundary Discontinuity (`chiPrime_Hnk_odd_boundary_jump_three`)**: For EVERY
odd `k ≥ 3`, increasing odd `n` by `2` from `k(k-2)+2` to `k(k-2)+4` increases `χ'(H_{n, k})` by
exactly `3`! -/
theorem chiPrime_Hnk_odd_boundary_jump_three {k : ℕ} (hodd_k : Odd k) (hk3 : 3 ≤ k) :
    chiPrime (Hnk (k * (k - 2) + 4) k (by omega) (by have := k_lt_quad_add_two hk3; omega)) -
      chiPrime (Hnk (k * (k - 2) + 2) k (by omega) (le_of_lt (k_lt_quad_add_two hk3))) = 3 := by
  rw [chiPrime_Hnk_odd_jump_min hodd_k hk3, chiPrime_Hnk_odd_gap_max hodd_k hk3]
  omega

/-- Exact quadratic count of odd `n` strictly inside the KPS (2023) open gap
`2 * k + 1 ≤ n ≤ k * (k - 2) + 2` for every odd `k ≥ 3`:
`|{n odd | 2k + 1 ≤ n ≤ k(k - 2) + 2}| = (k - 3) * (k - 1) / 2`. -/
theorem kps_odd_gap_card {k : ℕ} (hodd_k : Odd k) (hk3 : 3 ≤ k) :
    ((Finset.Icc (2 * k + 1) (k * (k - 2) + 2)).filter Odd).card = (k - 3) * (k - 1) / 2 := by
  rcases hodd_k with ⟨m, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  have hlo : 2 * (2 * (s + 1) + 1) + 1 = 4 * s + 7 := by ring
  have hhi : (2 * (s + 1) + 1) * (2 * (s + 1) + 1 - 2) + 2 = 4 * s * s + 8 * s + 5 := by
    have hsub : 2 * (s + 1) + 1 - 2 = 2 * s + 1 := by omega
    rw [hsub]; ring
  have hrhs : (2 * (s + 1) + 1 - 3) * (2 * (s + 1) + 1 - 1) / 2 = 2 * s * (s + 1) := by
    have h1 : 2 * (s + 1) + 1 - 3 = 2 * s := by omega
    have h2 : 2 * (s + 1) + 1 - 1 = 2 * (s + 1) := by omega
    rw [h1, h2]
    have hring : 2 * s * (2 * (s + 1)) = 2 * (2 * s * (s + 1)) := by ring
    rw [hring, Nat.mul_div_right _ (by omega : 0 < 2)]
  rw [hlo, hhi, hrhs]
  symm
  rw [← card_range (2 * s * (s + 1))]
  apply card_bij (fun i _ => 4 * s + 7 + 2 * i)
  · intro i hi
    rw [mem_range] at hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, ⟨2 * s + 3 + i, by ring⟩⟩
    have h4 : 2 * (2 * s * (s + 1)) = 4 * s * s + 4 * s := by ring
    omega
  · intro i₁ _ i₂ _ h; omega
  · intro n hn
    rw [mem_filter, mem_Icc] at hn
    rcases hn.2 with ⟨t, rfl⟩
    refine ⟨t - (2 * s + 3), mem_range.mpr ?_, by omega⟩
    have h4 : 2 * (2 * s * (s + 1)) = 4 * s * s + 4 * s := by ring
    omega

/-- Concrete `k = 7` top of the 12-case quadratic gap (`7 * 5 + 2 = 37`): `χ'(H_{37, 7}) = 36`. -/
theorem chiPrime_Hnk_37_7 : chiPrime (Hnk 37 7 (by decide) (by decide)) = 36 :=
  chiPrime_Hnk_odd_gap_max (k := 7) ⟨3, rfl⟩ (by decide)

/-- Concrete `k = 7` sharp +3 phase transition (`7 * 5 + 4 = 39`): `χ'(H_{39, 7}) = 39`. -/
theorem chiPrime_Hnk_39_7 : chiPrime (Hnk 39 7 (by decide) (by decide)) = 39 :=
  chiPrime_Hnk_odd_jump_min (k := 7) ⟨3, rfl⟩ (by decide)

end Theorem2ABoundary

/-! ### 4. Theorem 2B: Exact-Margin Dominance Over KPS Theorem 18 & Arbitrary-Margin Infinite Family -/

section Theorem2BInfiniteFamily

variable {V : Type*} [DecidableEq V]

/-- Even-sized blocks of size `≥ 4` (`{e ∈ E_{≥ 3} | Even |e|}`). -/
def LinearHypergraph.evenLargeEdges (H : LinearHypergraph V) : Finset (Finset V) :=
  H.edges.filter (fun e => 3 ≤ e.card ∧ Even e.card)

/-- **Exact Dominance Identity (`odd_block_dominates_kps18_by_even_count`)**: Theorem 2B's threshold
is strictly sharper than KPS (SAT 2023) Theorem 18 by **exact margin `H.evenLargeEdges.card`**. -/
theorem odd_block_dominates_kps18_by_even_count (H : LinearHypergraph V) :
    ((∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.oddLargeEdges.card + 2) +
        H.evenLargeEdges.card =
      (∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.largeEdges.card + 2 := by
  have hdisj : Disjoint H.oddLargeEdges H.evenLargeEdges := by
    rw [disjoint_left]
    intro e ho he
    rw [LinearHypergraph.oddLargeEdges, mem_filter] at ho
    rw [LinearHypergraph.evenLargeEdges, mem_filter] at he
    exact (Nat.not_even_iff_odd.mpr ho.2.2) he.2.2
  have hunion : H.oddLargeEdges ∪ H.evenLargeEdges = H.largeEdges := by
    ext e
    simp only [LinearHypergraph.oddLargeEdges, LinearHypergraph.evenLargeEdges,
      LinearHypergraph.largeEdges, mem_union, mem_filter]
    constructor
    · rintro (⟨heH, h3, _⟩ | ⟨heH, h3, _⟩) <;> exact ⟨heH, h3⟩
    · intro ⟨heH, h3⟩
      rcases Nat.even_or_odd e.card with hev | hod
      · exact Or.inr ⟨heH, h3, hev⟩
      · exact Or.inl ⟨heH, h3, hod⟩
  have hcard : H.oddLargeEdges.card + H.evenLargeEdges.card = H.largeEdges.card := by
    rw [← card_union_of_disjoint hdisj, hunion]
  omega

/-- Family of `m` pairwise-disjoint 4-blocks `{4i, 4i + 1, 4i + 2, 4i + 3}` inside `Fin n`
whenever `4 * m ≤ n`. -/
def disjoint4Blocks (m n : ℕ) (h4m : 4 * m ≤ n) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin m)).image fun i =>
    ({⟨4 * i.1, by omega⟩, ⟨4 * i.1 + 1, by omega⟩,
      ⟨4 * i.1 + 2, by omega⟩, ⟨4 * i.1 + 3, by omega⟩} : Finset (Fin n))

theorem disjoint4Blocks_card_mem {m n : ℕ} (h4m : 4 * m ≤ n) {e : Finset (Fin n)}
    (he : e ∈ disjoint4Blocks m n h4m) : e.card = 4 := by
  rcases mem_image.mp he with ⟨i, _, rfl⟩
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]

theorem disjoint4Blocks_pairwise_disjoint {m n : ℕ} (h4m : 4 * m ≤ n)
    {e f : Finset (Fin n)} (he : e ∈ disjoint4Blocks m n h4m)
    (hf : f ∈ disjoint4Blocks m n h4m) (hne : e ≠ f) : (e ∩ f).card ≤ 1 := by
  rcases mem_image.mp he with ⟨i, _, rfl⟩
  rcases mem_image.mp hf with ⟨j, _, rfl⟩
  have hij : i ≠ j := fun h => hne (by subst h; rfl)
  have hval_ne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hemp :
      (({⟨4 * i.1, by omega⟩, ⟨4 * i.1 + 1, by omega⟩,
         ⟨4 * i.1 + 2, by omega⟩, ⟨4 * i.1 + 3, by omega⟩} : Finset (Fin n)) ∩
       ({⟨4 * j.1, by omega⟩, ⟨4 * j.1 + 1, by omega⟩,
         ⟨4 * j.1 + 2, by omega⟩, ⟨4 * j.1 + 3, by omega⟩} : Finset (Fin n))) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_inter] at hx
    simp only [mem_insert, mem_singleton, Fin.ext_iff] at hx
    omega
  rw [hemp, card_empty]
  omega

theorem card_disjoint4Blocks {m n : ℕ} (h4m : 4 * m ≤ n) :
    (disjoint4Blocks m n h4m).card = m := by
  unfold disjoint4Blocks
  rw [card_image_of_injOn]
  · simp
  · intro i _ j _ heq
    dsimp only at heq
    have hmem : (⟨4 * i.1, by omega⟩ : Fin n) ∈
        ({⟨4 * j.1, by omega⟩, ⟨4 * j.1 + 1, by omega⟩,
          ⟨4 * j.1 + 2, by omega⟩, ⟨4 * j.1 + 3, by omega⟩} : Finset (Fin n)) := by
      rw [← heq]; simp
    simp only [mem_insert, mem_singleton, Fin.ext_iff] at hmem
    exact Fin.ext (by omega)

/-- Pair-covering linear space on `Fin n` with `m` pairwise-disjoint 4-blocks (`4 * m ≤ n`) and
all remaining uncovered 2-edges (generalizing `H_{19, 4 ⊔ 4}` at `m = 2, n = 19` to all `m ≥ 2`). -/
def disjoint4BlocksSpace (m n : ℕ) (h4m : 4 * m ≤ n) : LinearHypergraph (Fin n) :=
  completeLinearSpace (disjoint4Blocks m n h4m)
    (fun e he => by rw [disjoint4Blocks_card_mem h4m he]; decide)
    (fun e he f hf hne => disjoint4Blocks_pairwise_disjoint h4m he hf hne)

/-- **Infinite Arbitrary-Margin Separation (`disjoint4BlocksSpace_thm2B_vs_kps18`)**:
For **every `m ≥ 2`** and **every odd `n ∈ [8m + 2, 9m + 1]`**, on `disjoint4BlocksSpace m n`:
1. Theorem 2B's threshold equals `8 * m + 2 ≤ n` and unconditionally certifies `¬ EdgeColorable H (n - 1)`
   (`n ≤ chiPrime H`);
2. KPS (2023) Theorem 18's threshold equals `9 * m + 2 > n` (failing on every such `(m, n)`, and
   dominated by exact margin `m`). -/
theorem disjoint4BlocksSpace_thm2B_vs_kps18 {m n : ℕ} (hm2 : 2 ≤ m) (hodd : Odd n)
    (hlo : 8 * m + 2 ≤ n) (hhi : n ≤ 9 * m + 1) :
    let H := disjoint4BlocksSpace m n (by omega)
    ((∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.oddLargeEdges.card + 2 = 8 * m + 2) ∧
    ((∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.largeEdges.card + 2 = 9 * m + 2) ∧
    n < (∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.largeEdges.card + 2 ∧
    ¬ EdgeColorable H (n - 1) ∧
    n ≤ chiPrime H := by
  intro H
  have hlarge : H.largeEdges = disjoint4Blocks m n (by omega) :=
    completeLinearSpace_largeEdges _ _ _
  have hodd_emp : H.oddLargeEdges = ∅ := by
    change (disjoint4BlocksSpace m n (by omega)).oddLargeEdges = ∅
    unfold disjoint4BlocksSpace
    rw [completeLinearSpace_oddLargeEdges, eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_filter] at he
    rw [disjoint4Blocks_card_mem (by omega) he.1] at he
    exact (Nat.not_odd_iff_even.mpr (by decide : Even 4)) he.2
  have hsum : ∑ e ∈ H.largeEdges, e.card * (e.card - 2) = 8 * m := by
    rw [hlarge]
    calc ∑ e ∈ disjoint4Blocks m n (by omega), e.card * (e.card - 2)
        = ∑ _e ∈ disjoint4Blocks m n (by omega), 8 := sum_congr rfl fun e he => by
            rw [disjoint4Blocks_card_mem (by omega) he]
      _ = (disjoint4Blocks m n (by omega)).card * 8 := by simp
      _ = m * 8 := by rw [card_disjoint4Blocks]
      _ = 8 * m := Nat.mul_comm _ _
  have hcardL : H.largeEdges.card = m := by rw [hlarge, card_disjoint4Blocks]
  have hcov : H.IsPairCovering := completeLinearSpace_isPairCovering _ _ _
  have hnot : ¬ EdgeColorable H (n - 1) := by
    apply odd_block_extremality_bound H hcov (Fintype.card_fin n) hodd (by omega)
    rw [hsum, hodd_emp, card_empty]
    omega
  have hge : n ≤ chiPrime H := by
    have hlt := (lt_chiPrime_iff H (n - 1)).mpr hnot
    omega
  refine ⟨?_, ?_, ?_, hnot, hge⟩
  · rw [hsum, hodd_emp, card_empty]
  · rw [hsum, hcardL]; omega
  · rw [hsum, hcardL]; omega

/-- Explicit unbounded-margin instantiation at `n = 8 * m + 3` (`m ≥ 2`): Theorem 2B certifies
`8 * m + 3 ≤ chiPrime`, while KPS Theorem 18 misses `n` by exact gap `m - 1 → ∞`! -/
theorem disjoint4BlocksSpace_arbitrary_margin {m : ℕ} (hm2 : 2 ≤ m) :
    let n := 8 * m + 3
    let H := disjoint4BlocksSpace m n (by omega)
    n ≤ chiPrime H ∧
    ((∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.largeEdges.card + 2) - n = m - 1 := by
  intro n H
  have hodd : Odd n := ⟨4 * m + 1, by dsimp [n]; ring⟩
  have h := disjoint4BlocksSpace_thm2B_vs_kps18 (m := m) (n := n) hm2 hodd (by dsimp [n]; omega)
    (by dsimp [n]; omega)
  exact ⟨h.2.2.2.2, by rw [h.2.1]; dsimp [n]; omega⟩

end Theorem2BInfiniteFamily

/-! ### 5. Theorem 3(1) Generalization: All-`k ≥ 3` Palette-Disjoint Two-Stage Obstruction -/

section TwoStageGeneralK

theorem k_le_of_overfull_bound {n k : ℕ} (hk3 : 3 ≤ k) (hbound : k * (k - 1) + 2 ≤ n) :
    k ≤ n := by
  have h2 : 2 ≤ k - 1 := by omega
  have hmul : k * 2 ≤ k * (k - 1) := Nat.mul_le_mul_left k h2
  omega

/-- Overfullness inequality for `K_n \ E(K_k)` (`k ≥ 3`, `Odd n`, `k * (k - 1) + 2 ≤ n`):
`(n - 1) * (n / 2) < n.choose 2 - k.choose 2`. -/
theorem kn_minus_kk_overfull {n k : ℕ} (hodd : Odd n) (hk3 : 3 ≤ k)
    (hbound : k * (k - 1) + 2 ≤ n) :
    (n - 1) * (n / 2) < n.choose 2 - k.choose 2 := by
  have hk_le_n : k ≤ n := k_le_of_overfull_bound hk3 hbound
  have h2n : 2 * n.choose 2 = n * (n - 1) := by
    have h := two_mul_choose_two_eq_bonus_add (m := n) (by omega)
    have h1 : n - 1 = (n - 2) + 1 := by omega
    rw [h, h1, Nat.mul_add, Nat.mul_one]
  have h2k : 2 * k.choose 2 = k * (k - 1) := by
    have h := two_mul_choose_two_eq_bonus_add (m := k) (by omega)
    have h1 : k - 1 = (k - 2) + 1 := by omega
    rw [h, h1, Nat.mul_add, Nat.mul_one]
  have hk_ch_le : k.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hk_le_n
  have h2_lhs : 2 * ((n - 1) * (n / 2)) = (n - 1) * (n - 1) := by
    rcases hodd with ⟨t, rfl⟩
    have hdiv : (2 * t + 1) / 2 = t := by omega
    have hsub : 2 * t + 1 - 1 = 2 * t := by omega
    rw [hdiv, hsub]; ring
  have h2_rhs : 2 * (n.choose 2 - k.choose 2) = n * (n - 1) - k * (k - 1) := by
    rw [Nat.mul_sub_left_distrib, h2n, h2k]
  have hdiff : (n - 1) * (n - 1) + (n - 1) = n * (n - 1) := by
    have hn1 : (n - 1) + 1 = n := by omega
    calc (n - 1) * (n - 1) + (n - 1) = ((n - 1) + 1) * (n - 1) := by ring
      _ = n * (n - 1) := by rw [hn1]
  have hstrict : 2 * ((n - 1) * (n / 2)) < 2 * (n.choose 2 - k.choose 2) := by
    rw [h2_lhs, h2_rhs]
    omega
  omega

/-- For **every `k ≥ 3`** and **every odd `n ≥ k * (k - 1) + 2`**, the 2-edge shadow
`K_n \ E(K_k)` of `H_{n, k}` is NOT `(n - 1)`-edge-colorable. -/
theorem not_edgeColorable_hnk_twoEdgeShadow_pred {n k : ℕ} (hodd : Odd n) (hk3 : 3 ≤ k)
    (hbound : k * (k - 1) + 2 ≤ n) :
    ¬ EdgeColorable (Hnk n k (by omega) (k_le_of_overfull_bound hk3 hbound)).twoEdgeShadow (n - 1) := by
  intro hc
  let G₂ := (Hnk n k (by omega) (k_le_of_overfull_bound hk3 hbound)).twoEdgeShadow
  have hG2_two : ∀ e ∈ G₂.edges, e.card = 2 := fun e he => (mem_filter.mp he).2
  have hG2_card : G₂.edges.card = n.choose 2 - k.choose 2 := by
    change (Hnk n k (by omega) (k_le_of_overfull_bound hk3 hbound)).twoEdges.card =
      n.choose 2 - k.choose 2
    rw [hnk_twoEdges_of_ge_three hk3 (k_le_of_overfull_bound hk3 hbound),
      card_hnkTwoEdges (k_le_of_overfull_bound hk3 hbound)]
  have hle := twoUniform_edgeColorable_card_le G₂ hG2_two hc
  rw [hG2_card, Fintype.card_fin] at hle
  have hov := kn_minus_kk_overfull hodd hk3 hbound
  omega

/-- Exact chromatic index `χ'(K_n \ E(K_k)) = n` for **every `k ≥ 3`** and **every odd
`n ≥ k * (k - 1) + 2`** (recovering Hoffman–Rodger 1992 Class-2 overfullness on `K_{k, 1, ..., 1}`). -/
theorem chiPrime_hnk_twoEdgeShadow_eq_n {n k : ℕ} (hodd : Odd n) (hk3 : 3 ≤ k)
    (hbound : k * (k - 1) + 2 ≤ n) :
    chiPrime (Hnk n k (by omega) (k_le_of_overfull_bound hk3 hbound)).twoEdgeShadow = n := by
  have hk_le_n := k_le_of_overfull_bound hk3 hbound
  apply chiPrime_eq_of_upper_and_lower
  · exact edgeColorable_restrict (filter_subset _ _)
      (edgeColorable_hnk_n (by omega) (by omega) hk_le_n)
  · exact not_edgeColorable_hnk_twoEdgeShadow_pred hodd hk3 hbound
  · omega

/-- **Generalized Theorem 3(1) (`two_stage_palette_disjoint_obstruction_general`)**:
For **every `k ≥ 3`** and **every odd `n ≥ k * (k - 1) + 2`**:
1. `χ'(E_{≥ 3}) + χ'(G_2) = 1 + n = n + 1 > n` on `H_{n, k}`;
2. Any palette-disjoint two-stage `c`-coloring of `H_{n, k}` requires `n + 1 ≤ c`;
3. No palette-disjoint two-stage `n`-coloring of `H_{n, k}` exists! -/
theorem two_stage_palette_disjoint_obstruction_general {n k : ℕ} (hodd : Odd n) (hk3 : 3 ≤ k)
    (hbound : k * (k - 1) + 2 ≤ n) :
    let H := Hnk n k (by omega) (k_le_of_overfull_bound hk3 hbound)
    chiPrime H.largeSubhypergraph + chiPrime H.twoEdgeShadow = n + 1 ∧
    (∀ {c : ℕ} (col : H.edges → Fin c),
      IsPaletteDisjointTwoStageColoring H c col → n + 1 ≤ c) ∧
    ¬ ∃ col : H.edges → Fin n, IsPaletteDisjointTwoStageColoring H n col := by
  intro H
  have hk_le_n := k_le_of_overfull_bound hk3 hbound
  have hlarge_1 : chiPrime H.largeSubhypergraph = 1 := by
    have hedges : H.largeSubhypergraph.edges = {blockFinset n k} :=
      hnk_largeEdges_of_ge_three hk3 hk_le_n
    apply chiPrime_eq_of_upper_and_lower
    · exact edgeColorable_mono (by rw [hedges, card_singleton]) (edgeColorable_card_edges _)
    · rw [Nat.sub_self, edgeColorable_zero_iff, hedges]
      exact singleton_ne_empty _
    · omega
  have htwo_n : chiPrime H.twoEdgeShadow = n := chiPrime_hnk_twoEdgeShadow_eq_n hodd hk3 hbound
  refine ⟨by omega, ?_, ?_⟩
  · intro c col hpd
    have hsum := chiPrime_add_le_of_paletteDisjoint H hpd
    omega
  · rintro ⟨col, hpd⟩
    have hsum := chiPrime_add_le_of_paletteDisjoint H hpd
    omega

end TwoStageGeneralK

end ErdosFaberLovasz
