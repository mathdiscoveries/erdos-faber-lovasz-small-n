/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Challenge Specification for `ErdosFaberLovasz`

Standalone, project-import-free specification of all 20 compared theorems for the
Erdős–Faber–Lovász small-`n` formalization (minimum-rank bounds, 3-uniform EFL through `n = 14`,
complete single-block chromatic index `χ'(H_{n, k})`, odd-block extremality and unbounded margin,
palette-disjoint two-stage obstructions, finite barriers `H_{13, AG}` and `n = 10` Fournier core,
and structural pillars).
Generated and checked by AI systems.
-/

@[expose] public section

set_option autoImplicit false

namespace ErdosFaberLovasz

open Finset

section CoreDefs

variable {V : Type*} [DecidableEq V]

/-- A finite simple linear hypergraph on vertex type `V`: every hyperedge has size `≥ 2` and
distinct hyperedges share at most one vertex. -/
structure LinearHypergraph (V : Type*) [DecidableEq V] where
  edges : Finset (Finset V)
  rank_ge_two : ∀ e ∈ edges, 2 ≤ e.card
  linear : ∀ e ∈ edges, ∀ f ∈ edges, e ≠ f → (e ∩ f).card ≤ 1

/-- Restrict a `LinearHypergraph` to a subset `S ⊆ H.edges`. -/
def LinearHypergraph.restrict (H : LinearHypergraph V) (S : Finset (Finset V))
    (hS : S ⊆ H.edges) : LinearHypergraph V where
  edges := S
  rank_ge_two e he := H.rank_ge_two e (hS he)
  linear e he f hf hne := H.linear e (hS he) f (hS hf) hne

/-- Hyperedges of size `≥ 3` (`E_{≥ 3}`). -/
def LinearHypergraph.largeEdges (H : LinearHypergraph V) : Finset (Finset V) :=
  H.edges.filter (fun e => 3 ≤ e.card)

/-- Odd-sized hyperedges of size `≥ 3` (`{e ∈ E_{≥ 3} | Odd |e|}`). -/
def LinearHypergraph.oddLargeEdges (H : LinearHypergraph V) : Finset (Finset V) :=
  H.edges.filter (fun e => 3 ≤ e.card ∧ Odd e.card)

/-- 2-uniform hyperedges (`E_2`). -/
def LinearHypergraph.twoEdges (H : LinearHypergraph V) : Finset (Finset V) :=
  H.edges.filter (fun e => e.card = 2)

/-- The 2-edge shadow subhypergraph `(V, E_2)` of `H`. -/
def LinearHypergraph.twoEdgeShadow (H : LinearHypergraph V) : LinearHypergraph V :=
  H.restrict H.twoEdges (filter_subset _ _)

/-- The `≥ 3`-edge subhypergraph `(V, E_{≥ 3})` of `H`. -/
def LinearHypergraph.largeSubhypergraph (H : LinearHypergraph V) : LinearHypergraph V :=
  H.restrict H.largeEdges (filter_subset _ _)

/-- Line-graph degree of a hyperedge `e`: number of `f ∈ H.edges \ {e}` meeting `e`. -/
def LinearHypergraph.lineDegree (H : LinearHypergraph V) (e : Finset V) : ℕ :=
  ((H.edges.erase e).filter (fun f => (e ∩ f).Nonempty)).card

/-- A linear hypergraph is pair-covering (a *linear space*) if every pair of distinct vertices
lies in at least one (hence a unique) hyperedge. -/
def LinearHypergraph.IsPairCovering (H : LinearHypergraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e

/-- Uncovered unordered pairs for a partial linear family `L`. -/
def uncoveredPairs [Fintype V] (L : Finset (Finset V)) : Finset (Finset V) :=
  ((univ : Finset V).powersetCard 2).filter (fun p => ∀ e ∈ L, ¬ p ⊆ e)

/-- Proper `k`-edge-coloring given directly on the subtype `H.edges` (agreeing with
`H.lineGraph.Coloring (Fin k)` for all `k : ℕ`, including `k = 0` when `H.edges = ∅`). -/
def IsSubtypeEdgeColoring (H : LinearHypergraph V) (k : ℕ) (c : H.edges → Fin k) : Prop :=
  ∀ e f : H.edges, (e : Finset V) ≠ f → ((e : Finset V) ∩ f).Nonempty → c e ≠ c f

/-- `H` is `k`-edge-colorable iff its hyperedges admit a proper `k`-coloring. -/
def EdgeColorable (H : LinearHypergraph V) (k : ℕ) : Prop :=
  ∃ c : H.edges → Fin k, IsSubtypeEdgeColoring H k c

/-- The chromatic index `χ'(H)` of a linear hypergraph `H`: the least `k : ℕ` for which `H` is
`k`-edge-colorable. -/
noncomputable def chiPrime (H : LinearHypergraph V) : ℕ :=
  sInf {k : ℕ | EdgeColorable H k}

/-- Proper list edge-coloring of `H` with respect to list assignment `L : Finset V → Finset α`. -/
def IsListEdgeColoring {α : Type*} (H : LinearHypergraph V) (L : Finset V → Finset α)
    (c : H.edges → α) : Prop :=
  (∀ e : H.edges, c e ∈ L e.1) ∧
  (∀ e f : H.edges, (e : Finset V) ≠ f → ((e : Finset V) ∩ f).Nonempty → c e ≠ c f)

/-- `H` is `k`-list-edge-colorable (`χ'_ℓ(H) ≤ k`) if every list assignment of `ℕ`-palettes of
size `≥ k` admits a proper list-edge-coloring. -/
def ListEdgeColorable (H : LinearHypergraph V) (k : ℕ) : Prop :=
  ∀ L : Finset V → Finset ℕ, (∀ e ∈ H.edges, k ≤ (L e).card) →
    ∃ c : H.edges → ℕ, IsListEdgeColoring H L c

/-- Embedded Fano subplane `PG(2, 2)`: 7 triples of `H` contained in a 7-vertex subset `U ⊆ V`. -/
def IsFanoSubplane (H : LinearHypergraph V) (U : Finset V) (F : Finset (Finset V)) : Prop :=
  U.card = 7 ∧ F ⊆ H.edges ∧ F.card = 7 ∧ ∀ e ∈ F, e ⊆ U ∧ e.card = 3

/-- A proper `k`-edge-coloring of `H` is *palette-disjoint two-stage* if no `≥ 3`-edge shares its
color with any `2`-edge. -/
def IsPaletteDisjointTwoStageColoring (H : LinearHypergraph V) (k : ℕ)
    (c : H.edges → Fin k) : Prop :=
  IsSubtypeEdgeColoring H k c ∧
  ∀ e f : H.edges, 3 ≤ e.1.card → f.1.card = 2 → c e ≠ c f

/-- The canonical `k`-block `{v : Fin n | v.val < k}` of `H_{n, k}`. -/
def blockFinset (n k : ℕ) : Finset (Fin n) :=
  univ.filter (fun v : Fin n => v.val < k)

/-- Uncovered 2-edges of `H_{n, k}`: unordered pairs not contained in `blockFinset n k`. -/
def hnkTwoEdges (n k : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard 2).filter (fun p => ¬ p ⊆ blockFinset n k)

/-- Predicate identifying the single-block linear space `H_{n, k}` on `Fin n`. -/
def IsHnk (n k : ℕ) (H : LinearHypergraph (Fin n)) : Prop :=
  H.edges = insert (blockFinset n k) (hnkTwoEdges n k)

/-- Closed-form chromatic index formula for `H_{n, k}` (`n ≥ 3`, `2 ≤ k ≤ n`). -/
def hnkChiPrimeFormula (n k : ℕ) : ℕ :=
  if k = n then 1
  else if Odd (n - k) ∨ (Odd n ∧ Odd k ∧ k * (k - 2) + 3 ≤ n) then n
  else n - 1

/-- Family of `m` pairwise-disjoint 4-blocks `{4i, 4i + 1, 4i + 2, 4i + 3}` in `Fin n`. -/
def disjoint4BlockEdges (m n : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin m)).image fun i =>
    (univ : Finset (Fin n)).filter fun v => 4 * i.val ≤ v.val ∧ v.val < 4 * i.val + 4

/-- Predicate identifying `D_{m, n}`, the linear space completed from `m` disjoint 4-blocks. -/
def IsDisjoint4BlocksSpace (m n : ℕ) (H : LinearHypergraph (Fin n)) : Prop :=
  H.edges = disjoint4BlockEdges m n ∪ uncoveredPairs (disjoint4BlockEdges m n)

/-- The two intersecting 4-blocks `{0, 1, 2, 3}` and `{3, 4, 5, 6}` on `Fin 19`. -/
def h19_4cap4BlockEdges : Finset (Finset (Fin 19)) :=
  {{0, 1, 2, 3}, {3, 4, 5, 6}}

/-- Predicate identifying `H_{19, 4 ∩ 4}` on `Fin 19`. -/
def IsH19_4cap4 (H : LinearHypergraph (Fin 19)) : Prop :=
  H.edges = h19_4cap4BlockEdges ∪ uncoveredPairs h19_4cap4BlockEdges

/-- The 12 triples of the affine plane `AG(2, 3)` on `{0, ..., 8} ⊆ Fin 13`. -/
def ag23Blocks : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {3, 4, 5}, {6, 7, 8},
   {0, 3, 6}, {1, 4, 7}, {2, 5, 8},
   {0, 4, 8}, {1, 5, 6}, {2, 3, 7},
   {0, 5, 7}, {1, 3, 8}, {2, 4, 6}}

/-- Canonical 4-parallel-class coloring of `AG(2, 3)` (`Fin 4`). -/
def ag23Color (t : Finset (Fin 13)) : Fin 4 :=
  if t ∈ ({({0, 1, 2} : Finset (Fin 13)), {3, 4, 5}, {6, 7, 8}} : Finset (Finset (Fin 13))) then 0
  else if t ∈ ({({0, 3, 6} : Finset (Fin 13)), {1, 4, 7}, {2, 5, 8}} : Finset (Finset (Fin 13))) then 1
  else if t ∈ ({({0, 4, 8} : Finset (Fin 13)), {1, 5, 6}, {2, 3, 7}} : Finset (Finset (Fin 13))) then 2
  else 3

/-- Predicate identifying the completed linear space `H_{13, AG}` on `Fin 13` (`m = 54`). -/
def IsH13AG (H : LinearHypergraph (Fin 13)) : Prop :=
  H.edges = ag23Blocks ∪ uncoveredPairs ag23Blocks

/-- Available colors in `Fin 13` for a 2-edge `e` after the 4-parallel-class coloring of `AG(2, 3)`. -/
def ag23AvailColors (e : Finset (Fin 13)) : Finset (Fin 13) :=
  (univ : Finset (Fin 13)).filter fun c =>
    ∀ t ∈ ag23Blocks, (e ∩ t).Nonempty → (ag23Color t).val ≠ c.val

/-- The 3 individual triples `B_0 = {0, 1, 2}`, `B_1 = {0, 3, 4}`, `B_2 = {1, 3, 5}` on `Fin 10`. -/
def fournier10Block (i : Fin 3) : Finset (Fin 10) :=
  if i = 0 then {0, 1, 2}
  else if i = 1 then {0, 3, 4}
  else {1, 3, 5}

/-- The 3 triples `{{0, 1, 2}, {0, 3, 4}, {1, 3, 5}}` on `Fin 10` for the Fournier barrier. -/
def fournier10Blocks : Finset (Finset (Fin 10)) :=
  {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}}

/-- The three pairwise edge-disjoint maximal 2-edge augmentations `F_1, F_2, F_3` on `Fin 10`. -/
def fournier10Aug (i : Fin 3) : Finset (Finset (Fin 10)) :=
  if i = 0 then {{3, 6}, {4, 7}, {5, 8}}
  else if i = 1 then {{1, 6}, {2, 8}, {5, 9}}
  else {{0, 6}, {2, 7}, {4, 9}}

/-- Predicate identifying the 39-edge linear space on `Fin 10` for the Fournier barrier. -/
def IsFournier10Space (H : LinearHypergraph (Fin 10)) : Prop :=
  H.edges = fournier10Blocks ∪ uncoveredPairs fournier10Blocks

/-- Residual 2-edges after deleting `F_1 ∪ F_2 ∪ F_3` from `H.twoEdges`. -/
def fournier10ResEdges (H : LinearHypergraph (Fin 10)) : Finset (Finset (Fin 10)) :=
  H.twoEdges \ (fournier10Aug 0 ∪ fournier10Aug 1 ∪ fournier10Aug 2)

end CoreDefs

section ChallengeTheoremsDecEq

variable {V : Type*} [DecidableEq V]

/-- Theorem 2: All-`r ≥ 3` minimum-rank EFL `EdgeColorable H n` for `1 ≤ n ≤ r^2 + r - 2`. -/
theorem minRankR_colorable_le [Fintype V] (H : LinearHypergraph V)
    {r n : ℕ} (hr3 : 3 ≤ r) (hn : Fintype.card V = n) (hn1 : 1 ≤ n)
    (hn_hi : n ≤ r * r + r - 2) (hrank : ∀ e ∈ H.edges, r ≤ e.card) :
    EdgeColorable H n := by
  sorry

/-- Proposition 3: All-`r ≥ 3` minimum-rank List-EFL `ListEdgeColorable H n` for
`1 ≤ n ≤ r^2 + r - 2` with `n ≠ r^2`. -/
theorem minRankR_listEdgeColorable_of_ne_sq [Fintype V] (H : LinearHypergraph V)
    {r n : ℕ} (hr3 : 3 ≤ r) (hn : Fintype.card V = n) (hn1 : 1 ≤ n)
    (hn_hi : n ≤ r * r + r - 2) (hne : n ≠ r * r)
    (hrank : ∀ e ∈ H.edges, r ≤ e.card) :
    ListEdgeColorable H n := by
  sorry

/-- Corollary 4: 3-uniform EFL for all `1 ≤ n ≤ 10`. -/
theorem threeUniform_colorable_le_10 [Fintype V] (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn1 : 1 ≤ n) (hn10 : n ≤ 10)
    (h3 : ∀ e ∈ H.edges, e.card = 3) :
    EdgeColorable H n := by
  sorry

/-- Proposition 5: Pure-kernel 3-uniform EFL for `11 ≤ n ≤ 14`. -/
theorem threeUniform_colorable_11_to_14 [Fintype V] (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn11 : 11 ≤ n) (hn14 : n ≤ 14)
    (h3 : ∀ e ∈ H.edges, e.card = 3) :
    EdgeColorable H n := by
  sorry

/-- Unified 3-uniform EFL for all `1 ≤ n ≤ 14`. -/
theorem threeUniform_colorable_le_14 [Fintype V] (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn1 : 1 ≤ n) (hn14 : n ≤ 14)
    (h3 : ∀ e ∈ H.edges, e.card = 3) :
    EdgeColorable H n := by
  sorry

/-- Theorem 8: Odd-block extremality threshold `T_odd(H) ≤ n` forces `¬ EdgeColorable H (n - 1)`
on odd-`n` pair-covering linear spaces (`n ≥ 3`). -/
theorem odd_block_extremality_bound [Fintype V] (H : LinearHypergraph V)
    (hcov : H.IsPairCovering) {n : ℕ} (hn : Fintype.card V = n)
    (hodd : Odd n) (hn3 : 3 ≤ n)
    (hbound : (∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.oddLargeEdges.card + 2 ≤ n) :
    ¬ EdgeColorable H (n - 1) := by
  sorry

/-- Lemma 12: Complement double-counting eliminates `≥ (r + 1)`-edges from `r^2`-saturated
cores (`r ≥ 3`). -/
theorem intersecting_edges_lt_sq_of_gt_rank [Fintype V] (H : LinearHypergraph V)
    {r : ℕ} (hr3 : 3 ≤ r) (hn : Fintype.card V = r * r)
    {e : Finset V} (he : e ∈ H.edges) (he_gt : r + 1 ≤ e.card)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges.erase e)
    (hrank : ∀ f ∈ S, r ≤ f.card) :
    (S.filter (fun f => (e ∩ f).Nonempty)).card < r * r := by
  sorry

/-- Proposition 13: Playfair parallelism gives `χ'(H) = r + 1` for every `r`-uniform linear
space on `r^2` vertices (`r ≥ 2`). -/
theorem affinePlane_chiPrime [Fintype V] (H : LinearHypergraph V)
    {r : ℕ} (hr2 : 2 ≤ r) (hn : Fintype.card V = r * r)
    (hcov : H.IsPairCovering) (hreg : ∀ e ∈ H.edges, e.card = r) :
    chiPrime H = r + 1 := by
  sorry

/-- Lemma 14: Universal all-`n` Fano degree-sum law. -/
theorem fano_sum_lineDegree_le [Fintype V] (H : LinearHypergraph V)
    (h3 : ∀ e ∈ H.edges, e.card = 3)
    {U : Finset V} {F : Finset (Finset V)} (hF : IsFanoSubplane H U F) :
    (∑ ℓ ∈ F, H.lineDegree ℓ) + 9 * ((H.edges \ F).filter (fun e => e ⊆ (univ : Finset V) \ U)).card ≤
      42 + 3 * (Fintype.card V - 7).choose 2 := by
  sorry

/-- Lemma 16: Dirac critical-order lemma — no `t`-critical linear hypergraph (`t ≥ 1`) has
`t + 1` edges. -/
theorem no_critical_hypergraph_on_succ (H : LinearHypergraph V)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges) {t : ℕ} (ht1 : 1 ≤ t) (hcard : S.card = t + 1)
    (hdel : ∀ e ∈ S, EdgeColorable (H.restrict (S.erase e) (Subset.trans (erase_subset e S) hS)) (t - 1)) :
    EdgeColorable (H.restrict S hS) (t - 1) := by
  sorry

end ChallengeTheoremsDecEq

section ChallengeTheoremsFintypeDecEq

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Minimum-rank `≥ 4` EFL for `1 ≤ n ≤ 18`. -/
theorem minRankFour_colorable_le_18 (H : LinearHypergraph V)
    {n : ℕ} (hn : Fintype.card V = n) (hn1 : 1 ≤ n) (hn18 : n ≤ 18)
    (hrank : ∀ e ∈ H.edges, 4 ≤ e.card) :
    EdgeColorable H n := by
  sorry

/-- Lemma 15: Strong Fano-subplane elimination at `n = 13` (no nonempty edge subset with
minimum internal line-graph degree `≥ 13`). -/
theorem fano_subplane_degree_obstruction_n13 (H : LinearHypergraph V)
    (hn13 : Fintype.card V = 13) (h3 : ∀ e ∈ H.edges, e.card = 3)
    {U : Finset V} {F : Finset (Finset V)} (hF : IsFanoSubplane H U F)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges) (hSne : S.Nonempty)
    (hminDeg : ∀ e ∈ S, 13 ≤ ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card) :
    False := by
  sorry

end ChallengeTheoremsFintypeDecEq

section ChallengeTheoremsClosed

/-- Theorem 6: Complete closed-form chromatic index `χ'(H_{n, k})` for all `n ≥ 3`, `2 ≤ k ≤ n`. -/
theorem chiPrime_Hnk_spec {n k : ℕ} (hn3 : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ H : LinearHypergraph (Fin n), IsHnk n k H ∧
      (∀ H' : LinearHypergraph (Fin n), IsHnk n k H' → chiPrime H' = hnkChiPrimeFormula n k) := by
  sorry

/-- Corollary 7: Universal `+3` jump at the odd threshold `n = k(k - 2) + 2 → k(k - 2) + 4`
for all odd `k ≥ 3`. -/
theorem chiPrime_Hnk_odd_boundary_jump_three_spec {k : ℕ} (hodd_k : Odd k) (hk3 : 3 ≤ k) :
    ∃ (H₁ : LinearHypergraph (Fin (k * (k - 2) + 2)))
      (H₂ : LinearHypergraph (Fin (k * (k - 2) + 4))),
      IsHnk (k * (k - 2) + 2) k H₁ ∧
      IsHnk (k * (k - 2) + 4) k H₂ ∧
      chiPrime H₁ = k * (k - 2) + 1 ∧
      chiPrime H₂ = k * (k - 2) + 4 ∧
      chiPrime H₂ - chiPrime H₁ = 3 := by
  sorry

/-- Proposition 9: Infinite family `D_{m, 8m + 3}` (`m ≥ 2`) with unbounded dominance margin
`m - 1` over KPS Theorem 18. -/
theorem disjoint4BlocksSpace_arbitrary_margin_spec {m : ℕ} (hm2 : 2 ≤ m) :
    let n := 8 * m + 3
    ∃ H : LinearHypergraph (Fin n),
      IsDisjoint4BlocksSpace m n H ∧
      H.IsPairCovering ∧
      n ≤ chiPrime H ∧
      (∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.oddLargeEdges.card + 2 = 8 * m + 2 ∧
      (∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.largeEdges.card + 2 = 9 * m + 2 ∧
      ((∑ e ∈ H.largeEdges, e.card * (e.card - 2)) + H.largeEdges.card + 2) - n = m - 1 := by
  sorry

/-- Exact chromatic index `χ'(H_{19, 4 ∩ 4}) = 19`. -/
theorem chiPrime_H19_4cap4_spec :
    ∃ H : LinearHypergraph (Fin 19), IsH19_4cap4 H ∧ H.IsPairCovering ∧ chiPrime H = 19 := by
  sorry

/-- Exact chromatic index `χ'(D_{2, 19}) = 19`. -/
theorem chiPrime_H19_4disj4_spec :
    ∃ H : LinearHypergraph (Fin 19), IsDisjoint4BlocksSpace 2 19 H ∧
      H.IsPairCovering ∧ chiPrime H = 19 := by
  sorry

/-- Theorem 10: All-`k ≥ 3` palette-disjoint two-stage shadow obstruction on `H_{n, k}` for all
odd `n ≥ k(k - 1) + 2`. -/
theorem two_stage_palette_disjoint_obstruction_general_spec {n k : ℕ}
    (hodd : Odd n) (hk3 : 3 ≤ k) (hbound : k * (k - 1) + 2 ≤ n) :
    ∃ H : LinearHypergraph (Fin n), IsHnk n k H ∧
      chiPrime H.largeSubhypergraph + chiPrime H.twoEdgeShadow = n + 1 ∧
      (∀ {c : ℕ} (col : H.edges → Fin c),
        IsPaletteDisjointTwoStageColoring H c col → n + 1 ≤ c) ∧
      ¬ ∃ col : H.edges → Fin n, IsPaletteDisjointTwoStageColoring H n col := by
  sorry

/-- Proposition 11(a): Finite two-stage list-deficit barrier `H_{13, AG}` (`m = 54`, list deficits
`6` on all `36` cross-edges and `10` on all `6` outside edges, global `13`-edge-colorability). -/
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
  sorry

/-- Proposition 11(b): Finite `n = 10` cyclic `K_3` Fournier residual-core barrier. -/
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
  sorry

end ChallengeTheoremsClosed

end ErdosFaberLovasz
