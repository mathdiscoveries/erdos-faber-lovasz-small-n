# Formalized Mathematical Statements (`ErdosFaberLovasz`)

All statements below concern finite simple linear hypergraphs `H = (V, E)` on a finite vertex set `V` of cardinality `n = |V|`: every hyperedge `e ∈ E` satisfies `|e| ≥ 2`, and any two distinct hyperedges `e ≠ f` satisfy `|e ∩ f| ≤ 1`. The chromatic index `χ'(H)` is the minimum number of colors `k ∈ ℕ` admitting a proper edge coloring (`c(e) ≠ c(f)` whenever `e ≠ f` and `e ∩ f ≠ ∅`). A linear hypergraph is *pair-covering* (a *linear space*) if every pair of distinct vertices lies in a (unique) hyperedge.

**Open conjecture (explicitly unsettled and not claimed):** Conjecture 1 (the general Erdős–Faber–Lovász conjecture `χ'(H) ≤ n`) remains open for unrestricted simple linear hypergraphs of mixed edge sizes on intermediate orders `13 ≤ n < N_0`.

---

## Core Definitions

1. **Simple linear hypergraph (`LinearHypergraph V`):** A finite set `E` of subsets of `V` with `|e| ≥ 2` for all `e ∈ E` and `|e ∩ f| ≤ 1` for all distinct `e, f ∈ E`.
2. **Subhypergraphs & line degree:** `H.restrict S hS` restricts `H` to `S ⊆ E`; `E_{≥ 3} = H.largeEdges`, `E_{≥ 3}^{\mathrm{odd}} = H.oddLargeEdges`, `E_2 = H.twoEdges`, `G_2 = H.twoEdgeShadow`, `H_{≥ 3} = H.largeSubhypergraph`; `H.lineDegree e` is the number of edges `f ∈ E \ {e}` meeting `e`.
3. **Colorability (`EdgeColorable H k`, `chiPrime H`, `ListEdgeColorable H k`):** `EdgeColorable H k` asserts a proper coloring `H.edges → Fin k`; `chiPrime H = inf {k ∈ ℕ | EdgeColorable H k}`; `ListEdgeColorable H k` asserts that every list assignment `L : Finset V → Finset ℕ` with `|L(e)| ≥ k` for all `e ∈ H.edges` admits a proper list edge-coloring.
4. **Embedded Fano subplane (`IsFanoSubplane H U F`):** A 7-vertex subset `U ⊆ V` and 7 triples `F ⊆ H.edges` with `e ⊆ U` and `|e| = 3` for every `e ∈ F`.
5. **Palette-disjoint two-stage coloring (`IsPaletteDisjointTwoStageColoring H k c`):** A proper `k`-edge-coloring `c` of `H` such that `c(e) ≠ c(f)` whenever `|e| ≥ 3` and `|f| = 2`.
6. **Single-block linear space `H_{n, k}` (`IsHnk n k H`):** The linear space on `Fin n` consisting of the canonical `k`-block `{0, ..., k - 1}` together with all uncovered 2-element subsets of `Fin n`.
7. **Disjoint 4-blocks space `D_{m, n}` (`IsDisjoint4BlocksSpace m n H`):** The linear space on `Fin n` completed from the `m` pairwise-disjoint 4-blocks `{4i, 4i + 1, 4i + 2, 4i + 3}` (`0 ≤ i < m`) together with all uncovered pairs.
8. **Intersecting 4-blocks space `H_{19, 4 ∩ 4}` (`IsH19_4cap4 H`):** The linear space on `Fin 19` completed from the two 4-blocks `{0, 1, 2, 3}` and `{3, 4, 5, 6}` together with all uncovered pairs.
9. **`H_{13, AG}` (`IsH13AG H`, `ag23Blocks`, `ag23Color`, `ag23AvailColors`):** The linear space on `Fin 13` completed from the 12 triples of the affine plane `AG(2, 3)` on `{0, ..., 8}` together with all uncovered pairs; `ag23Color` assigns its 4 parallel classes to `Fin 4`, and `ag23AvailColors e` is the set of colors in `Fin 13` unused on `AG(2, 3)` blocks intersecting `e`.
10. **Fournier `n = 10` space (`IsFournier10Space H`, `fournier10Block`, `fournier10Blocks`, `fournier10Aug`, `fournier10ResEdges`):** The linear space on `Fin 10` completed from the 3 pairwise-intersecting triples `{0, 1, 2}`, `{0, 3, 4}`, `{1, 3, 5}` together with all uncovered pairs; `fournier10Aug 0 = {{3, 6}, {4, 7}, {5, 8}}`, `fournier10Aug 1 = {{1, 6}, {2, 8}, {5, 9}}`, `fournier10Aug 2 = {{0, 6}, {2, 7}, {4, 9}}`; `fournier10ResEdges H` removes those 9 2-edges from `H.twoEdges`.

---

## Compared Theorems (20 Theorems Covering 15/15 Proved Main Results)

### 1. Theorem 2 (`ErdosFaberLovasz.minRankR_colorable_le`)
For every integer `r ≥ 3`, every finite set `V` of cardinality `n` with `1 ≤ n ≤ r^2 + r - 2`, and every simple linear hypergraph `H` on `V` whose hyperedges all have size `|e| ≥ r`, `H` is `n`-edge-colorable (`EdgeColorable H n`).

### 2. Proposition 3 (`ErdosFaberLovasz.minRankR_listEdgeColorable_of_ne_sq`)
For every integer `r ≥ 3`, every finite set `V` of cardinality `n` with `1 ≤ n ≤ r^2 + r - 2` and `n ≠ r^2`, and every simple linear hypergraph `H` on `V` whose hyperedges all have size `|e| ≥ r`, `H` is `n`-list-edge-colorable (`ListEdgeColorable H n`).

### 3. Corollary of Theorem 2 (`ErdosFaberLovasz.minRankFour_colorable_le_18`)
For every finite set `V` of cardinality `n` with `1 ≤ n ≤ 18` and every simple linear hypergraph `H` on `V` whose hyperedges all have size `|e| ≥ 4`, `H` is `n`-edge-colorable (`EdgeColorable H n`).

### 4. Corollary 4 (`ErdosFaberLovasz.threeUniform_colorable_le_10`)
For every finite set `V` of cardinality `n` with `1 ≤ n ≤ 10` and every 3-uniform simple linear hypergraph `H` on `V`, `H` is `n`-edge-colorable (`EdgeColorable H n`).

### 5. Proposition 5 (`ErdosFaberLovasz.threeUniform_colorable_11_to_14`)
For every finite set `V` of cardinality `n` with `11 ≤ n ≤ 14` and every 3-uniform simple linear hypergraph `H` on `V`, `H` is `n`-edge-colorable (`EdgeColorable H n`).

### 6. Unified 3-Uniform EFL (`ErdosFaberLovasz.threeUniform_colorable_le_14`)
For every finite set `V` of cardinality `n` with `1 ≤ n ≤ 14` and every 3-uniform simple linear hypergraph `H` on `V`, `H` is `n`-edge-colorable (`EdgeColorable H n`).

### 7. Theorem 6 (`ErdosFaberLovasz.chiPrime_Hnk_spec`)
For all integers `n ≥ 3` and `2 ≤ k ≤ n`, the single-block linear space `H_{n, k}` on `Fin n` exists and satisfies `χ'(H_{n, k}) = 1` if `k = n`; `χ'(H_{n, k}) = n` if `k < n` and either `n - k` is odd or (`n` is odd, `k` is odd, and `k(k - 2) + 3 ≤ n`); and `χ'(H_{n, k}) = n - 1` otherwise.

### 8. Corollary 7 (`ErdosFaberLovasz.chiPrime_Hnk_odd_boundary_jump_three_spec`)
For every odd integer `k ≥ 3`, the single-block linear spaces `H_{k(k - 2) + 2, k}` and `H_{k(k - 2) + 4, k}` exist and satisfy `χ'(H_{k(k - 2) + 2, k}) = k(k - 2) + 1`, `χ'(H_{k(k - 2) + 4, k}) = k(k - 2) + 4`, and `χ'(H_{k(k - 2) + 4, k}) - χ'(H_{k(k - 2) + 2, k}) = 3`.

### 9. Theorem 8 (`ErdosFaberLovasz.odd_block_extremality_bound`)
For every pair-covering simple linear hypergraph `H` on an odd number `n ≥ 3` of vertices satisfying `(∑_{e ∈ E_{≥ 3}} |e|(|e| - 2)) + |E_{≥ 3}^{odd}| + 2 ≤ n`, `H` is not `(n - 1)`-edge-colorable (`¬ EdgeColorable H (n - 1)`).

### 10. Proposition 9 (`ErdosFaberLovasz.disjoint4BlocksSpace_arbitrary_margin_spec`)
For every integer `m ≥ 2` and `n = 8m + 3`, the disjoint 4-blocks linear space `D_{m, n}` exists, is pair-covering, satisfies `n ≤ χ'(D_{m, n})`, has odd-block threshold `(∑_{e ∈ E_{≥ 3}} |e|(|e| - 2)) + |E_{≥ 3}^{odd}| + 2 = 8m + 2`, and has KPS Theorem 18 threshold `(∑_{e ∈ E_{≥ 3}} |e|(|e| - 2)) + |E_{≥ 3}| + 2 = 9m + 2`, exceeding `n` by the unbounded margin `m - 1`.

### 11. Dual Certificate `H_{19, 4 ∩ 4}` (`ErdosFaberLovasz.chiPrime_H19_4cap4_spec`)
The intersecting two-4-block linear space `H_{19, 4 ∩ 4}` on `Fin 19` exists, is pair-covering, and satisfies `χ'(H_{19, 4 ∩ 4}) = 19`.

### 12. Dual Certificate `D_{2, 19}` (`ErdosFaberLovasz.chiPrime_H19_4disj4_spec`)
The disjoint two-4-block linear space `D_{2, 19}` on `Fin 19` exists, is pair-covering, and satisfies `χ'(D_{2, 19}) = 19`.

### 13. Theorem 10 (`ErdosFaberLovasz.two_stage_palette_disjoint_obstruction_general_spec`)
For every integer `k ≥ 3` and every odd integer `n ≥ k(k - 1) + 2`, the single-block linear space `H_{n, k}` satisfies `χ'(H_{≥ 3}) + χ'(G_2) = n + 1`; every palette-disjoint two-stage `c`-edge-coloring of `H_{n, k}` uses `c ≥ n + 1` colors; and no palette-disjoint two-stage `n`-edge-coloring of `H_{n, k}` exists.

### 14. Proposition 11(a) (`ErdosFaberLovasz.h13_ag_two_stage_barrier`)
The linear space `H_{13, AG}` on `Fin 13` exists, has `54` edges, is pair-covering, has a proper 4-parallel-class coloring `ag23Color` of its 12 `AG(2, 3)` triples, has `36` cross-edges (each with shadow line-degree `14`, `9` available colors, and list deficit `14 + 1 - 9 = 6`), has `6` outside edges on `{9, 10, 11, 12}` (each with shadow line-degree `22`, `13` available colors, and list deficit `22 + 1 - 13 = 10`), and admits a global `13`-edge-coloring (`EdgeColorable H 13`).

### 15. Proposition 11(b) (`ErdosFaberLovasz.fournier10_cyclic_core_barrier`)
The 39-edge pair-covering linear space `H` on `Fin 10` formed from `{0, 1, 2}`, `{0, 3, 4}`, `{1, 3, 5}` exists and admits three pairwise edge-disjoint 3-edge subsets `fournier10Aug 0, 1, 2 ⊆ H.twoEdges` such that each `fournier10Block i` together with `fournier10Aug i` forms a pairwise vertex-disjoint matching covering `9` of `10` vertices; deleting `fournier10Aug 0 ∪ fournier10Aug 1 ∪ fournier10Aug 2` leaves `27` residual 2-edges in which every vertex has degree `≤ 7`, vertices `7, 8, 9` each have exact degree `7`, and `{7, 8}`, `{7, 9}`, `{8, 9}` all belong to the residual edge set (inducing a `K_3` 3-cycle in the maximum-degree subgraph).

### 16. Lemma 12 (`ErdosFaberLovasz.intersecting_edges_lt_sq_of_gt_rank`)
For every integer `r ≥ 3`, every finite set `V` of cardinality `r^2`, every simple linear hypergraph `H` on `V`, every hyperedge `e ∈ H.edges` with `|e| ≥ r + 1`, and every subset `S ⊆ H.edges \ {e}` of edges of size `≥ r`, strictly fewer than `r^2` edges in `S` intersect `e`.

### 17. Proposition 13 (`ErdosFaberLovasz.affinePlane_chiPrime`)
For every integer `r ≥ 2` and every `r`-uniform pair-covering linear space `H` on `r^2` vertices, `χ'(H) = r + 1`.

### 18. Lemma 14 (`ErdosFaberLovasz.fano_sum_lineDegree_le`)
For every 3-uniform simple linear hypergraph `H` on a finite vertex set `V` containing an embedded Fano subplane `F` on a 7-vertex subset `U ⊆ V`, `(∑_{ℓ ∈ F} H.lineDegree ℓ) + 9 · |{e ∈ H.edges \ F : e ⊆ V \ U}| ≤ 42 + 3 · C(|V| - 7, 2)`.

### 19. Lemma 15 (`ErdosFaberLovasz.fano_subplane_degree_obstruction_n13`)
No 3-uniform simple linear hypergraph `H` on `13` vertices can simultaneously contain an embedded Fano subplane `F` and a nonempty edge subset `S ⊆ H.edges` in which every edge `e ∈ S` meets at least `13` other edges of `S`.

### 20. Lemma 16 (`ErdosFaberLovasz.no_critical_hypergraph_on_succ`)
For every integer `t ≥ 1`, every simple linear hypergraph `H`, and every subset `S ⊆ H.edges` with `|S| = t + 1`, if every single-edge deletion `S \ {e}` (`e ∈ S`) is `(t - 1)`-edge-colorable, then `S` itself is `(t - 1)`-edge-colorable.
