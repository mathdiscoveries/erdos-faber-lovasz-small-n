# Claims Ledger (`erdos-faber-lovasz-small-n`)

Canonical informal mathematical claims for the `ErdosFaberLovasz` pure-kernel Lean 4 + Mathlib (`v4.35.0`) formalization (`Challenge.lean` / `comparator.json`: `20` compared theorems covering all `15/15` proved main results and structural pillars of the companion manuscript *"All-Rank Minimum-Size Bounds, 3-Uniform Cases Through n = 14, and Single-Block Extremality for Erdos-Faber-Lovasz"*).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Notation and Setup

- **Finite simple linear hypergraph (`LinearHypergraph V`):** A finite set `E` (`H.edges : Finset (Finset V)`) of finite subsets of a vertex type `V` (with `[DecidableEq V]`) such that every hyperedge `e ∈ E` has cardinality `|e| ≥ 2` (`rank_ge_two`) and any two distinct hyperedges `e ≠ f` satisfy `|e ∩ f| ≤ 1` (`linear`).
- **Restriction, edge strata, subhypergraphs, and line-graph degree:**
  - `H.restrict S hS` restricts `H` to `S ⊆ H.edges`.
  - `H.largeEdges` (`E_{≥ 3}`) filters `e ∈ H.edges` with `3 ≤ e.card`; `H.oddLargeEdges` (`E_{≥ 3}^{odd}`) filters `3 ≤ e.card ∧ Odd e.card`; `H.twoEdges` (`E_2`) filters `e.card = 2`.
  - `H.twoEdgeShadow` (`G_2`) is `H.restrict H.twoEdges`, and `H.largeSubhypergraph` (`H_{≥ 3}`) is `H.restrict H.largeEdges`.
  - `H.lineDegree e` is the number of hyperedges `f ∈ H.edges \ {e}` with `(e ∩ f).Nonempty`.
- **Pair-covering linear spaces and uncovered pairs:** `H.IsPairCovering` asserts that every pair of distinct vertices `u ≠ v` in `V` lies in some (hence unique) hyperedge `e ∈ H.edges`. On a finite type `[Fintype V]`, `uncoveredPairs L` is the set of 2-element subsets `p` of `V` not contained in any `e ∈ L`.
- **Edge-coloring, chromatic index, and list edge-coloring:**
  - `IsSubtypeEdgeColoring H k c` asserts that `c : H.edges → Fin k` assigns distinct colors to distinct intersecting hyperedges. `EdgeColorable H k` asserts existence of such a `c` (matching `H.lineGraph.Colorable k` for all `k : ℕ`, including `k = 0` when `H.edges = ∅`).
  - `chiPrime H` (`χ'(H)`) is `sInf {k : ℕ | EdgeColorable H k}` (always attained on a nonempty set since `EdgeColorable H H.edges.card` holds).
  - `IsListEdgeColoring H L c` asserts a proper coloring `c : H.edges → α` with `c e ∈ L e.1` for every `e : H.edges`. `ListEdgeColorable H k` (`χ'_ℓ(H) ≤ k`) asserts that every `ℕ`-valued list assignment `L : Finset V → Finset ℕ` with `k ≤ (L e).card` for all `e ∈ H.edges` admits a proper list edge-coloring.
- **Embedded Fano subplane (`IsFanoSubplane H U F`):** A 7-vertex subset `U : Finset V` (`U.card = 7`) and a 7-edge subset `F ⊆ H.edges` (`F.card = 7`) such that every `e ∈ F` satisfies `e ⊆ U` and `e.card = 3`. Because `H` is linear, the 7 triples in `F` cover `7 × 3 = 21 = C(7, 2)` distinct pairs of `U`, uniquely characterizing an embedded Fano plane `PG(2, 2)`.
- **Palette-disjoint two-stage coloring (`IsPaletteDisjointTwoStageColoring H k c`):** A proper `k`-edge-coloring `c : H.edges → Fin k` such that `c e ≠ c f` whenever `3 ≤ e.1.card` and `f.1.card = 2`.
- **Canonical linear-space families and concrete barrier witnesses:**
  - `H_{n, k}` (`IsHnk n k H`): the single-block linear space on `Fin n` with `H.edges = insert (blockFinset n k) (hnkTwoEdges n k)`, where `blockFinset n k = {v : Fin n | v.val < k}` and `hnkTwoEdges n k` is the set of 2-subsets of `Fin n` not contained in `blockFinset n k`. Its closed-form chromatic index formula is `hnkChiPrimeFormula n k := if k = n then 1 else if Odd (n - k) ∨ (Odd n ∧ Odd k ∧ k * (k - 2) + 3 ≤ n) then n else n - 1`.
  - `D_{m, n}` (`IsDisjoint4BlocksSpace m n H`): the linear space on `Fin n` with `H.edges = disjoint4BlockEdges m n ∪ uncoveredPairs (disjoint4BlockEdges m n)`, where `disjoint4BlockEdges m n` consists of the `m` blocks `{4i, 4i + 1, 4i + 2, 4i + 3}` (`i : Fin m`).
  - `H_{19, 4 ∩ 4}` (`IsH19_4cap4 H`): the linear space on `Fin 19` completed from `h19_4cap4BlockEdges = {{0, 1, 2, 3}, {3, 4, 5, 6}}` and its uncovered pairs.
  - `H_{13, AG}` (`IsH13AG H`): the 54-edge linear space on `Fin 13` completed from the 12 triples `ag23Blocks` of `AG(2, 3)` on `{0, ..., 8}` and its uncovered pairs; `ag23Color : Finset (Fin 13) → Fin 4` assigns its 4 parallel classes; `ag23AvailColors e` is the set of colors in `Fin 13` unused on `AG(2, 3)` blocks intersecting `e`.
  - Fournier `n = 10` space (`IsFournier10Space H`): the 39-edge linear space on `Fin 10` completed from `fournier10Blocks = {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}}` (`fournier10Block 0, 1, 2`) and its uncovered pairs; `fournier10Aug 0 = {{3, 6}, {4, 7}, {5, 8}}`, `fournier10Aug 1 = {{1, 6}, {2, 8}, {5, 9}}`, `fournier10Aug 2 = {{0, 6}, {2, 7}, {4, 9}}`; `fournier10ResEdges H` removes `fournier10Aug 0 ∪ fournier10Aug 1 ∪ fournier10Aug 2` from `H.twoEdges`.

---

## Compared Claims (`C01`–`C20`, Exact `Challenge.lean` Order — All 20 in `comparator.json`)

**C01 (Theorem 2 — `ErdosFaberLovasz.minRankR_colorable_le`, main).** For every finite vertex type `V` of cardinality `n`, every simple linear hypergraph `H` on `V`, and every integer `r ≥ 3` with `1 ≤ n ≤ r^2 + r - 2`, if every hyperedge `e ∈ H.edges` has size `|e| ≥ r`, then `H` is `n`-edge-colorable (`EdgeColorable H n`).

**C02 (Proposition 3 — `ErdosFaberLovasz.minRankR_listEdgeColorable_of_ne_sq`, main).** For every finite vertex type `V` of cardinality `n`, every simple linear hypergraph `H` on `V`, and every integer `r ≥ 3` with `1 ≤ n ≤ r^2 + r - 2` and `n ≠ r^2`, if every hyperedge `e ∈ H.edges` has size `|e| ≥ r`, then `H` is `n`-list-edge-colorable (`ListEdgeColorable H n`, for all `ℕ`-valued list assignments of size at least `n`).

**C03 (Corollary 4 — `ErdosFaberLovasz.threeUniform_colorable_le_10`, main).** For every finite vertex type `V` of cardinality `n` with `1 ≤ n ≤ 10` and every 3-uniform simple linear hypergraph `H` on `V` (`|e| = 3` for all `e ∈ H.edges`), `H` is `n`-edge-colorable (`EdgeColorable H n`).

**C04 (Proposition 5 — `ErdosFaberLovasz.threeUniform_colorable_11_to_14`, main).** For every finite vertex type `V` of cardinality `n` with `11 ≤ n ≤ 14` and every 3-uniform simple linear hypergraph `H` on `V` (`|e| = 3` for all `e ∈ H.edges`), `H` is `n`-edge-colorable (`EdgeColorable H n`).

**C05 (Unified 3-Uniform EFL — `ErdosFaberLovasz.threeUniform_colorable_le_14`, main).** For every finite vertex type `V` of cardinality `n` with `1 ≤ n ≤ 14` and every 3-uniform simple linear hypergraph `H` on `V` (`|e| = 3` for all `e ∈ H.edges`), `H` is `n`-edge-colorable (`EdgeColorable H n`).

**C06 (Theorem 8 — `ErdosFaberLovasz.odd_block_extremality_bound`, main).** For every finite vertex type `V` of odd cardinality `n ≥ 3` and every pair-covering simple linear hypergraph `H` on `V`, if `(∑_{e ∈ H.largeEdges} |e|(|e| - 2)) + |H.oddLargeEdges| + 2 ≤ n`, then `H` is not `(n - 1)`-edge-colorable (`¬ EdgeColorable H (n - 1)`, equivalently `χ'(H) ≥ n`).

**C07 (Lemma 12 — `ErdosFaberLovasz.intersecting_edges_lt_sq_of_gt_rank`, supporting).** For every integer `r ≥ 3`, every finite vertex type `V` of cardinality `r^2`, every simple linear hypergraph `H` on `V`, every hyperedge `e ∈ H.edges` with `|e| ≥ r + 1`, and every subset `S ⊆ H.edges \ {e}` whose hyperedges all have size `|f| ≥ r`, strictly fewer than `r^2` hyperedges in `S` intersect `e`.

**C08 (Proposition 13 — `ErdosFaberLovasz.affinePlane_chiPrime`, supporting).** For every integer `r ≥ 2`, every finite vertex type `V` of cardinality `r^2`, and every pair-covering `r`-uniform simple linear hypergraph `H` on `V` (`|e| = r` for all `e ∈ H.edges`), the chromatic index satisfies `χ'(H) = r + 1`.

**C09 (Lemma 14 — `ErdosFaberLovasz.fano_sum_lineDegree_le`, supporting).** For every finite vertex type `V`, every 3-uniform simple linear hypergraph `H` on `V`, and every embedded Fano subplane `(U, F)` of `H` (`IsFanoSubplane H U F`), `(∑_{ℓ ∈ F} H.lineDegree ℓ) + 9 · |{e ∈ H.edges \ F : e ⊆ V \ U}| ≤ 42 + 3 · C(|V| - 7, 2)`.

**C10 (Lemma 16 — `ErdosFaberLovasz.no_critical_hypergraph_on_succ`, supporting).** For every vertex type `V` with decidable equality, every simple linear hypergraph `H` on `V`, every subset `S ⊆ H.edges`, and every integer `t ≥ 1` with `|S| = t + 1`, if every single-edge deletion `H.restrict (S \ {e})` (`e ∈ S`) is `(t - 1)`-edge-colorable, then `H.restrict S` is `(t - 1)`-edge-colorable.

**C11 (Corollary of Theorem 2 — `ErdosFaberLovasz.minRankFour_colorable_le_18`, main).** For every finite vertex type `V` of cardinality `n` with `1 ≤ n ≤ 18` and every simple linear hypergraph `H` on `V` whose hyperedges all have size `|e| ≥ 4`, `H` is `n`-edge-colorable (`EdgeColorable H n`).

**C12 (Lemma 15 — `ErdosFaberLovasz.fano_subplane_degree_obstruction_n13`, supporting).** No 3-uniform simple linear hypergraph `H` on a 13-element finite vertex type `V` can simultaneously contain an embedded Fano subplane `(U, F)` (`IsFanoSubplane H U F`) and a nonempty edge subset `S ⊆ H.edges` in which every edge `e ∈ S` intersects at least `13` other edges of `S`.

**C13 (Theorem 6 — `ErdosFaberLovasz.chiPrime_Hnk_spec`, main).** For all integers `n ≥ 3` and `2 ≤ k ≤ n`, there exists a simple linear hypergraph `H` on `Fin n` satisfying `IsHnk n k H`, and every `H'` on `Fin n` satisfying `IsHnk n k H'` has chromatic index `χ'(H') = hnkChiPrimeFormula n k` (namely `1` if `k = n`; `n` if `k < n` and either `n - k` is odd or (`n` is odd, `k` is odd, and `k(k - 2) + 3 ≤ n`); and `n - 1` otherwise).

**C14 (Corollary 7 — `ErdosFaberLovasz.chiPrime_Hnk_odd_boundary_jump_three_spec`, main).** For every odd integer `k ≥ 3`, there exist single-block linear spaces `H₁` on `Fin (k(k - 2) + 2)` (`IsHnk (k(k - 2) + 2) k H₁`) and `H₂` on `Fin (k(k - 2) + 4)` (`IsHnk (k(k - 2) + 4) k H₂`) satisfying `χ'(H₁) = k(k - 2) + 1`, `χ'(H₂) = k(k - 2) + 4`, and `χ'(H₂) - χ'(H₁) = 3`.

**C15 (Proposition 9 — `ErdosFaberLovasz.disjoint4BlocksSpace_arbitrary_margin_spec`, main).** For every integer `m ≥ 2` and `n = 8m + 3`, there exists a pair-covering linear space `H` on `Fin n` satisfying `IsDisjoint4BlocksSpace m n H`, `n ≤ χ'(H)`, odd-block threshold `(∑_{e ∈ H.largeEdges} |e|(|e| - 2)) + |H.oddLargeEdges| + 2 = 8m + 2`, KPS Theorem 18 threshold `(∑_{e ∈ H.largeEdges} |e|(|e| - 2)) + |H.largeEdges| + 2 = 9m + 2`, and exact dominance margin `((∑_{e ∈ H.largeEdges} |e|(|e| - 2)) + |H.largeEdges| + 2) - n = m - 1`.

**C16 (Dual `n = 19` Certificate `H_{19, 4 ∩ 4}` — `ErdosFaberLovasz.chiPrime_H19_4cap4_spec`, supporting).** There exists a pair-covering linear space `H` on `Fin 19` satisfying `IsH19_4cap4 H` and `χ'(H) = 19`.

**C17 (Dual `n = 19` Certificate `D_{2, 19}` — `ErdosFaberLovasz.chiPrime_H19_4disj4_spec`, supporting).** There exists a pair-covering linear space `H` on `Fin 19` satisfying `IsDisjoint4BlocksSpace 2 19 H` and `χ'(H) = 19`.

**C18 (Theorem 10 — `ErdosFaberLovasz.two_stage_palette_disjoint_obstruction_general_spec`, main).** For every integer `k ≥ 3` and every odd integer `n ≥ k(k - 1) + 2`, there exists a linear space `H` on `Fin n` satisfying `IsHnk n k H`, `χ'(H.largeSubhypergraph) + χ'(H.twoEdgeShadow) = n + 1`, `n + 1 ≤ c` for every palette-disjoint two-stage `c`-edge-coloring of `H`, and non-existence of any palette-disjoint two-stage `n`-edge-coloring of `H`.

**C19 (Proposition 11(a) — `ErdosFaberLovasz.h13_ag_two_stage_barrier`, main).** There exists a 54-edge pair-covering linear space `H` on `Fin 13` satisfying `IsH13AG H` such that `ag23Color` is a proper 4-coloring of the 12 triples in `ag23Blocks`; exactly `36` 2-edges of `H` are cross-edges between `{0, ..., 8}` and `{9, ..., 12}`, each with shadow line-degree `14`, `9` available colors in `ag23AvailColors e`, and list deficit `14 + 1 - 9 = 6`; exactly `6` 2-edges of `H` lie inside `{9, ..., 12}`, each with shadow line-degree `22`, `13` available colors in `ag23AvailColors e`, and list deficit `22 + 1 - 13 = 10`; and `H` admits a global `13`-edge-coloring (`EdgeColorable H 13`).

**C20 (Proposition 11(b) — `ErdosFaberLovasz.fournier10_cyclic_core_barrier`, main).** There exists a 39-edge pair-covering linear space `H` on `Fin 10` satisfying `IsFournier10Space H` such that `fournier10Aug 0`, `fournier10Aug 1`, `fournier10Aug 2` are three pairwise edge-disjoint 3-edge subsets of `H.twoEdges`, each `insert (fournier10Block i) (fournier10Aug i)` is pairwise vertex-disjoint and covers `9` of `10` vertices, and the `27`-edge residual graph `fournier10ResEdges H` has maximum vertex degree at most `7`, exact degree `7` at vertices `7`, `8`, and `9`, and contains all three edges `{7, 8}`, `{7, 9}`, `{8, 9}` (inducing a `K_3` 3-cycle in the maximum-degree subgraph).

---

## Open Problems and Scope Not Claimed

- **Conjecture 1 (general Erdős–Faber–Lovász conjecture for unrestricted mixed-rank hypergraphs on `13 ≤ n < N_0`):** Explicitly open and NOT claimed or proved here.
- **Auxiliary computational exhibits in the companion Draft 3 paper (`paper/draft3/recompute.py`):** The paper's sharper determination `χ'(STS(13)) = 8` via Orbit-Stabilizer exhaustion of `115,200` `F_0`-completions (whereas Lean's pure-kernel `sts13_edgeColorable_13` proves `EdgeColorable H 13` directly without enumeration or `STS(13)` classification), the `16`-design `n = 13` census (Table 4), the `1,068,833` `(r, n, m)` numerical check grid, and the `28`-triple `15`-regular `n = 14` Fano witness are auxiliary paper exhibits outside the `20`-theorem Lean specification (see `ErdosFaberLovasz/BARRIERS.md`).
