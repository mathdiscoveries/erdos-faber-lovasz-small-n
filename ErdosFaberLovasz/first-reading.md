# Blind first reading: `ErdosFaberLovasz` (module `Challenge`)

Read strictly from `fidelity-packet.json`. No paper, ledger, README or proof file was
consulted.

## 1. Packet identity

| Item | Value |
|---|---|
| Canonical JSON SHA-256 (recomputed) | `8d50fe7fb170419c03e5aff233d6286a1900fbe6d0b66bc5b265a497c9f5bb34` (matches) |
| Raw file SHA-256 (recomputed) | `d141dd0369604eebc0e9029734aa96c34fc4db22bedf050132780b0388d3908a` (matches) |
| Definitions / structures | 34 |
| Theorems | 20 |
| Kernel footguns | 12 |

The explicit finite objects (edge counts, Aug sets, residual degrees, AG(2,3) colour
properness, line degrees and available colours) were also cross-checked by a short
Python enumeration of the literal sets. Every concrete count asserted in the theorem
statements agrees with that enumeration. This is a consistency check of the statements,
not a proof.

## 2. Definitions (34)

**Core structure and sub-hypergraphs (10).**
- `LinearHypergraph V`: `edges : Finset (Finset V)`, every edge has size ≥ 2, and two
  distinct edges share ≤ 1 vertex. The vertex set is the whole type `V`, so isolated
  vertices are allowed and are counted by `Fintype.card V`. A structure is determined by its edges.
- `restrict S hS`: same `V`, edges `S ⊆ H.edges`. Its name shadows `Finset.restrict`.
- `largeEdges` (size ≥ 3), `oddLargeEdges` (odd size ≥ 3), `twoEdges` (size = 2);
  `largeSubhypergraph` and `twoEdgeShadow` are the matching restrictions.
- `lineDegree e`: the number of edges `f ≠ e` meeting `e` (`e` may be any finset).
- `IsPairCovering`: every two distinct vertices of `V` lie in a common edge. With
  linearity, that edge is unique.
- `uncoveredPairs L` (needs `[Fintype V]`): the 2-subsets of `V` contained in no member of `L`.

**Colouring (6).**
- `IsSubtypeEdgeColoring H k c`, `c : ↥H.edges → Fin k`: intersecting distinct edges
  get distinct colours.
- `EdgeColorable H k`: such a `c` exists. `k = 0` holds iff there are no edges. The
  property is monotone in `k` and always holds at `k = |edges|`.
- `chiPrime H = sInf {k | EdgeColorable H k}` on ℕ. The junk value `sInf ∅ = 0` can
  never occur, because the set always contains `|edges|`. So `chiPrime` is the true
  chromatic index (0 for an edgeless `H`).
- `IsListEdgeColoring H L c`: lists `L : Finset V → Finset α` are defined on all finsets;
  each colour comes from its edge's list, and the colouring is proper.
- `ListEdgeColorable H k`: for every ℕ-valued list assignment with lists of size ≥ k on
  every edge, a list colouring exists. The palette is ℕ, not `Fin k`. This implies
  `EdgeColorable H k` (take constant lists {0..k-1}).
- `IsPaletteDisjointTwoStageColoring H k c`: proper, and every edge of size ≥ 3 has a
  colour different from every 2-edge, whether or not they intersect.

**Fano subplane (1).**
- `IsFanoSubplane H U F`: `|U| = 7`, `F ⊆ edges`, `|F| = 7`, and each member is a
  3-subset of `U`. The definition does not ask for pair coverage, but linearity forces
  the 21 pairs of the 7 triples to be distinct, so they are all C(7,2) = 21 pairs of `U`.
  `F` is therefore a Fano plane.

**Single block `H(n,k)` (4).**
- `blockFinset n k = {v : Fin n | v < k}`, of size `min(k,n)`.
- `hnkTwoEdges n k`: all pairs not inside the block.
- `IsHnk n k H`: the edges are the block plus those pairs. No `H` satisfies this if
  `min(k,n) ≤ 1` (rank ≥ 2 fails). If `k ≥ n`, `H` is a single edge.
- `hnkChiPrimeFormula n k`: 1 if `k = n`. Otherwise it is `n` if `n − k` is odd or
  (`n` odd, `k` odd, `k(k−2)+3 ≤ n`); otherwise `n − 1`. The subtractions are truncated:
  for `k > n`, `n − k = 0` and the formula does not return 1. The theorem that uses it
  guards `2 ≤ k ≤ n`.

**4-blocks (4).**
- `disjoint4BlockEdges m n`: the image over `i < m` of `{4i..4i+3} ∩ Fin n`. Blocks are
  truncated or empty if `4m > n`.
- `IsDisjoint4BlocksSpace m n H`: those blocks plus their uncovered pairs.
- `h19_4cap4BlockEdges = {{0,1,2,3},{3,4,5,6}}` (the two blocks share vertex 3).
- `IsH19_4cap4`: those blocks plus all uncovered pairs (161 edges).

**H13AG (4).**
- `ag23Blocks`: the 12 lines of AG(2,3) on {0..8}, in four parallel classes.
- `ag23Color : Finset (Fin 13) → Fin 4`: one colour per parallel class. The fallback
  colour 3 is also returned for non-blocks.
- `ag23AvailColors e`: the colours in `Fin 13` whose ℕ value differs from the ℕ value of
  the ag23 colour of every block meeting `e`.
- `IsH13AG`: the blocks plus all uncovered pairs (54 edges).

**Fournier10 (5).**
- `fournier10Block` / `fournier10Blocks`: {0,1,2}, {0,3,4}, {1,3,5}.
- `fournier10Aug i`: three disjoint pairs, disjoint from block `i`.
- `IsFournier10Space`: the blocks plus all uncovered pairs (39 edges).
- `fournier10ResEdges H`: the two-edges minus the 9 Aug pairs.

## 3. Theorems (20)

**Upper bounds of Erdős–Faber–Lovász type (`EdgeColorable H n` with `n = |V|`).**
- `threeUniform_colorable_le_10`, `threeUniform_colorable_11_to_14`,
  `threeUniform_colorable_le_14`: 3-uniform, `n ∈ [1,10]`, `[11,14]` and `[1,14]`
  respectively. The last is the union of the first two.
- `minRankR_colorable_le`: `r ≥ 3`, every edge has size ≥ r, and `1 ≤ n ≤ r² + r − 2`.
- `minRankFour_colorable_le_18` is its `r = 4` instance (18 = 16 + 4 − 2).
- `minRankR_listEdgeColorable_of_ne_sq`: the same hypotheses plus `n ≠ r²` give
  `ListEdgeColorable H n` (ℕ-palette lists). The case `n = r²` is explicitly excluded.
- None of these assumes pair-covering. `n` counts all of `V`, including isolated vertices.

**Exact values and lower bounds.**
- `affinePlane_chiPrime`: `r ≥ 2`, `|V| = r²`, pair-covering and `r`-uniform give
  `chiPrime = r + 1`. This is vacuous for orders with no affine plane.
- `odd_block_extremality_bound`: pair-covering, `n` odd, `n ≥ 3`, and
  `Σ_large |e|(|e|−2) + |oddLarge| + 2 ≤ n` give `¬ EdgeColorable H (n − 1)`. This is a
  lower bound `chiPrime ≥ n`, not an equality.
- `chiPrime_Hnk_spec`: for `3 ≤ n` and `2 ≤ k ≤ n`, an `H(n,k)` exists and every `H(n,k)`
  has `chiPrime` equal to the formula.
- `chiPrime_Hnk_odd_boundary_jump_three_spec`: `k` odd, `k ≥ 3`. Then χ′ is `k(k−2)+1` at
  `n = k(k−2)+2` and `k(k−2)+4` at `n = k(k−2)+4`, so it jumps by 3 when `n` grows by 2.
  The difference conjunct is redundant and untruncated. Example `k = 3`: 4 at n = 5, 7 at n = 7.
- `chiPrime_H19_4cap4_spec`, `chiPrime_H19_4disj4_spec`: both explicit 19-vertex spaces
  (two 4-blocks sharing a vertex, or disjoint) are pair-covering with `chiPrime = 19`.
- `disjoint4BlocksSpace_arbitrary_margin_spec`: for `m ≥ 2` and `n = 8m + 3` (a `have`
  binding) the following hold.
  - The space is pair-covering and `n ≤ chiPrime` (a bound only).
  - The odd-block quantity is `8m + 2 ≤ n`.
  - The alternative quantity `Σ + |large| + 2 = 9m + 2` exceeds `n` by exactly `m − 1`.
    That difference is genuine because `m ≥ 2`.

**Structural lemmas and obstructions.**
- `intersecting_edges_lt_sq_of_gt_rank`: `r ≥ 3`, `|V| = r²`, an edge `e` with
  `|e| ≥ r+1`, and `S ⊆ edges∖{e}` with all sizes ≥ r. Then fewer than `r²` members of
  `S` meet `e`.
- `no_critical_hypergraph_on_succ`: there is **no `[Fintype V]`**. If `|S| = t+1`,
  `t ≥ 1`, and every `S∖{e}` is `(t−1)`-colourable, then `S` is `(t−1)`-colourable. At
  `t = 1` the palette is `Fin 0` and each `S∖{e}` has one edge, so the hypothesis is
  unsatisfiable and **the statement is vacuous**. `t = 2` is the first non-vacuous case.
- `fano_sum_lineDegree_le`: 3-uniform with a Fano subplane gives
  `Σ_{ℓ∈F} lineDegree ℓ + 9·#{edges ⊆ V∖U} ≤ 42 + 3·C(|V|−7, 2)`.
  - `|V| − 7` is untruncated because `U ⊆ V`.
  - The `∖F` is redundant.
  - Both sides equal 42 when `|V| = 7`.
- `fano_subplane_degree_obstruction_n13`: `|V| = 13`, 3-uniform, with a Fano subplane.
  Then any nonempty `S ⊆ edges` in which every member meets ≥ 13 others of `S` yields
  **`False`**. In other words, the hypotheses are jointly inconsistent: no such `S`
  exists. Pair-covering is not assumed.
- `two_stage_palette_disjoint_obstruction_general_spec`: `n` odd, `k ≥ 3` and
  `k(k−1)+2 ≤ n` give an `H(n,k)` with the following properties.
  - `chiPrime(large) + chiPrime(2-shadow) = n + 1`.
  - Every palette-disjoint two-stage colouring uses `≥ n + 1` colours. This is
    quantified over all `c`.
  - No palette-disjoint colouring uses exactly `n` colours (a redundant restatement).
  - The guards make `hnkChiPrimeFormula n k = n`, so by `chiPrime_Hnk_spec` the
    unconstrained χ′ is `n`. This theorem does not state that itself.
- `h13_ag_two_stage_barrier`: the explicit 13-vertex space has the following properties.
  - It is pair-covering with 54 edges, and `ag23Color` properly colours the triples.
  - It has 36 mixed 2-edges, each with shadow lineDegree 14, 9 available colours and
    deficit `14+1−9 = 6`.
  - It has 6 pure 2-edges on {9..12}, each with lineDegree 22, 13 available colours and
    deficit 10.
  - `EdgeColorable H 13`.
  - The deficits are stated but are not formally tied to any non-extension claim for
    the ag23 colouring.
- `fournier10_cyclic_core_barrier`: the explicit 10-vertex space has the following
  properties.
  - It has 39 edges and is pair-covering.
  - The three Aug matchings lie in the 2-edges, have 3 pairs each and are pairwise
    disjoint. Each block plus its Aug set consists of pairwise disjoint sets covering
    9 vertices.
  - It has 27 residual 2-edges.
  - Every vertex has residual degree **≤ 7**, and vertices **7, 8, 9 have exactly 7**.
    The others have 4 to 6 by enumeration, but the statement does not assert that.
  - The triangle {7,8},{7,9},{8,9} is residual.
  - No chromatic conclusion is stated.

## 4. Kernel footguns (12), checked independently

| # | Declaration | Kind | Reading |
|---|---|---|---|
| 1 | `LinearHypergraph.restrict` | shadows `Finset.restrict` | Benign. It is used only as `H.restrict` (dot notation on the structure). |
| 2 | `chiPrime` | `InfSet.sInf` junk value | Benign. The set always contains `|edges|`, so it is nonempty and the result is a true minimum. |
| 3 | `chiPrime_Hnk_odd_boundary_jump_three_spec` | ℕ subtraction | Benign. `k − 2 ≥ 1`, and the χ′ difference is 3 by the stated values. |
| 4 | `disjoint4BlocksSpace_arbitrary_margin_spec` | ℕ subtraction | Benign. `|e| − 2` holds on 4-blocks; `9m+2 − (8m+3) = m−1` and `m − 1` are untruncated since `m ≥ 2`. |
| 5 | `fano_sum_lineDegree_le` | ℕ subtraction | Benign. `|V| ≥ |U| = 7`. |
| 6 | `h13_ag_two_stage_barrier` | ℕ subtraction | Benign. `15 − 9` and `23 − 13` are genuine. |
| 7 | `hnkChiPrimeFormula` | ℕ subtraction | Truncates for `k > n` (`n − k = 0`) and `k < 2`. Guarded by `2 ≤ k ≤ n` in `chiPrime_Hnk_spec`, its only theorem use. |
| 8 | `minRankR_colorable_le` | ℕ subtraction | Benign. `r² + r − 2` with `r ≥ 3`. |
| 9 | `minRankR_listEdgeColorable_of_ne_sq` | ℕ subtraction | Benign (same as #8). |
| 10 | `no_critical_hypergraph_on_succ` | ℕ subtraction | `t − 1` is untruncated since `t ≥ 1`, but **at `t = 1` the statement is vacuous** (`Fin 0` palette). |
| 11 | `odd_block_extremality_bound` | ℕ subtraction | Benign. `|e| ≥ 3` and `n ≥ 3`. |
| 12 | `two_stage_palette_disjoint_obstruction_general_spec` | ℕ subtraction | Benign. `k ≥ 3`. |

No footgun changes the meaning of a guarded statement. The substantive edge cases are
these:
- the vacuous `t = 1` instance of `no_critical_hypergraph_on_succ`;
- the vacuity of `affinePlane_chiPrime` for orders with no affine plane;
- the lower-bound-only conclusions (`odd_block_extremality_bound` and the
  `n ≤ chiPrime` conjunct of the margin spec);
- the `False` conclusion of the n = 13 Fano obstruction, which asserts that its
  hypotheses are inconsistent.
