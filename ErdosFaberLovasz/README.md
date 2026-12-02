# `ErdosFaberLovasz` (Pure-Kernel Lean 4 Formalization)

Pure-kernel Lean 4 + Mathlib v4.35.0 formalization of all 15 proved main results (20 compared theorems in `Challenge.lean` / `comparator.json`) for small-order Erdős–Faber–Lovász regimes, with zero `sorry`, zero `admit`, zero `native_decide`, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Layout

- `ErdosFaberLovasz/Defs.lean`: Pure term-mode definitions shared verbatim with `Challenge.lean`.
- `ErdosFaberLovasz/Basic.lean`: `LinearHypergraph` lemmas, `SimpleGraph` bridges (`lineGraph`, `shadowGraph`), and calibration witnesses (`PG(2,2)`, `H_{11}^*`).
- `ErdosFaberLovasz/MatchingCapacity.lean`: Odd-block extremality (`odd_block_extremality_bound`) and exact `n = 19` dual certificates (`H_{19, 4 ∩ 4}`, `D_{2, 19}`).
- `ErdosFaberLovasz/SingleBlockHnk.lean`: Complete all-`(n, k)` chromatic index `χ'(H_{n, k})` (`chiPrime_Hnk`), including constructive König bipartite coloring and Kempe balancing.
- `ErdosFaberLovasz/MinRankFour.lean`: List-edge-coloring degeneracy and `minRankFour_colorable_le_18`.
- `ErdosFaberLovasz/ThreeUniform.lean`: 3-uniform structural bounds, Fano `n = 13` elimination (`fano_subplane_degree_obstruction_n13`), and two-stage shadow obstructions.
- `ErdosFaberLovasz/BeyondBaseline.lean`: All-`r ≥ 3` minimum-rank EFL & List-EFL (`minRankR_colorable_le`, `minRankR_listEdgeColorable_of_ne_sq`), Playfair parallelism (`affinePlane_chiPrime`), complement double-counting (`intersecting_edges_lt_sq_of_gt_rank`), universal Fano degree-sum law (`fano_sum_lineDegree_le`), Dirac's lemma (`no_critical_hypergraph_on_succ`), universal `+3` jump, arbitrary-margin family `D_{m, 8m+3}`, and all-`k ≥ 3` palette-disjoint obstruction.
- `ErdosFaberLovasz/Brooks.lean`: Self-contained Lovász proof of Brooks' theorem (`brooks_colorableOn`, `edgeColorable_of_brooks`).
- `ErdosFaberLovasz/ThreeUniform11to14.lean`: Unconditional pure-kernel 3-uniform EFL for `11 ≤ n ≤ 14` (`threeUniform_colorable_11_to_14`, `threeUniform_colorable_le_14`), including elementary `STS(13)` 13-edge-colorability (`sts13_edgeColorable_13`) and matching-complement criticality elimination (`no_critical_delta_le_k_small`).
- `ErdosFaberLovasz/FiniteBarriers.lean`: Pure-kernel Proposition 11 barriers (`h13_ag_two_stage_barrier`, `fournier10_cyclic_core_barrier`) and pure-spec Comparator wrappers.
- `Challenge.lean`, `Solution.lean`, `comparator.json`: Frozen standalone Palomar specification exposing all `20` compared theorems and `34` public definitions (`20/20` Palomar Comparator PASS).
- `ErdosFaberLovasz/Sanity.lean`: `86` Sanity theorems (`35` positive tests = `34` definition tests + `k3H_edgeColorable_3`; `35` negative tests = `34` definition tests + `k3H_not_edgeColorable_2`; and `16` canonical `∃ ..., True` non-vacuity witnesses matching all `16` parameterized compared theorems; `4` closed existential theorems have `0` binders).
- `ErdosFaberLovasz/Verify.lean`: `#check` and `#print axioms` audit covering all `460` verified public declarations (`15` `.lean` files total: `13` package/verify/sanity source files + `Challenge.lean` + `Solution.lean`).
- `sources/claims.md` and `ErdosFaberLovasz/BARRIERS.md`: Canonical informal claim ledger (`C01`–`C20`) and trust-boundary / open-scope record.

## Provenance

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Conjecture 1 (general EFL for unrestricted `13 ≤ n < N_0`) remains open and is not claimed.
