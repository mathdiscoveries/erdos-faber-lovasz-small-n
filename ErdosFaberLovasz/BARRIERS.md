# Trust Boundaries, Upgrades from Draft 3, and Open Scope (`ErdosFaberLovasz`)

All **15/15 proved main results and structural pillars** of the companion manuscript (`20/20` compared theorems in `Challenge.lean` / `comparator.json`, `34` pure term-mode public definitions in `Defs.lean`) are proved **unconditionally in pure-kernel Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`)** with **zero `sorry`** (outside `Challenge.lean`), **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and **zero external `Hyp` bundles** (`460` verified public declarations in `ErdosFaberLovasz/Verify.lean`, `86` Sanity theorems: `16/16` canonical `∃ ..., True` non-vacuity witnesses + `35` positive tests + `35` negative tests; `20/20` Palomar Comparator PASS; standard axioms `{propext, Classical.choice, Quot.sound}` only).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## 1. Previously Outside Lean in Draft 3, Now Proved Unconditionally in Pure-Kernel Lean 4

In Draft 3 (`paper/draft3/trust-boundary.json`), `13` of `15` proved main results were formalized in pure-kernel Lean 4 (`257` declarations), leaving Proposition 5 (`written` + `recompute.py`) and Proposition 11 (`cert_only` in `recompute.py`) outside Lean. Both are now proved unconditionally in pure-kernel Lean 4:

1. **Proposition 5 (`threeUniform_colorable_11_to_14` and unified `threeUniform_colorable_le_14`):**
   - `ErdosFaberLovasz/Brooks.lean` formalizes Lovász's (1975) proof of Brooks' theorem (`brooks_colorableOn`, `edgeColorable_of_brooks`) directly in pure-kernel Lean 4 + Mathlib `v4.35.0` without external graph-coloring axioms.
   - `ErdosFaberLovasz/ThreeUniform11to14.lean` settles `n = 12` (Brooks' theorem), `n = 14` (Max-Cut halving + Brooks' theorem), `n = 11` (matching-complement criticality elimination + Dirac's lemma), and `n = 13` (Fano `K_7` elimination + Max-Cut halving + Brooks' theorem + matching-complement bounds + an elementary pure-kernel proof `sts13_edgeColorable_13` that every Steiner triple system `STS(13)` is `13`-edge-colorable via 4 pairwise-disjoint 3-matchings and 6-clique augmenting paths — requiring neither `STS(13)` isomorphism classification nor brute-force search).
2. **Proposition 11(a)–(b) (`h13_ag_two_stage_barrier`, `fournier10_cyclic_core_barrier`):**
   - `ErdosFaberLovasz/FiniteBarriers.lean` proves both finite two-stage barriers unconditionally in the pure kernel (using `decide` / explicit list-based witnesses with zero `native_decide`), along with pure-spec comparator wrappers (`chiPrime_Hnk_spec`, `chiPrime_Hnk_odd_boundary_jump_three_spec`, `disjoint4BlocksSpace_arbitrary_margin_spec`, `two_stage_palette_disjoint_obstruction_general_spec`, `chiPrime_H19_4cap4_spec`, `chiPrime_H19_4disj4_spec`) expressed strictly over `Defs.lean` / `Challenge.lean`.

## 2. External Hypotheses & Non-Vacuity Coverage

- **External hypotheses:** **None (`external_hypotheses = []`).** Every one of the `20` compared theorems is unconditionally proved from Lean 4 + Mathlib `v4.35.0` with zero cited external `Prop` hypotheses and zero `Hyp` bundles.
- **Non-vacuity witnesses (`Sanity.lean`):** Every one of the `16` binder-bearing compared theorems has a kernel-matched `∃ ..., True` non-vacuity witness `ErdosFaberLovasz.nonvac_<short_name>` in `ErdosFaberLovasz/Sanity.lean` (including `nonvac_minRankR_listEdgeColorable_of_ne_sq` covering all `14` WHNF binders including the list assignment `L`, and `nonvac_fano_subplane_degree_obstruction_n13` covering all `12` non-contradictory binders prior to the refuted `hminDeg` on the `False`-concluding theorem). The `4` remaining compared theorems (`chiPrime_H19_4cap4_spec`, `chiPrime_H19_4disj4_spec`, `h13_ag_two_stage_barrier`, `fournier10_cyclic_core_barrier`) are closed existential statements with `0` binders.

## 3. Spec Footgun Summary (`12` Static ∪ Kernel Entries)

All `12` spec footguns flagged by static `check-lean -s` (`10`) and kernel `fidelity-packet.json` (`12`) are cleanly guarded:
- `1` `shadows_library_name` (`LinearHypergraph.restrict` vs `Finset.restrict`): strictly namespaced on `LinearHypergraph` with disjoint signature.
- `1` `junk_value_api` (`InfSet.sInf` in `chiPrime`): `{k : ℕ | EdgeColorable H k}` is always nonempty because `H.edges` is a `Finset` and `edgeColorable_card_edges H` exhibits a trivial `H.edges.card`-coloring, so `sInf` on `ℕ` never hits the empty-set junk value `0`.
- `10` `nat_truncating_sub` entries: every `Nat` subtraction in `Challenge.lean` is guarded at every compared use site by explicit inequalities (`3 ≤ r`, `2 ≤ k ≤ n`, `3 ≤ n`, `3 ≤ k`, `1 ≤ t`, `2 ≤ m`, `e ∈ H.largeEdges ⇒ 3 ≤ e.card`, `IsFanoSubplane ⇒ 7 = U.card ≤ Fintype.card V`, or paired with exact numeric equalities `14 + 1 - 9 = 6`, `22 + 1 - 13 = 10`, `k(k-2)+4 - (k(k-2)+1) = 3`, `(9m+2) - (8m+3) = m - 1`).

## 4. Open Problems and Scope Outside the 20-Theorem Compared Specification

- **Conjecture 1 (general Erdős–Faber–Lovász conjecture for unrestricted mixed-rank hypergraphs on `13 ≤ n < N_0`):** Explicitly open and NOT claimed or formalized here.
- **Auxiliary computational exhibits in Draft 3 (`paper/draft3/recompute.py`):**
  - Exact chromatic index `χ'(STS(13)) = 8` for both isomorphism classes via Orbit-Stabilizer exhaustion of `115,200` `F_0`-completions (Lean proves `EdgeColorable H 13`, which is all that Proposition 5 / EFL at `n = 13` requires).
  - Table 4's `16`-design `n = 13` census (`10` tight `χ' = 13`, `6` sub-tight), Table 1 calibration linear spaces, the `1,068,833`-triple `(r, n, m)` verification grid, and the `28`-triple `15`-regular `n = 14` Fano witness.
- **Minor statement-level notes (non-blocking):**
  - `fournier10_cyclic_core_barrier` certifies `deg_{G_res}(v) ≤ 7` for all `v : Fin 10`, exact degree `7` on `7, 8, 9`, and the triangle `{7, 8}, {7, 9}, {8, 9} ∈ G_res` (which already violates Fournier's acyclic maximum-degree-subgraph condition); the stronger remark in Draft 3 prose that `{7, 8, 9}` are the *only* degree-`7` vertices (degrees `(4, 4, 5, 4, 5, 5, 6, 7, 7, 7)`) is an immediate arithmetic fact on the explicit 27-edge residual set rather than an extra conjunct of `Challenge.lean`.
  - `no_critical_hypergraph_on_succ` admits `t = 1` vacuously (no 1-edge hypergraph is 0-colorable) and is witnessed non-vacuously at `t = 2` on `disj3H6` in `Sanity.lean`.
  - `paper/draft3/` retains its frozen historical Draft 3 receipt (`257` declarations before the `Brooks.lean` / `ThreeUniform11to14.lean` / `FiniteBarriers.lean` upgrade); updating the manuscript to Draft 4 is downstream of this Lean audit.
