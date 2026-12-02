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
# Core Public Definitions for `ErdosFaberLovasz`

Pure term-mode definitions shared verbatim between `Challenge.lean` and the proof library
`ErdosFaberLovasz` (zero `by` tactic blocks, zero auxiliary proof constants).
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

end ErdosFaberLovasz
