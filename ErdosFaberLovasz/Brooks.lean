/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosFaberLovasz.Basic
public import Mathlib.Logic.Relation

import Mathlib.Tactic

/-!
# Brooks' Theorem for Finite Simple Graphs (`Δ ≥ 3`)

Self-contained pure-kernel Lean 4 formalization of Lovász's (1975) proof of Brooks' theorem
(`brooks_colorableOn` and `brooks_colorable`): every finite simple graph `G` with maximum degree
at most `Δ` (`3 ≤ Δ`) and no `(Δ + 1)`-clique is `Δ`-colorable.

Generated and checked by AI systems.
-/

@[expose] public section

namespace ErdosFaberLovasz

open Finset

section Brooks

variable {V : Type*} [DecidableEq V]

/-- Proper `k`-coloring of a `SimpleGraph V` restricted to a finite vertex subset `S`. -/
def ColorableOn (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

/-- Degree of a vertex `v` inside a finite subset `S`. -/
def degOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

/-- Reachability inside a finite subset `S` via `G`-edges. -/
def ReachableOn (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) u v

/-- Connectedness of the induced subgraph on `S`. -/
def ConnectedOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, ReachableOn G S u v

theorem reachableOn_symm {G : SimpleGraph V} {S : Finset V} {u v : V}
    (h : ReachableOn G S u v) : ReachableOn G S v u := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head ⟨hbc.2.1, hbc.1, G.adj_symm hbc.2.2⟩ ih

theorem reachableOn_mono {G : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T) {u v : V}
    (h : ReachableOn G S u v) : ReachableOn G T u v := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .tail ih ⟨hST hbc.1, hST hbc.2.1, hbc.2.2⟩

theorem connectedOn_iff_no_cut {G : SimpleGraph V} {S : Finset V} (hne : S.Nonempty) :
    ConnectedOn G S ↔
      ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty → ∃ a ∈ A, ∃ b ∈ S \ A, G.Adj a b := by
  constructor
  · intro hconn A hAS hAne hSne
    obtain ⟨a₀, ha₀⟩ := hAne
    obtain ⟨b₀, hb₀⟩ := hSne
    have hreach := hconn.2 a₀ (hAS ha₀) b₀ (mem_sdiff.mp hb₀).1
    have hstep : ∀ {x y : V}, ReachableOn G S x y → x ∈ A → y ∉ A →
        ∃ a ∈ A, ∃ b ∈ S \ A, G.Adj a b := by
      intro x y hxy hxA hyA
      induction hxy with
      | refl => exact absurd hxA hyA
      | @tail p q _ hpq ih =>
        by_cases hpA : p ∈ A
        · exact ⟨p, hpA, q, mem_sdiff.mpr ⟨hpq.2.1, hyA⟩, hpq.2.2⟩
        · exact ih hpA
    exact hstep hreach ha₀ (mem_sdiff.mp hb₀).2
  · intro hnocut
    refine ⟨hne, fun u hu v hv => ?_⟩
    classical
    let A := S.filter (fun w => ReachableOn G S u w)
    have hAS : A ⊆ S := filter_subset _ _
    have huA : u ∈ A := mem_filter.mpr ⟨hu, .refl⟩
    by_contra hnot
    have hvSA : v ∈ S \ A := mem_sdiff.mpr ⟨hv, fun hvA => hnot (mem_filter.mp hvA).2⟩
    obtain ⟨a, haA, b, hbSA, hab⟩ := hnocut A hAS ⟨u, huA⟩ ⟨v, hvSA⟩
    have ha_reach : ReachableOn G S u a := (mem_filter.mp haA).2
    have hb_reach : ReachableOn G S u b :=
      ha_reach.tail ⟨hAS haA, (mem_sdiff.mp hbSA).1, hab⟩
    exact (mem_sdiff.mp hbSA).2 (mem_filter.mpr ⟨(mem_sdiff.mp hbSA).1, hb_reach⟩)

theorem colorableOn_mono {G : SimpleGraph V} {S T : Finset V} {k : ℕ}
    (hST : S ⊆ T) (hc : ColorableOn G T k) : ColorableOn G S k := by
  rcases hc with ⟨c, hc⟩
  exact ⟨c, fun u hu v hv hadj => hc u (hST hu) v (hST hv) hadj⟩

theorem colorableOn_empty (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    ColorableOn G ∅ k :=
  ⟨fun _ => ⟨0, hk⟩, fun _ hu => (notMem_empty _ hu).elim⟩

theorem colorableOn_insert_of_deg_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} {k : ℕ}
    (hcol : ColorableOn G (S.erase v) k)
    (hdeg : degOn G S v < k) : ColorableOn G S k := by
  rcases hcol with ⟨c, hc⟩
  let N := (S.erase v).filter (G.Adj v)
  have hNcard : (N.image c).card < (univ : Finset (Fin k)).card := by
    calc (N.image c).card ≤ N.card := card_image_le
      _ ≤ degOn G S v := card_le_card (filter_subset_filter _ (erase_subset v S))
      _ < k := hdeg
      _ = (univ : Finset (Fin k)).card := by simp
  obtain ⟨col, _, hcol_not⟩ := exists_mem_notMem_of_card_lt_card hNcard
  refine ⟨Function.update c v col, fun a ha b hb hadj => ?_⟩
  by_cases hav : a = v
  · subst hav
    have hbv : b ≠ a := fun h => G.loopless.irrefl a (h ▸ hadj)
    rw [Function.update_self, Function.update_of_ne hbv]
    intro heq
    apply hcol_not
    exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hbv, hb⟩, hadj⟩, heq.symm⟩
  · by_cases hbv : b = v
    · subst hbv
      rw [Function.update_self, Function.update_of_ne hav]
      intro heq
      apply hcol_not
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_erase.mpr ⟨hav, ha⟩, G.adj_symm hadj⟩, heq⟩
    · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
      exact hc a (mem_erase.mpr ⟨hav, ha⟩) b (mem_erase.mpr ⟨hbv, hb⟩) hadj

/-- Glue two `k`-colorings across a single cut-vertex `c` when there are no edges between `A` and
`B`. -/
theorem colorableOn_union_of_cut_vertex {G : SimpleGraph V} {A B : Finset V} {x : V} {k : ℕ}
    (hxA : x ∉ A) (hxB : x ∉ B) (hAB : Disjoint A B)
    (hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hA : ColorableOn G (insert x A) k) (hB : ColorableOn G (insert x B) k) :
    ColorableOn G (insert x (A ∪ B)) k := by
  rcases hA with ⟨c₁, hc₁⟩
  rcases hB with ⟨c₂, hc₂⟩
  let σ : Equiv.Perm (Fin k) := Equiv.swap (c₂ x) (c₁ x)
  let c₂' : V → Fin k := fun v => σ (c₂ v)
  have hc₂'x : c₂' x = c₁ x := Equiv.swap_apply_left (c₂ x) (c₁ x)
  refine ⟨fun v => if v ∈ A then c₁ v else c₂' v, fun a ha b hb hadj => ?_⟩
  have hmem : ∀ w ∈ insert x (A ∪ B), w = x ∨ w ∈ A ∨ w ∈ B := by
    intro w hw
    simp only [mem_insert, mem_union] at hw
    exact hw
  rcases hmem a ha with rfl | haA | haB <;> rcases hmem b hb with rfl | hbA | hbB
  · exact (G.irrefl hadj).elim
  · simp only [hxA, ↓reduceIte, hbA, hc₂'x]
    exact hc₁ _ (mem_insert_self _ _) _ (mem_insert_of_mem hbA) hadj
  · simp only [hxA, ↓reduceIte, disjoint_right.mp hAB hbB]
    intro heq
    exact hc₂ _ (mem_insert_self _ _) _ (mem_insert_of_mem hbB) hadj (σ.injective heq)
  · simp only [haA, ↓reduceIte, hxA, hc₂'x]
    exact hc₁ _ (mem_insert_of_mem haA) _ (mem_insert_self _ _) hadj
  · simp only [haA, hbA, ↓reduceIte]
    exact hc₁ _ (mem_insert_of_mem haA) _ (mem_insert_of_mem hbA) hadj
  · exact (hnoedge a haA b hbB hadj).elim
  · simp only [disjoint_right.mp hAB haB, ↓reduceIte, hxA]
    intro heq
    exact hc₂ _ (mem_insert_of_mem haB) _ (mem_insert_self _ _) hadj (σ.injective heq)
  · exact (hnoedge b hbA a haB (G.adj_symm hadj)).elim
  · simp only [disjoint_right.mp hAB haB, disjoint_right.mp hAB hbB, ↓reduceIte]
    intro heq
    exact hc₂ a (mem_insert_of_mem haB) b (mem_insert_of_mem hbB) hadj (σ.injective heq)

/-- Lovász tree-peel coloring lemma: if `u, v, x ∈ S` satisfy `¬ G.Adj u v`, `G.Adj x u`,
`G.Adj x v`, `degOn G S w ≤ Δ` for all `w ∈ S`, and `(S.erase u).erase v` is connected, then
`S` is `Δ`-colorable. -/
theorem colorableOn_of_lovasz_triple (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ w ∈ S, degOn G S w ≤ Δ)
    {x u v : V} (hxS : x ∈ S) (huS : u ∈ S) (hvS : v ∈ S)
    (huv : u ≠ v) (hnuv : ¬ G.Adj u v) (hxu : G.Adj x u) (hxv : G.Adj x v)
    (hconn : ConnectedOn G ((S.erase u).erase v)) :
    ColorableOn G S Δ := by
  classical
  have hxu_ne : x ≠ u := fun h => G.loopless.irrefl u (h ▸ hxu)
  have hxv_ne : x ≠ v := fun h => G.loopless.irrefl v (h ▸ hxv)
  let T := (S.erase u).erase v
  have hxT : x ∈ T := mem_erase.mpr ⟨hxv_ne, mem_erase.mpr ⟨hxu_ne, hxS⟩⟩
  have hTS : T ⊆ S := Subset.trans (erase_subset _ _) (erase_subset _ _)
  let Good : Finset V → Prop := fun B =>
    B ⊆ T ∧ x ∈ B ∧
      ∀ c : V → Fin Δ, (∀ a ∈ S \ B, ∀ b ∈ S \ B, G.Adj a b → c a ≠ c b) →
        c u = c v → ColorableOn G S Δ
  have hGood_x : Good {x} := by
    refine ⟨singleton_subset_iff.mpr hxT, mem_singleton_self x, fun c hc hcuv => ?_⟩
    let N := S.filter (G.Adj x)
    have huN : u ∈ N := mem_filter.mpr ⟨huS, hxu⟩
    have hvN : v ∈ N := mem_filter.mpr ⟨hvS, hxv⟩
    have himg_eq : N.image c = (N.erase u).image c := by
      ext col
      simp only [mem_image, mem_erase]
      constructor
      · rintro ⟨w, hwN, rfl⟩
        by_cases hwu : w = u
        · subst hwu; exact ⟨v, ⟨huv.symm, hvN⟩, hcuv.symm⟩
        · exact ⟨w, ⟨hwu, hwN⟩, rfl⟩
      · rintro ⟨w, ⟨_, hwN⟩, rfl⟩
        exact ⟨w, hwN, rfl⟩
    have hcard_lt : (N.image c).card < (univ : Finset (Fin Δ)).card := by
      rw [himg_eq]
      have her : (N.erase u).card + 1 = N.card := card_erase_add_one huN
      have hNle : N.card ≤ Δ := hdeg x hxS
      calc ((N.erase u).image c).card ≤ (N.erase u).card := card_image_le
        _ < Δ := by omega
        _ = (univ : Finset (Fin Δ)).card := by simp
    obtain ⟨col, _, hcol_not⟩ := exists_mem_notMem_of_card_lt_card hcard_lt
    refine ⟨Function.update c x col, fun a ha b hb hadj => ?_⟩
    by_cases hax : a = x
    · subst hax
      have hbx : b ≠ a := fun h => G.loopless.irrefl a (h ▸ hadj)
      rw [Function.update_self, Function.update_of_ne hbx]
      intro heq
      exact hcol_not (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hadj⟩, heq.symm⟩)
    · by_cases hbx : b = x
      · subst hbx
        rw [Function.update_self, Function.update_of_ne hax]
        intro heq
        exact hcol_not (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, G.adj_symm hadj⟩, heq⟩)
      · rw [Function.update_of_ne hax, Function.update_of_ne hbx]
        exact hc a (mem_sdiff.mpr ⟨ha, by simp [hax]⟩) b (mem_sdiff.mpr ⟨hb, by simp [hbx]⟩) hadj
  let Cands := T.powerset.filter Good
  have hCands_ne : Cands.Nonempty :=
    ⟨{x}, mem_filter.mpr ⟨mem_powerset.mpr hGood_x.1, hGood_x⟩⟩
  obtain ⟨B, hBC, hBmax⟩ := Cands.exists_max_image Finset.card hCands_ne
  have hBgood : Good B := (mem_filter.mp hBC).2
  have hBT : B ⊆ T := hBgood.1
  have hB_eq_T : B = T := by
    by_contra hne
    have hTB_ne : (T \ B).Nonempty := sdiff_nonempty.mpr fun hsub => hne (Subset.antisymm hBT hsub)
    obtain ⟨b₀, hb₀B, w, hwTB, hbw⟩ :=
      (connectedOn_iff_no_cut ⟨x, hxT⟩).mp hconn B hBT ⟨x, hBgood.2.1⟩ hTB_ne
    have hwT : w ∈ T := (mem_sdiff.mp hwTB).1
    have hwB : w ∉ B := (mem_sdiff.mp hwTB).2
    have hwS : w ∈ S := hTS hwT
    have hb₀S : b₀ ∈ S := hTS (hBT hb₀B)
    have hGood_ins : Good (insert w B) := by
      refine ⟨insert_subset hwT hBT, mem_insert_of_mem hBgood.2.1, fun c hc hcuv => ?_⟩
      let Nw := (S \ insert w B).filter (G.Adj w)
      have hNw_sub : Nw ⊆ (S.filter (G.Adj w)).erase b₀ := by
        intro z hz
        rw [mem_filter, mem_sdiff] at hz
        refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hz.1.1, hz.2⟩⟩
        intro hzb
        subst hzb
        exact hz.1.2 (mem_insert_of_mem hb₀B)
      have hb₀_in : b₀ ∈ S.filter (G.Adj w) := mem_filter.mpr ⟨hb₀S, G.adj_symm hbw⟩
      have hcard_lt : (Nw.image c).card < (univ : Finset (Fin Δ)).card := by
        have her : ((S.filter (G.Adj w)).erase b₀).card + 1 = (S.filter (G.Adj w)).card :=
          card_erase_add_one hb₀_in
        have hle : (S.filter (G.Adj w)).card ≤ Δ := hdeg w hwS
        calc (Nw.image c).card ≤ Nw.card := card_image_le
          _ ≤ ((S.filter (G.Adj w)).erase b₀).card := card_le_card hNw_sub
          _ < Δ := by omega
          _ = (univ : Finset (Fin Δ)).card := by simp
      obtain ⟨col, _, hcol_not⟩ := exists_mem_notMem_of_card_lt_card hcard_lt
      have hwu : w ≠ u := (mem_erase.mp (mem_erase.mp hwT).2).1
      have hwv : w ≠ v := (mem_erase.mp hwT).1
      apply hBgood.2.2 (Function.update c w col)
      · intro a ha b hb hadj
        have haS : a ∈ S := (mem_sdiff.mp ha).1
        have haB : a ∉ B := (mem_sdiff.mp ha).2
        have hbS : b ∈ S := (mem_sdiff.mp hb).1
        have hbB : b ∉ B := (mem_sdiff.mp hb).2
        by_cases haw : a = w
        · subst haw
          have hbw' : b ≠ a := fun h => G.loopless.irrefl a (h ▸ hadj)
          rw [Function.update_self, Function.update_of_ne hbw']
          intro heq
          apply hcol_not
          refine mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbS, ?_⟩, hadj⟩, heq.symm⟩
          simp [hbw', hbB]
        · by_cases hbw' : b = w
          · subst hbw'
            rw [Function.update_self, Function.update_of_ne haw]
            intro heq
            apply hcol_not
            refine mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_sdiff.mpr ⟨haS, ?_⟩, G.adj_symm hadj⟩, heq⟩
            simp [haw, haB]
          · rw [Function.update_of_ne haw, Function.update_of_ne hbw']
            exact hc a (mem_sdiff.mpr ⟨haS, by simp [haw, haB]⟩)
              b (mem_sdiff.mpr ⟨hbS, by simp [hbw', hbB]⟩) hadj
      · rw [Function.update_of_ne hwu.symm, Function.update_of_ne hwv.symm]
        exact hcuv
    have hins_mem : insert w B ∈ Cands :=
      mem_filter.mpr ⟨mem_powerset.mpr hGood_ins.1, hGood_ins⟩
    have hle := hBmax (insert w B) hins_mem
    rw [card_insert_of_notMem hwB] at hle
    omega
  rw [hB_eq_T] at hBgood
  apply hBgood.2.2 (fun _ => ⟨0, hΔ⟩)
  · intro a ha b hb hadj
    exfalso
    have hST_pair : ∀ z ∈ S \ T, z = u ∨ z = v := by
      intro z hz
      rw [mem_sdiff] at hz
      by_contra hnor
      push_neg at hnor
      exact hz.2 (mem_erase.mpr ⟨hnor.2, mem_erase.mpr ⟨hnor.1, hz.1⟩⟩)
    rcases hST_pair a ha with rfl | rfl <;> rcases hST_pair b hb with rfl | rfl
    · exact G.irrefl hadj
    · exact hnuv hadj
    · exact hnuv (G.adj_symm hadj)
    · exact G.irrefl hadj
  · rfl

/-- Auxiliary predicate: `B` is a nonempty proper separated subset of `T.erase c`. -/
def IsCutPart (G : SimpleGraph V) (T : Finset V) (c : V) (B : Finset V) : Prop :=
  c ∈ T ∧ B ⊆ T.erase c ∧ B.Nonempty ∧ ((T.erase c) \ B).Nonempty ∧
    ∀ a ∈ B, ∀ b ∈ (T.erase c) \ B, ¬ G.Adj a b

theorem isCutPart_compl {G : SimpleGraph V} {T : Finset V} {c : V} {B : Finset V}
    (h : IsCutPart G T c B) : IsCutPart G T c ((T.erase c) \ B) := by
  refine ⟨h.1, sdiff_subset, h.2.2.2.1, ?_, fun a ha b hb hadj => ?_⟩
  · have heq : (T.erase c) \ ((T.erase c) \ B) = B := Finset.sdiff_sdiff_eq_self h.2.1
    rw [heq]; exact h.2.2.1
  · have heq : (T.erase c) \ ((T.erase c) \ B) = B := Finset.sdiff_sdiff_eq_self h.2.1
    rw [heq] at hb
    exact h.2.2.2.2 b hb a ha (G.adj_symm hadj)

/-- If `T` is connected and `IsCutPart G T c B`, then `T \ B` is still connected. -/
theorem connectedOn_sdiff_of_isCutPart {G : SimpleGraph V} {T : Finset V} {c : V} {B : Finset V}
    (hconn : ConnectedOn G T) (hcut : IsCutPart G T c B) :
    ConnectedOn G (T \ B) := by
  have hcTB : c ∈ T \ B := mem_sdiff.mpr ⟨hcut.1, fun hcB => (mem_erase.mp (hcut.2.1 hcB)).1 rfl⟩
  rw [connectedOn_iff_no_cut ⟨c, hcTB⟩]
  intro A hATB hAne hQne
  by_contra hno
  push_neg at hno
  have hc_case : ∀ P ⊆ T \ B, P.Nonempty → ((T \ B) \ P).Nonempty → c ∉ P →
      (∀ a ∈ P, ∀ b ∈ (T \ B) \ P, ¬ G.Adj a b) → False := by
    intro P hPTB hPne hQne' hcP hno'
    have hPS : P ⊆ T := Subset.trans hPTB sdiff_subset
    have hTP_ne : (T \ P).Nonempty := ⟨c, mem_sdiff.mpr ⟨hcut.1, hcP⟩⟩
    obtain ⟨a, haP, b, hbTP, hab⟩ := (connectedOn_iff_no_cut hconn.1).mp hconn P hPS hPne hTP_ne
    have hbT : b ∈ T := (mem_sdiff.mp hbTP).1
    have hbP : b ∉ P := (mem_sdiff.mp hbTP).2
    by_cases hbB : b ∈ B
    · have ha_compl : a ∈ (T.erase c) \ B := by
        have haTB := hPTB haP
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun hac => hcP (hac ▸ haP), (mem_sdiff.mp haTB).1⟩,
          (mem_sdiff.mp haTB).2⟩
      exact hcut.2.2.2.2 b hbB a ha_compl (G.adj_symm hab)
    · exact hno' a haP b (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hbT, hbB⟩, hbP⟩) hab
  by_cases hcA : c ∈ A
  · let P := (T \ B) \ A
    have hPP : (T \ B) \ P = A := Finset.sdiff_sdiff_eq_self hATB
    exact hc_case P sdiff_subset hQne (by rw [hPP]; exact hAne)
      (fun hcP => (mem_sdiff.mp hcP).2 hcA)
      (fun a ha b hb hadj => hno b (hPP ▸ hb) a ha (G.adj_symm hadj))
  · exact hc_case A hATB hAne hQne hcA hno

/-- In a 2-connected `Δ`-regular (`3 ≤ Δ`) non-clique subset `S`, there exists a Lovász triple
`(x, u, v)` with `¬ G.Adj u v`, `G.Adj x u`, `G.Adj x v`, and `ConnectedOn G ((S.erase u).erase v)`. -/
theorem exists_lovasz_triple (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {Δ : ℕ} (hΔ : 3 ≤ Δ) (hSne : S.Nonempty)
    (hreg : ∀ w ∈ S, degOn G S w = Δ)
    (h2conn : ∀ w ∈ S, ConnectedOn G (S.erase w))
    (hnoclq : ∀ C ⊆ S, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) → C.card ≤ Δ) :
    ∃ x ∈ S, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v ∧ G.Adj x u ∧ G.Adj x v ∧
      ConnectedOn G ((S.erase u).erase v) := by
  classical
  obtain ⟨x, hxS⟩ := hSne
  let T := S.erase x
  have hTconn : ConnectedOn G T := h2conn x hxS
  by_cases hT2 : ∀ c ∈ T, ConnectedOn G (T.erase c)
  · -- Case 1: `T = S.erase x` is 2-connected.
    let N := T.filter (G.Adj x)
    have hN_card : N.card = Δ := by
      have hEq : N = S.filter (G.Adj x) := by
        ext w; simp only [N, T, mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, hwS⟩, hadj⟩ => ⟨hwS, hadj⟩,
          fun ⟨hwS, hadj⟩ => ⟨⟨fun h => G.loopless.irrefl x (h ▸ hadj), hwS⟩, hadj⟩⟩
      rw [hEq]; exact hreg x hxS
    have hN_ne : N.Nonempty := card_pos.mp (by omega)
    have hTN_ne : (T \ N).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
      have hT_eq_N : T = N := Subset.antisymm hemp (filter_subset _ _)
      have hS_card : S.card = Δ + 1 := by
        have her := card_erase_add_one hxS
        change T.card + 1 = S.card at her
        rw [hT_eq_N, hN_card] at her
        omega
      have hclq : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b := by
        intro a ha b hb hab
        have hsub : S.filter (G.Adj a) ⊆ S.erase a := fun z hz =>
          mem_erase.mpr ⟨fun hza => G.loopless.irrefl a (hza ▸ (mem_filter.mp hz).2),
            (mem_filter.mp hz).1⟩
        have hEq_a : S.filter (G.Adj a) = S.erase a :=
          eq_of_subset_of_card_le hsub (by
            have := card_erase_add_one ha
            have := hreg a ha
            change (S.filter (G.Adj a)).card = Δ at this
            omega)
        have hb_in : b ∈ S.filter (G.Adj a) := by
          rw [hEq_a]; exact mem_erase.mpr ⟨hab.symm, hb⟩
        exact (mem_filter.mp hb_in).2
      have hle := hnoclq S (Subset.refl S) hclq
      omega
    obtain ⟨z, hzN, v, hvTN, hzv⟩ :=
      (connectedOn_iff_no_cut hTconn.1).mp hTconn N (filter_subset _ _) hN_ne hTN_ne
    have hzT : z ∈ T := (mem_filter.mp hzN).1
    have hxz : G.Adj x z := (mem_filter.mp hzN).2
    have hvT : v ∈ T := (mem_sdiff.mp hvTN).1
    have hnxv : ¬ G.Adj x v := fun h => (mem_sdiff.mp hvTN).2 (mem_filter.mpr ⟨hvT, h⟩)
    have hxv_ne : x ≠ v := (mem_erase.mp hvT).1.symm
    exact ⟨z, (mem_erase.mp hzT).2, x, hxS, v, (mem_erase.mp hvT).2, hxv_ne, hnxv,
      G.adj_symm hxz, hzv, hT2 v hvT⟩
  · -- Case 2: `T = S.erase x` has a cut-vertex.
    push_neg at hT2
    obtain ⟨c₀, hc₀T, hdisc₀⟩ := hT2
    have hT0_ne : (T.erase c₀).Nonempty := by
      have hcard := card_erase_add_one hc₀T
      have hTcard : Δ ≤ T.card := by
        have hrx := hreg x hxS
        have hsub : S.filter (G.Adj x) ⊆ T := fun w hw =>
          mem_erase.mpr ⟨fun hwx => G.loopless.irrefl x (hwx ▸ (mem_filter.mp hw).2),
            (mem_filter.mp hw).1⟩
        have := card_le_card hsub
        change (S.filter (G.Adj x)).card = Δ at hrx
        omega
      exact card_pos.mp (by omega)
    rw [connectedOn_iff_no_cut hT0_ne] at hdisc₀
    push_neg at hdisc₀
    obtain ⟨A₀, hA₀sub, hA₀ne, hA₀qne, hA₀no⟩ := hdisc₀
    let AllCuts := (T ×ˢ T.powerset).filter (fun p => IsCutPart G T p.1 p.2)
    have hAll_ne : AllCuts.Nonempty :=
      ⟨(c₀, A₀), mem_filter.mpr ⟨mem_product.mpr ⟨hc₀T,
        mem_powerset.mpr (Subset.trans hA₀sub (erase_subset _ _))⟩,
        ⟨hc₀T, hA₀sub, hA₀ne, hA₀qne, hA₀no⟩⟩⟩
    obtain ⟨⟨c₁, B₁⟩, hB₁mem, hB₁min⟩ := AllCuts.exists_min_image (fun p => p.2.card) hAll_ne
    have hcut₁ : IsCutPart G T c₁ B₁ := (mem_filter.mp hB₁mem).2
    have hB₁_nocut : ∀ u ∈ B₁, ConnectedOn G (T.erase u) := by
      intro u huB₁
      have huT : u ∈ T := (mem_erase.mp (hcut₁.2.1 huB₁)).2
      have hc₁_ne_u : c₁ ≠ u := (mem_erase.mp (hcut₁.2.1 huB₁)).1.symm
      have hc₁_Tu : c₁ ∈ T.erase u := mem_erase.mpr ⟨hc₁_ne_u, hcut₁.1⟩
      rw [connectedOn_iff_no_cut ⟨c₁, hc₁_Tu⟩]
      intro A hATu hAne hQne
      by_contra hno
      push_neg at hno
      have hcontr : ∀ P ⊆ T.erase u, P.Nonempty → ((T.erase u) \ P).Nonempty → c₁ ∉ P →
          (∀ a ∈ P, ∀ b ∈ (T.erase u) \ P, ¬ G.Adj a b) → False := by
        intro P hPTu hPne hQne' hc₁P hno'
        have hTB₁_conn := connectedOn_sdiff_of_isCutPart hTconn hcut₁
        have hPsubB₁ : P ⊆ B₁.erase u := by
          intro z hzP
          have hzTu := hPTu hzP
          refine mem_erase.mpr ⟨(mem_erase.mp hzTu).1, ?_⟩
          by_contra hzB₁
          have hI_ne : ((T \ B₁) ∩ P).Nonempty :=
            ⟨z, mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_erase.mp hzTu).2, hzB₁⟩, hzP⟩⟩
          have hJ_ne : ((T \ B₁) \ ((T \ B₁) ∩ P)).Nonempty :=
            ⟨c₁, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hcut₁.1,
              fun hc => (mem_erase.mp (hcut₁.2.1 hc)).1 rfl⟩,
              fun h => hc₁P (mem_inter.mp h).2⟩⟩
          obtain ⟨a, haI, b, hbJ, hab⟩ :=
            (connectedOn_iff_no_cut hTB₁_conn.1).mp hTB₁_conn ((T \ B₁) ∩ P)
              inter_subset_left hI_ne hJ_ne
          have haP : a ∈ P := (mem_inter.mp haI).2
          have hbTB₁ : b ∈ T \ B₁ := (mem_sdiff.mp hbJ).1
          have hbP : b ∉ P := fun h => (mem_sdiff.mp hbJ).2 (mem_inter.mpr ⟨hbTB₁, h⟩)
          have hbu : b ≠ u := fun h => (mem_sdiff.mp hbTB₁).2 (h ▸ huB₁)
          exact hno' a haP b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbu, (mem_sdiff.mp hbTB₁).1⟩, hbP⟩) hab
        have hP_in_All : (u, P) ∈ AllCuts :=
          mem_filter.mpr ⟨mem_product.mpr ⟨huT, mem_powerset.mpr (Subset.trans hPTu (erase_subset _ _))⟩,
            ⟨huT, hPTu, hPne, hQne', hno'⟩⟩
        have hle : B₁.card ≤ P.card := hB₁min (u, P) hP_in_All
        have hlt : P.card < B₁.card := by
          have h1 := card_le_card hPsubB₁
          have h2 := card_erase_add_one huB₁
          omega
        omega
      by_cases hc₁A : c₁ ∈ A
      · let P := (T.erase u) \ A
        have hPP : (T.erase u) \ P = A := Finset.sdiff_sdiff_eq_self hATu
        exact hcontr P sdiff_subset hQne (by rw [hPP]; exact hAne)
          (fun h => (mem_sdiff.mp h).2 hc₁A)
          (fun a ha b hb hadj => hno b (hPP ▸ hb) a ha (G.adj_symm hadj))
      · exact hcontr A hATu hAne hQne hc₁A hno
    -- Choose minimum cut part `B₂ ⊆ D := (T.erase c₁) \ B₁`.
    let D := (T.erase c₁) \ B₁
    let DCuts := AllCuts.filter (fun p => p.2 ⊆ D)
    have hD_cut : IsCutPart G T c₁ D := isCutPart_compl hcut₁
    have hDCuts_ne : DCuts.Nonempty :=
      ⟨(c₁, D), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨hcut₁.1, mem_powerset.mpr (Subset.trans sdiff_subset (erase_subset _ _))⟩,
        hD_cut⟩, Subset.refl D⟩⟩
    obtain ⟨⟨c₂, B₂⟩, hB₂mem, hB₂min⟩ := DCuts.exists_min_image (fun p => p.2.card) hDCuts_ne
    have hcut₂ : IsCutPart G T c₂ B₂ := (mem_filter.mp (mem_filter.mp hB₂mem).1).2
    have hB₂D : B₂ ⊆ D := (mem_filter.mp hB₂mem).2
    have hdisj12 : Disjoint B₁ B₂ :=
      Disjoint.mono_right hB₂D disjoint_sdiff_self_right
    have hno12 : ∀ a ∈ B₁, ∀ b ∈ B₂, ¬ G.Adj a b :=
      fun a ha b hb => hcut₁.2.2.2.2 a ha b (hB₂D hb)
    have hc₂_notB₁ : c₂ ∉ B₁ := fun hc₂B₁ => by
      have hconn2 := hB₁_nocut c₂ hc₂B₁
      obtain ⟨a, ha, b, hb, hab⟩ :=
        (connectedOn_iff_no_cut hconn2.1).mp hconn2 B₂ hcut₂.2.1 hcut₂.2.2.1 hcut₂.2.2.2.1
      exact hcut₂.2.2.2.2 a ha b hb hab
    have hc₁_notB₂ : c₁ ∉ B₂ := fun hc₁B₂ =>
      (mem_erase.mp (mem_sdiff.mp (hB₂D hc₁B₂)).1).1 rfl
    have hB₂_nocut : ∀ v ∈ B₂, ConnectedOn G (T.erase v) := by
      intro v hvB₂
      have hvT : v ∈ T := (mem_erase.mp (hcut₂.2.1 hvB₂)).2
      have hc₂_ne_v : c₂ ≠ v := (mem_erase.mp (hcut₂.2.1 hvB₂)).1.symm
      have hc₂_Tv : c₂ ∈ T.erase v := mem_erase.mpr ⟨hc₂_ne_v, hcut₂.1⟩
      rw [connectedOn_iff_no_cut ⟨c₂, hc₂_Tv⟩]
      intro A hATv hAne hQne
      by_contra hno
      push_neg at hno
      have hcontr : ∀ P ⊆ T.erase v, P.Nonempty → ((T.erase v) \ P).Nonempty → c₂ ∉ P →
          (∀ a ∈ P, ∀ b ∈ (T.erase v) \ P, ¬ G.Adj a b) → False := by
        intro P hPTv hPne hQne' hc₂P hno'
        have hTB₂_conn := connectedOn_sdiff_of_isCutPart hTconn hcut₂
        have hPsubB₂ : P ⊆ B₂.erase v := by
          intro z hzP
          have hzTv := hPTv hzP
          refine mem_erase.mpr ⟨(mem_erase.mp hzTv).1, ?_⟩
          by_contra hzB₂
          have hI_ne : ((T \ B₂) ∩ P).Nonempty :=
            ⟨z, mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_erase.mp hzTv).2, hzB₂⟩, hzP⟩⟩
          have hJ_ne : ((T \ B₂) \ ((T \ B₂) ∩ P)).Nonempty :=
            ⟨c₂, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hcut₂.1,
              fun hc => (mem_erase.mp (hcut₂.2.1 hc)).1 rfl⟩,
              fun h => hc₂P (mem_inter.mp h).2⟩⟩
          obtain ⟨a, haI, b, hbJ, hab⟩ :=
            (connectedOn_iff_no_cut hTB₂_conn.1).mp hTB₂_conn ((T \ B₂) ∩ P)
              inter_subset_left hI_ne hJ_ne
          have haP : a ∈ P := (mem_inter.mp haI).2
          have hbTB₂ : b ∈ T \ B₂ := (mem_sdiff.mp hbJ).1
          have hbP : b ∉ P := fun h => (mem_sdiff.mp hbJ).2 (mem_inter.mpr ⟨hbTB₂, h⟩)
          have hbv : b ≠ v := fun h => (mem_sdiff.mp hbTB₂).2 (h ▸ hvB₂)
          exact hno' a haP b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbv, (mem_sdiff.mp hbTB₂).1⟩, hbP⟩) hab
        have hP_in_D : (v, P) ∈ DCuts :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
            ⟨hvT, mem_powerset.mpr (Subset.trans hPTv (erase_subset _ _))⟩,
            ⟨hvT, hPTv, hPne, hQne', hno'⟩⟩,
            Subset.trans hPsubB₂ (Subset.trans (erase_subset _ _) hB₂D)⟩
        have hle : B₂.card ≤ P.card := hB₂min (v, P) hP_in_D
        have hlt : P.card < B₂.card := by
          have h1 := card_le_card hPsubB₂
          have h2 := card_erase_add_one hvB₂
          omega
        omega
      by_cases hc₂A : c₂ ∈ A
      · let P := (T.erase v) \ A
        have hPP : (T.erase v) \ P = A := Finset.sdiff_sdiff_eq_self hATv
        exact hcontr P sdiff_subset hQne (by rw [hPP]; exact hAne)
          (fun h => (mem_sdiff.mp h).2 hc₂A)
          (fun a ha b hb hadj => hno b (hPP ▸ hb) a ha (G.adj_symm hadj))
      · exact hcontr A hATv hAne hQne hc₂A hno
    -- Since `S.erase c₁` and `S.erase c₂` are connected, `x` has neighbors `u ∈ B₁` and `v ∈ B₂`.
    have hex_u : ∃ u ∈ B₁, G.Adj x u := by
      have hc₁S : c₁ ∈ S := (mem_erase.mp hcut₁.1).2
      have hB₁_sub : B₁ ⊆ S.erase c₁ := fun w hw =>
        mem_erase.mpr ⟨(mem_erase.mp (hcut₁.2.1 hw)).1, (mem_erase.mp (mem_erase.mp (hcut₁.2.1 hw)).2).2⟩
      have hx_in : x ∈ (S.erase c₁) \ B₁ :=
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hcut₁.1).1.symm, hxS⟩,
          fun hxB₁ => (mem_erase.mp (mem_erase.mp (hcut₁.2.1 hxB₁)).2).1 rfl⟩
      obtain ⟨a, haB₁, b, hbQ, hab⟩ :=
        (connectedOn_iff_no_cut ⟨x, (mem_sdiff.mp hx_in).1⟩).mp (h2conn c₁ hc₁S)
          B₁ hB₁_sub hcut₁.2.2.1 ⟨x, hx_in⟩
      by_cases hbx : b = x
      · subst hbx; exact ⟨a, haB₁, G.adj_symm hab⟩
      · exfalso
        have hbD : b ∈ (T.erase c₁) \ B₁ :=
          mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hbQ).1).1,
            mem_erase.mpr ⟨hbx, (mem_erase.mp (mem_sdiff.mp hbQ).1).2⟩⟩, (mem_sdiff.mp hbQ).2⟩
        exact hcut₁.2.2.2.2 a haB₁ b hbD hab
    have hex_v : ∃ v ∈ B₂, G.Adj x v := by
      have hc₂S : c₂ ∈ S := (mem_erase.mp hcut₂.1).2
      have hB₂_sub : B₂ ⊆ S.erase c₂ := fun w hw =>
        mem_erase.mpr ⟨(mem_erase.mp (hcut₂.2.1 hw)).1, (mem_erase.mp (mem_erase.mp (hcut₂.2.1 hw)).2).2⟩
      have hx_in : x ∈ (S.erase c₂) \ B₂ :=
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hcut₂.1).1.symm, hxS⟩,
          fun hxB₂ => (mem_erase.mp (mem_erase.mp (hcut₂.2.1 hxB₂)).2).1 rfl⟩
      obtain ⟨a, haB₂, b, hbQ, hab⟩ :=
        (connectedOn_iff_no_cut ⟨x, (mem_sdiff.mp hx_in).1⟩).mp (h2conn c₂ hc₂S)
          B₂ hB₂_sub hcut₂.2.2.1 ⟨x, hx_in⟩
      by_cases hbx : b = x
      · subst hbx; exact ⟨a, haB₂, G.adj_symm hab⟩
      · exfalso
        have hbQ' : b ∈ (T.erase c₂) \ B₂ :=
          mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hbQ).1).1,
            mem_erase.mpr ⟨hbx, (mem_erase.mp (mem_sdiff.mp hbQ).1).2⟩⟩, (mem_sdiff.mp hbQ).2⟩
        exact hcut₂.2.2.2.2 a haB₂ b hbQ' hab
    obtain ⟨u, huB₁, hxu⟩ := hex_u
    obtain ⟨v, hvB₂, hxv⟩ := hex_v
    have huv : u ≠ v := fun h => disjoint_left.mp hdisj12 huB₁ (h ▸ hvB₂)
    have hnuv : ¬ G.Adj u v := hno12 u huB₁ v hvB₂
    have huT : u ∈ T := (mem_erase.mp (hcut₁.2.1 huB₁)).2
    have hvT : v ∈ T := (mem_erase.mp (hcut₂.2.1 hvB₂)).2
    have huS : u ∈ S := (mem_erase.mp huT).2
    have hvS : v ∈ S := (mem_erase.mp hvT).2
    -- Prove `ConnectedOn G ((T.erase u).erase v)`.
    let U := (T.erase u).erase v
    have hc₁U : c₁ ∈ U :=
      mem_erase.mpr ⟨fun h => hc₁_notB₂ (h ▸ hvB₂),
        mem_erase.mpr ⟨(mem_erase.mp (hcut₁.2.1 huB₁)).1.symm, hcut₁.1⟩⟩
    have hc₂U : c₂ ∈ U :=
      mem_erase.mpr ⟨(mem_erase.mp (hcut₂.2.1 hvB₂)).1.symm,
        mem_erase.mpr ⟨fun h => hc₂_notB₁ (h ▸ huB₁), hcut₂.1⟩⟩
    have hU_conn : ConnectedOn G U := by
      rw [connectedOn_iff_no_cut ⟨c₁, hc₁U⟩]
      intro A hAU hAne hQne
      by_contra hno
      push_neg at hno
      -- Helper: whichever side contains `c₁` contains all of `B₁.erase u`;
      -- whichever side contains `c₂` contains all of `B₂.erase v`.
      have hside₁ : ∀ P ⊆ U, c₁ ∈ P → (∀ a ∈ P, ∀ b ∈ U \ P, ¬ G.Adj a b) →
          B₁.erase u ⊆ P := by
        intro P hPU hc₁P hnoPQ z hzB₁u
        by_contra hzP
        have hzU : z ∈ U :=
          mem_erase.mpr ⟨fun h => disjoint_left.mp hdisj12 (mem_erase.mp hzB₁u).2 (h ▸ hvB₂),
            mem_erase.mpr ⟨(mem_erase.mp hzB₁u).1, (mem_erase.mp (hcut₁.2.1 (mem_erase.mp hzB₁u).2)).2⟩⟩
        let Q₁ := (U \ P) ∩ B₁.erase u
        have hQ₁_ne : Q₁.Nonempty := ⟨z, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hzU, hzP⟩, hzB₁u⟩⟩
        have hQ₁_sub : Q₁ ⊆ T.erase u :=
          Subset.trans inter_subset_left (Subset.trans sdiff_subset (erase_subset _ _))
        have hc₁_notQ₁ : c₁ ∉ Q₁ := fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 hc₁P
        have hTu_ne : ((T.erase u) \ Q₁).Nonempty :=
          ⟨c₁, mem_sdiff.mpr ⟨(mem_erase.mp hc₁U).2, hc₁_notQ₁⟩⟩
        obtain ⟨a, haQ₁, b, hbR, hab⟩ :=
          (connectedOn_iff_no_cut ⟨c₁, (mem_erase.mp hc₁U).2⟩).mp (hB₁_nocut u huB₁)
            Q₁ hQ₁_sub hQ₁_ne hTu_ne
        have haB₁ : a ∈ B₁ := (mem_erase.mp (mem_inter.mp haQ₁).2).2
        have haUP : a ∈ U \ P := (mem_inter.mp haQ₁).1
        have hbTu : b ∈ T.erase u := (mem_sdiff.mp hbR).1
        have hbQ₁ : b ∉ Q₁ := (mem_sdiff.mp hbR).2
        by_cases hbv : b = v
        · subst hbv; exact hno12 a haB₁ b hvB₂ hab
        · have hbU : b ∈ U := mem_erase.mpr ⟨hbv, hbTu⟩
          by_cases hbP : b ∈ P
          · exact hnoPQ b hbP a haUP (G.adj_symm hab)
          · have hbB₁ : b ∉ B₁ := fun hb =>
              hbQ₁ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hbU, hbP⟩,
                mem_erase.mpr ⟨(mem_erase.mp hbTu).1, hb⟩⟩)
            have hbc₁ : b ≠ c₁ := fun h => hbP (h ▸ hc₁P)
            exact hcut₁.2.2.2.2 a haB₁ b
              (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbc₁, (mem_erase.mp hbTu).2⟩, hbB₁⟩) hab
      have hside₂ : ∀ P ⊆ U, c₂ ∈ P → (∀ a ∈ P, ∀ b ∈ U \ P, ¬ G.Adj a b) →
          B₂.erase v ⊆ P := by
        intro P hPU hc₂P hnoPQ z hzB₂v
        by_contra hzP
        have hzU : z ∈ U :=
          mem_erase.mpr ⟨(mem_erase.mp hzB₂v).1,
            mem_erase.mpr ⟨fun h => disjoint_left.mp hdisj12 (h ▸ huB₁) (mem_erase.mp hzB₂v).2,
              (mem_erase.mp (hcut₂.2.1 (mem_erase.mp hzB₂v).2)).2⟩⟩
        let Q₂ := (U \ P) ∩ B₂.erase v
        have hQ₂_ne : Q₂.Nonempty := ⟨z, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hzU, hzP⟩, hzB₂v⟩⟩
        have hQ₂_sub : Q₂ ⊆ T.erase v := fun w hw =>
          mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1,
            (mem_erase.mp (hcut₂.2.1 (mem_erase.mp (mem_inter.mp hw).2).2)).2⟩
        have hc₂_Tv : c₂ ∈ T.erase v :=
          mem_erase.mpr ⟨(mem_erase.mp hc₂U).1, hcut₂.1⟩
        have hc₂_notQ₂ : c₂ ∉ Q₂ := fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 hc₂P
        have hTv_ne : ((T.erase v) \ Q₂).Nonempty := ⟨c₂, mem_sdiff.mpr ⟨hc₂_Tv, hc₂_notQ₂⟩⟩
        obtain ⟨a, haQ₂, b, hbR, hab⟩ :=
          (connectedOn_iff_no_cut ⟨c₂, hc₂_Tv⟩).mp (hB₂_nocut v hvB₂)
            Q₂ hQ₂_sub hQ₂_ne hTv_ne
        have haB₂ : a ∈ B₂ := (mem_erase.mp (mem_inter.mp haQ₂).2).2
        have haUP : a ∈ U \ P := (mem_inter.mp haQ₂).1
        have hbTv : b ∈ T.erase v := (mem_sdiff.mp hbR).1
        have hbQ₂ : b ∉ Q₂ := (mem_sdiff.mp hbR).2
        by_cases hbu : b = u
        · subst hbu; exact hno12 b huB₁ a haB₂ (G.adj_symm hab)
        · have hbU : b ∈ U :=
            mem_erase.mpr ⟨(mem_erase.mp hbTv).1, mem_erase.mpr ⟨hbu, (mem_erase.mp hbTv).2⟩⟩
          by_cases hbP : b ∈ P
          · exact hnoPQ b hbP a haUP (G.adj_symm hab)
          · have hbB₂ : b ∉ B₂ := fun hb =>
              hbQ₂ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hbU, hbP⟩,
                mem_erase.mpr ⟨(mem_erase.mp hbTv).1, hb⟩⟩)
            have hbc₂ : b ≠ c₂ := fun h => hbP (h ▸ hc₂P)
            exact hcut₂.2.2.2.2 a haB₂ b
              (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbc₂, (mem_erase.mp hbTv).2⟩, hbB₂⟩) hab
      have hfinish : ∀ P ⊆ U, P.Nonempty → (U \ P).Nonempty → c₁ ∈ P →
          (∀ a ∈ P, ∀ b ∈ U \ P, ¬ G.Adj a b) → False := by
        intro P hPU hPne hQne' hc₁P hnoPQ
        have hB₁P : B₁.erase u ⊆ P := hside₁ P hPU hc₁P hnoPQ
        by_cases hc₂P : c₂ ∈ P
        · have hB₂P : B₂.erase v ⊆ P := hside₂ P hPU hc₂P hnoPQ
          let Q := U \ P
          have hQT : Q ⊆ T := Subset.trans sdiff_subset (Subset.trans (erase_subset _ _) (erase_subset _ _))
          have hTQ_ne : (T \ Q).Nonempty := ⟨c₁, mem_sdiff.mpr ⟨hcut₁.1, fun h => (mem_sdiff.mp h).2 hc₁P⟩⟩
          obtain ⟨a, haQ, b, hbTQ, hab⟩ :=
            (connectedOn_iff_no_cut hTconn.1).mp hTconn Q hQT hQne' hTQ_ne
          have haU : a ∈ U := (mem_sdiff.mp haQ).1
          have haP : a ∉ P := (mem_sdiff.mp haQ).2
          have hbT : b ∈ T := (mem_sdiff.mp hbTQ).1
          have hbQ : b ∉ Q := (mem_sdiff.mp hbTQ).2
          by_cases hbu : b = u
          · subst hbu
            have haB₁ : a ∉ B₁ := fun h => haP (hB₁P (mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp haU).2).1, h⟩))
            have hac₁ : a ≠ c₁ := fun h => haP (h ▸ hc₁P)
            exact hcut₁.2.2.2.2 b huB₁ a
              (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hac₁, (mem_erase.mp (mem_erase.mp haU).2).2⟩, haB₁⟩) (G.adj_symm hab)
          · by_cases hbv : b = v
            · subst hbv
              have haB₂ : a ∉ B₂ := fun h => haP (hB₂P (mem_erase.mpr ⟨(mem_erase.mp haU).1, h⟩))
              have hac₂ : a ≠ c₂ := fun h => haP (h ▸ hc₂P)
              exact hcut₂.2.2.2.2 b hvB₂ a
                (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hac₂, (mem_erase.mp (mem_erase.mp haU).2).2⟩, haB₂⟩) (G.adj_symm hab)
            · have hbU : b ∈ U := mem_erase.mpr ⟨hbv, mem_erase.mpr ⟨hbu, hbT⟩⟩
              have hbP : b ∈ P := Classical.byContradiction fun h => hbQ (mem_sdiff.mpr ⟨hbU, h⟩)
              exact hnoPQ b hbP a haQ (G.adj_symm hab)
        · -- `c₂ ∈ U \ P`: `P' = insert u P` has no edge to `T \ P' = insert v (U \ P)`.
          have hc₂Q : c₂ ∈ U \ P := mem_sdiff.mpr ⟨hc₂U, hc₂P⟩
          have hUP_sub : U \ P ⊆ U := sdiff_subset
          have hUP_inv : U \ (U \ P) = P := Finset.sdiff_sdiff_eq_self hPU
          have hB₂Q : B₂.erase v ⊆ U \ P := hside₂ (U \ P) hUP_sub hc₂Q
            (fun a ha b hb hadj => hnoPQ b (hUP_inv ▸ hb) a ha (G.adj_symm hadj))
          let P' := insert u P
          have hP'T : P' ⊆ T := insert_subset huT (Subset.trans hPU (Subset.trans (erase_subset _ _) (erase_subset _ _)))
          have hv_notP' : v ∉ P' := by
            intro hvP'
            rcases mem_insert.mp hvP' with hvu | hvP
            · exact huv.symm hvu
            · exact (mem_erase.mp (hPU hvP)).1 rfl
          have hTP'_ne : (T \ P').Nonempty := ⟨v, mem_sdiff.mpr ⟨hvT, hv_notP'⟩⟩
          obtain ⟨a, haP', b, hbTP', hab⟩ :=
            (connectedOn_iff_no_cut hTconn.1).mp hTconn P' hP'T ⟨u, mem_insert_self _ _⟩ hTP'_ne
          have hbT : b ∈ T := (mem_sdiff.mp hbTP').1
          have hbP' : b ∉ P' := (mem_sdiff.mp hbTP').2
          have hbu : b ≠ u := fun h => hbP' (h ▸ mem_insert_self _ _)
          have hbP : b ∉ P := fun h => hbP' (mem_insert_of_mem h)
          rcases mem_insert.mp haP' with rfl | haP
          · by_cases hbv : b = v
            · subst hbv; exact hno12 a huB₁ b hvB₂ hab
            · have hbU : b ∈ U := mem_erase.mpr ⟨hbv, mem_erase.mpr ⟨hbu, hbT⟩⟩
              have hbB₁ : b ∉ B₁ := fun h => hbP (hB₁P (mem_erase.mpr ⟨hbu, h⟩))
              have hbc₁ : b ≠ c₁ := fun h => hbP (h ▸ hc₁P)
              exact hcut₁.2.2.2.2 a huB₁ b
                (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbc₁, hbT⟩, hbB₁⟩) hab
          · by_cases hbv : b = v
            · subst hbv
              have haU : a ∈ U := hPU haP
              have haB₂ : a ∉ B₂ := fun h =>
                (mem_sdiff.mp (hB₂Q (mem_erase.mpr ⟨(mem_erase.mp haU).1, h⟩))).2 haP
              have hac₂ : a ≠ c₂ := fun h => hc₂P (h ▸ haP)
              exact hcut₂.2.2.2.2 b hvB₂ a
                (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hac₂, (mem_erase.mp (mem_erase.mp haU).2).2⟩, haB₂⟩) (G.adj_symm hab)
            · have hbU : b ∈ U := mem_erase.mpr ⟨hbv, mem_erase.mpr ⟨hbu, hbT⟩⟩
              exact hnoPQ a haP b (mem_sdiff.mpr ⟨hbU, hbP⟩) hab
      by_cases hc₁A : c₁ ∈ A
      · exact hfinish A hAU hAne hQne hc₁A hno
      · let P := U \ A
        have hPP : U \ P = A := Finset.sdiff_sdiff_eq_self hAU
        exact hfinish P sdiff_subset hQne (by rw [hPP]; exact hAne)
          (mem_sdiff.mpr ⟨hc₁U, hc₁A⟩)
          (fun a ha b hb hadj => hno b (hPP ▸ hb) a ha (G.adj_symm hadj))
    -- Finally connect `x` to `U` via a third neighbor `w ∈ U` (since `degOn G S x = Δ ≥ 3`).
    have hthird : ∃ w ∈ U, G.Adj x w := by
      have hcard_x : (S.filter (G.Adj x)).card = Δ := hreg x hxS
      have hsub_ex : (S.filter (G.Adj x)) \ {u, v} ⊆ U := by
        intro w hw
        rw [mem_sdiff, mem_filter, mem_insert, mem_singleton] at hw
        push_neg at hw
        refine mem_erase.mpr ⟨hw.2.2, mem_erase.mpr ⟨hw.2.1, mem_erase.mpr ⟨?_, hw.1.1⟩⟩⟩
        intro hwx; exact G.loopless.irrefl x (hwx ▸ hw.1.2)
      have hne_rem : ((S.filter (G.Adj x)) \ {u, v}).Nonempty := by
        apply card_pos.mp
        have hle := card_sdiff_add_card_inter (S.filter (G.Adj x)) ({u, v} : Finset V)
        have hi : ((S.filter (G.Adj x)) ∩ {u, v}).card ≤ 2 :=
          le_trans (card_le_card inter_subset_right) (card_le_two)
        omega
      obtain ⟨w, hw⟩ := hne_rem
      exact ⟨w, hsub_ex hw, (mem_filter.mp (mem_sdiff.mp hw).1).2⟩
    obtain ⟨w, hwU, hxw⟩ := hthird
    have hS_uv_eq : (S.erase u).erase v = insert x U := by
      ext z
      simp only [U, T, mem_insert, mem_erase]
      constructor
      · rintro ⟨hzv, hzu, hzS⟩
        by_cases hzx : z = x
        · exact Or.inl hzx
        · exact Or.inr ⟨hzv, hzu, hzx, hzS⟩
      · rintro (rfl | ⟨hzv, hzu, _, hzS⟩)
        · exact ⟨(mem_erase.mp hvT).1.symm, (mem_erase.mp huT).1.symm, hxS⟩
        · exact ⟨hzv, hzu, hzS⟩
    have hconn_Suv : ConnectedOn G ((S.erase u).erase v) := by
      rw [hS_uv_eq]
      refine ⟨⟨x, mem_insert_self _ _⟩, fun a ha b hb => ?_⟩
      have hto_w : ∀ z ∈ insert x U, ReachableOn G (insert x U) z w := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hzU
        · exact .single ⟨mem_insert_self _ _, mem_insert_of_mem hwU, hxw⟩
        · exact reachableOn_mono (subset_insert x U) (hU_conn.2 z hzU w hwU)
      exact (hto_w a ha).trans (reachableOn_symm (hto_w b hb))
    exact ⟨x, hxS, u, huS, v, hvS, huv, hnuv, hxu, hxv, hconn_Suv⟩

/-- **Brooks' Theorem on Finite Subsets (`brooks_colorableOn`)**: For any `3 ≤ Δ`, any finite
subset `S : Finset V` with `∀ w ∈ S, degOn G S w ≤ Δ` and no `(Δ + 1)`-clique in `S` admits a
proper `Δ`-coloring. -/
theorem brooks_colorableOn (G : SimpleGraph V) [DecidableRel G.Adj]
    {S₀ : Finset V} {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hdeg : ∀ w ∈ S₀, degOn G S₀ w ≤ Δ)
    (hnoclq : ∀ C ⊆ S₀, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) → C.card ≤ Δ) :
    ColorableOn G S₀ Δ := by
  classical
  by_contra hnot
  have hex : ∃ m : ℕ, ∃ S ⊆ S₀, S.card = m ∧ ¬ ColorableOn G S Δ :=
    ⟨S₀.card, S₀, Subset.refl S₀, rfl, hnot⟩
  obtain ⟨S, hSS₀, hScard, hSnot⟩ := Nat.find_spec hex
  have hmin : ∀ S' ⊆ S₀, S'.card < S.card → ColorableOn G S' Δ := by
    intro S' hS' hlt
    by_contra hbad
    exact Nat.find_min hex (hScard ▸ hlt) ⟨S', hS', rfl, hbad⟩
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hSnot (colorableOn_empty G (by omega))
  have hreg : ∀ w ∈ S, degOn G S w = Δ := by
    intro w hwS
    have hle : degOn G S w ≤ Δ :=
      le_trans (card_le_card (filter_subset_filter _ hSS₀)) (hdeg w (hSS₀ hwS))
    by_contra hne
    have hlt : degOn G S w < Δ := lt_of_le_of_ne hle hne
    have hcol_er : ColorableOn G (S.erase w) Δ :=
      hmin (S.erase w) (Subset.trans (erase_subset _ _) hSS₀) (card_erase_lt_of_mem hwS)
    exact hSnot (colorableOn_insert_of_deg_lt G hcol_er hlt)
  have h2conn : ∀ w ∈ S, ConnectedOn G (S.erase w) := by
    intro w hwS
    have hne_er : (S.erase w).Nonempty := by
      have hdegw := hreg w hwS
      have hsub : S.filter (G.Adj w) ⊆ S.erase w := fun z hz =>
        mem_erase.mpr ⟨fun hzw => G.loopless.irrefl w (hzw ▸ (mem_filter.mp hz).2), (mem_filter.mp hz).1⟩
      exact card_pos.mp (by
        have := card_le_card hsub
        change (S.filter (G.Adj w)).card = Δ at hdegw
        omega)
    rw [connectedOn_iff_no_cut hne_er]
    intro A hASw hAne hBne
    by_contra hno
    push_neg at hno
    let B := (S.erase w) \ A
    have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
    have hwA : w ∉ A := fun h => (mem_erase.mp (hASw h)).1 rfl
    have hwB : w ∉ B := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
    have hS_eq : S = insert w (A ∪ B) := by
      have hun : A ∪ B = S.erase w := union_sdiff_of_subset hASw
      rw [hun, insert_erase hwS]
    have hA_sub : insert w A ⊆ S := by
      rw [hS_eq]; exact insert_subset_insert w subset_union_left
    have hB_sub : insert w B ⊆ S := by
      rw [hS_eq]; exact insert_subset_insert w subset_union_right
    have hA_lt : (insert w A).card < S.card := by
      obtain ⟨b, hbB⟩ := hBne
      apply card_lt_card
      rw [ssubset_iff_of_subset hA_sub]
      refine ⟨b, (mem_erase.mp (mem_sdiff.mp hbB).1).2, fun h => ?_⟩
      rcases mem_insert.mp h with rfl | hbA
      · exact hwB hbB
      · exact (mem_sdiff.mp hbB).2 hbA
    have hB_lt : (insert w B).card < S.card := by
      obtain ⟨a, haA⟩ := hAne
      apply card_lt_card
      rw [ssubset_iff_of_subset hB_sub]
      refine ⟨a, (mem_erase.mp (hASw haA)).2, fun h => ?_⟩
      rcases mem_insert.mp h with rfl | haB
      · exact hwA haA
      · exact (mem_sdiff.mp haB).2 haA
    have hcolA := hmin (insert w A) (Subset.trans hA_sub hSS₀) hA_lt
    have hcolB := hmin (insert w B) (Subset.trans hB_sub hSS₀) hB_lt
    have hcolS := colorableOn_union_of_cut_vertex hwA hwB hAB_disj hno hcolA hcolB
    rw [← hS_eq] at hcolS
    exact hSnot hcolS
  obtain ⟨x, hxS, u, huS, v, hvS, huv, hnuv, hxu, hxv, hconn⟩ :=
    exists_lovasz_triple G hΔ hSne hreg h2conn (fun C hCS => hnoclq C (Subset.trans hCS hSS₀))
  exact hSnot (colorableOn_of_lovasz_triple G (by omega)
    (fun w hw => le_of_eq (hreg w hw)) hxS huS hvS huv hnuv hxu hxv hconn)

/-- **Brooks' Theorem for Linear Hypergraph Subfamilies**: For any `3 ≤ Δ`, any `S ⊆ H.edges`
with internal line-graph degree `≤ Δ` and no `(Δ + 1)`-clique admits a proper `Δ`-edge-coloring. -/
theorem edgeColorable_of_brooks (H : LinearHypergraph V) {S : Finset (Finset V)}
    (hS : S ⊆ H.edges) {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hdeg : ∀ e ∈ S, ((S.erase e).filter (fun f => (e ∩ f).Nonempty)).card ≤ Δ)
    (hnoclq : ∀ C ⊆ S, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) → C.card ≤ Δ) :
    EdgeColorable (H.restrict S hS) Δ := by
  classical
  let G : SimpleGraph (Finset V) :=
    { Adj := fun e f => e ≠ f ∧ (e ∩ f).Nonempty
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hdegG : ∀ e ∈ S, degOn G S e ≤ Δ := by
    intro e he
    have hEq : S.filter (G.Adj e) = (S.erase e).filter (fun f => (e ∩ f).Nonempty) := by
      ext f
      simp only [G, mem_filter, mem_erase]
      exact ⟨fun ⟨hfS, hef, hinter⟩ => ⟨⟨hef.symm, hfS⟩, hinter⟩,
        fun ⟨⟨hfe, hfS⟩, hinter⟩ => ⟨hfS, hfe.symm, hinter⟩⟩
    change (S.filter (G.Adj e)).card ≤ Δ
    rw [hEq]
    exact hdeg e he
  have hclqG : ∀ C ⊆ S, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) → C.card ≤ Δ :=
    fun C hCS hclq => hnoclq C hCS fun a ha b hb hab => (hclq a ha b hb hab).2
  obtain ⟨c, hc⟩ := brooks_colorableOn G hΔ hdegG hclqG
  exact ⟨fun e => c e.1, fun e f hne hinter => hc e.1 e.2 f.1 f.2 ⟨hne, hinter⟩⟩

end Brooks

end ErdosFaberLovasz
