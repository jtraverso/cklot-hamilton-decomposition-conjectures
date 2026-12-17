/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipFixSys
public import CKLOTMain.Bipartite.BipOrd

@[expose] public section

/-!
# Families of fixed special factors

`Fam Gd C hq r`: `r` special factors on the cells `C : J × Fin (f * q) → Finset α` (style,
position): for every style and interval one `FixSys` from the first cell of the interval to the
first cell of the next one. With rows for all systems (`exists_fam_rows`), the encoded systems are
the original intervals used by the robust decomposition lemma (`exists_fam_intervals`).
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedSpanningConfiguration
open scoped Classical

attribute [-instance] instDecidableEqSum

variable {α J : Type*}

section Defs

variable {f q : ℕ}

/-- The next interval of the same style. -/
def famNext (J : Type*) (f : ℕ) : Equiv.Perm (J × Fin f) := (Equiv.refl J).prodCongr (finRotate f)

/-- The first cell of an interval. -/
def famS (C : J × Fin (f * q) → Finset α) (hq : 0 < q) (j : J × Fin f) : Finset α :=
  C (j.1, intervalPosition j.2 ⟨0, hq⟩)

/-- The vertices of an interval, with the first cell of the next one. -/
noncomputable def famA (C : J × Fin (f * q) → Finset α) (hq : 0 < q) (j : J × Fin f) : Finset α :=
  univ.biUnion (fun p => C (j.1, intervalPosition j.2 p)) ∪ famS C hq (famNext J f j)

/-- `r` fixed special factors. -/
abbrev Fam (Gd : Digraph α) (C : J × Fin (f * q) → Finset α) (hq : 0 < q) (r : ℕ) :=
  Fin r → ∀ j : J × Fin f,
    FixSys Gd (famA C hq j) (famS C hq j) (famS C hq (famNext J f j))

end Defs

theorem dg_false {V : Type*} {D E : Digraph V} (h : Disjoint D E) {x y : V} (h₁ : D.Adj x y)
    (h₂ : E.Adj x y) : False := disjoint_iff_inf_le.mp h (show (D ⊓ E).Adj x y from ⟨h₁, h₂⟩)

theorem dg_le {V : Type*} {D E : Digraph V} (h : D ≤ E) (x y : V) (h₁ : D.Adj x y) : E.Adj x y :=
  h h₁

namespace FixSys

variable {Gd : Digraph α} {A S E A' S' E' : Finset α}

theorem encD_disjoint {X : FixSys Gd A S E} {Y : FixSys Gd A' S' E'} {T : ℕ}
    {row row' : Fin T → α × α} (hr : X.IsRow row) (hr' : Y.IsRow row')
    (hreal : Disjoint X.realD Y.realD)
    (hslot : ∀ k, (row k).1 ≠ (row' k).1 ∧ (row k).2 ≠ (row' k).2) :
    Disjoint (X.encD row) (Y.encD row') := by
  rw [disjoint_iff_inf_le]
  rintro (x | k) (y | l) ⟨h, h'⟩
  · refine dg_false (x := x) (y := y) hreal ⟨h.1, fun hf => ?_⟩ ⟨h'.1, fun hf => ?_⟩
    · obtain ⟨k, hk⟩ := hr.fict _ hf
      exact h.2 k hk
    · obtain ⟨k, hk⟩ := hr'.fict _ hf
      exact h'.2 k hk
  · exact (hslot l).1 (Eq.trans (Eq.symm h) h')
  · exact (hslot k).2 (Eq.trans (Eq.symm h) h')
  · exact h

/-- The real pairs of the system that are routed through dummies. -/
def routD (X : FixSys Gd A S E) {T : ℕ} (row : Fin T → α × α) : Digraph α :=
  ⟨fun x y => X.realD.Adj x y ∧ ∃ k, row k = (x, y)⟩

/-- An ordinary arc of the encoded system is a real pair that is not routed. -/
theorem encD_inl {X : FixSys Gd A S E} {T : ℕ} {row : Fin T → α × α} (hr : X.IsRow row) (x y : α) :
    (X.encD row).Adj (.inl x) (.inl y) ↔ X.realD.Adj x y ∧ ¬ (X.routD row).Adj x y := by
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨⟨h, fun hf => ?_⟩, fun ⟨_, k, hk⟩ => hn k hk⟩
    obtain ⟨k, hk⟩ := hr.fict _ hf
    exact hn k hk
  · rintro ⟨h, hn⟩
    exact ⟨h.1, fun k hk => hn ⟨h, k, hk⟩⟩

theorem routD_degree [Fintype α] (X : FixSys Gd A S E) {T : ℕ} (row : Fin T → α × α) (v : α) :
    inDegree (X.routD row) v ≤ 1 ∧ outDegree (X.routD row) v ≤ 1 := by
  rw [← OverfullWork.InducedDigraphSampling.inProfile_card,
    ← OverfullWork.InducedDigraphSampling.outProfile_card]
  constructor
  · apply card_le_one.mpr
    intro a ha b hb
    exact X.cons_in_unique (mem_filter.mp ha).2.1.1 (mem_filter.mp hb).2.1.1
  · apply card_le_one.mpr
    intro a ha b hb
    exact X.cons_out_unique (mem_filter.mp ha).2.1.1 (mem_filter.mp hb).2.1.1

end FixSys

variable [Fintype α] [Fintype J] {f q r T : ℕ} {Gd : Digraph α} {C : J × Fin (f * q) → Finset α}
  {hq : 0 < q}

/-- The encoded special factors are original intervals through the dummies, with known arcs. -/
theorem exists_fam_intervals (X : Fam Gd C hq r) (row : Fin r → J × Fin f → Fin T → α × α)
    (hr : ∀ a j, (X a j).IsRow (row a j))
    (hreal : ∀ a b j j', (a, j) ≠ (b, j') → Disjoint (X a j).realD (X b j').realD)
    (hslot : ∀ k a b j j', (a, j) ≠ (b, j') →
      (row a j k).1 ≠ (row b j' k).1 ∧ (row a j k).2 ≠ (row b j' k).2)
    {G : Digraph (α ⊕ Fin T)} (hG : ∀ a j, (X a j).encD (row a j) ≤ G) :
    let CW (i : J × Fin (f * q)) : Finset (α ⊕ Fin T) := (C i).map .inl
    let next : Equiv.Perm (J × Fin f) := (Equiv.refl J).prodCongr (finRotate f)
    let U (i : J × Fin f) := univ.biUnion (fun p => CW (i.1, intervalPosition i.2 p))
    let S (i : J × Fin f) := CW (i.1, intervalPosition i.2 ⟨0, hq⟩)
    ∃ F : Fin r → ∀ j, OriginalInterval G (dummies α T) (U j ∪ S (next j)) (S j) (S (next j)),
      (∀ a j, (F a j).digraph = (X a j).encD (row a j)) ∧
      Pairwise (fun a b => Disjoint (⨆ j, (F a j).digraph) (⨆ j, (F b j).digraph)) := by
  intro CW next U S
  have hset (j : J × Fin f) : (famA C hq j).map (.inl : α ↪ α ⊕ Fin T) = U j ∪ S (next j) := by
    rw [famA, map_union]
    congr 1
    ext x
    simp only [U, CW, mem_map, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨v, ⟨j, hv⟩, he⟩ => ⟨j, v, hv, he⟩, fun ⟨j, v, hv, he⟩ => ⟨v, ⟨j, hv⟩, he⟩⟩
  have hex (a : Fin r) (j : J × Fin f) :
      ∃ F : OriginalInterval G (dummies α T) (U j ∪ S (next j)) (S j) (S (next j)),
        F.digraph = (X a j).encD (row a j) := by
    obtain ⟨F, hF⟩ := (X a j).exists_originalInterval (hr a j) (hG a j)
    exact ⟨F.castSets (hset j) rfl rfl, (F.castSets_digraph _ _ _).trans hF⟩
  choose F hF using hex
  refine ⟨F, hF, fun a b hab => ?_⟩
  change Disjoint (⨆ j, (F a j).digraph) (⨆ j, (F b j).digraph)
  rw [disjoint_iff_inf_le]
  rintro u v ⟨h, h'⟩
  obtain ⟨j, hj⟩ := Digraph.iSup_adj.mp h
  obtain ⟨j', hj'⟩ := Digraph.iSup_adj.mp h'
  rw [hF] at hj hj'
  have hne : (a, j) ≠ (b, j') := fun he => hab (congrArg Prod.fst he)
  exact disjoint_iff_inf_le.mp (FixSys.encD_disjoint (hr a j) (hr b j') (hreal a b j j' hne)
    (fun k => hslot k a b j j' hne)) ⟨hj, hj'⟩

/-- Rows for all systems of a family, avoiding at each slot the starts `U₀` and ends `E₀` used
before. `R₀` bounds the slots at which a vertex was used, `O₀` the vertices used at one slot. -/
theorem exists_fam_rows (X : Fam Gd C hq r) (U₀ E₀ : Fin T → Finset α) {R₀ O₀ t₀ : ℕ}
    (hU : ∀ a, #(univ.filter fun k => a ∈ U₀ k) ≤ R₀)
    (hE : ∀ a, #(univ.filter fun k => a ∈ E₀ k) ≤ R₀)
    (hU' : ∀ k, #(U₀ k) ≤ O₀) (hE' : ∀ k, #(E₀ k) ≤ O₀)
    (hF : ∀ a j, #(X a j).Fict ≤ t₀)
    (hT : t₀ + 2 * (R₀ + r * (Fintype.card J * f)) ≤ T)
    (hbig : ∀ a j, 2 * (2 * T + 2 * (O₀ + r * (Fintype.card J * f))) + 4 * #(X a j).P + t₀ <
      #(famA C hq j)) :
    ∃ row : Fin r → J × Fin f → Fin T → α × α, (∀ a j, (X a j).IsRow (row a j)) ∧
      (∀ k a b j j', (a, j) ≠ (b, j') →
        (row a j k).1 ≠ (row b j' k).1 ∧ (row a j k).2 ≠ (row b j' k).2) ∧
      ∀ a j k, (row a j k).1 ∉ U₀ k ∧ (row a j k).2 ∉ E₀ k := by
  let P := Fintype.card (Fin r × (J × Fin f))
  have hP : P = r * (Fintype.card J * f) := by simp [P]
  let e : Fin r × (J × Fin f) ≃ Fin P := Fintype.equivFin _
  let Y (p : Fin P) := X (e.symm p).1 (e.symm p).2
  have hcard (s : Finset (Fin P)) : #s ≤ r * (Fintype.card J * f) := by
    rw [← hP]
    exact (card_le_univ s).trans_eq (Fintype.card_fin P)
  obtain ⟨row, h1, h2, h3, h4, h5, h6⟩ := exists_slot_rows_avoiding
    (R := r * (Fintype.card J * f)) (O := r * (Fintype.card J * f)) U₀ E₀
    (fun p => famA C hq (e.symm p).2) (fun p => (Y p).Fict) (fun p => (Y p).cand)
    (fun p => (Y p).fict_match) (fun p c hc => (Y p).cons_ne ((Y p).fict_in c hc))
    (fun p c hc => (Y p).cons_mem ((Y p).fict_in c hc))
    (fun p c hc => (Y p).cons_mem (mem_filter.mp hc).2.1)
    (fun a => hcard _) (fun p => hcard _) hU hE
    (fun p k => (card_le_card inter_subset_left).trans (hU' k))
    (fun p k => (card_le_card inter_subset_left).trans (hE' k))
    (fun p => (Nat.add_le_add_right (hF _ _) _).trans hT)
    (fun p Q hQ => (Y p).exists_cand Q (by
      have h₁ := hbig (e.symm p).1 (e.symm p).2
      have h₂ : #(Y p).Fict ≤ t₀ := hF _ _
      have h₃ : #(Y p).P = #(X (e.symm p).1 (e.symm p).2).P := rfl
      omega))
  have hY (a : Fin r) (j : J × Fin f) : e.symm (e (a, j)) = (a, j) := e.symm_apply_apply _
  have hrow (p : Fin P) : (Y p).IsRow (row p) := by
    have hmem (k : Fin T) : (Y p).cons (row p k).1 (row p k).2 ∧
        (row p k).1 ∉ famS C hq (e.symm p).2 ∪ famS C hq (famNext J f (e.symm p).2) ∧
        (row p k).2 ∉ famS C hq (e.symm p).2 ∪ famS C hq (famNext J f (e.symm p).2) := by
      rcases mem_union.mp (h1 p k) with h | h
      · exact ⟨(Y p).fict_in _ h, (Y p).fict_avoid _ h⟩
      · have := (mem_filter.mp h).2
        exact ⟨this.1, this.2.2⟩
    exact ⟨fun k => (hmem k).1, fun k => (hmem k).2, h2 p, h4 p⟩
  refine ⟨fun a j => row (e (a, j)), fun a j => ?_, fun k a b j j' hne => ?_, fun a j k => h6 _ k⟩
  · have := hrow (e (a, j))
    have hg : ∀ x : Fin r × (J × Fin f), x = (a, j) → (X x.1 x.2).IsRow (row (e (a, j))) →
        (X a j).IsRow (row (e (a, j))) := by
      rintro _ rfl h
      exact h
    exact hg _ (hY a j) this
  · exact h5 k _ _ (fun h => hne (e.injective h))

end CKLOT
