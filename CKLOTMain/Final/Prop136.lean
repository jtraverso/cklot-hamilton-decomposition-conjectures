/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Proposition 1.3.6: perfect matchings in regular graphs

`prop_1_3_6`: if `n` is even and `D ≥ 2⌈n/4⌉ - 1`, every `D`-regular graph on `n` vertices has a
perfect matching. The proof uses Tutte's theorem; since the number of odd components has the parity
of `|S|`, a violating set `S` leaves at least `|S| + 2` odd components (`no_odd_family`).
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem no_odd_family (G : SimpleGraph V) [DecidableRel G.Adj] {h d : ℕ}
    (hn : Fintype.card V = 2 * h) (hreg : ∀ v, G.degree v = d) (hd : h ≤ d + 1)
    (hd' : Odd h → h ≤ d) {I : Type*} [Fintype I] (P : I → Finset V) (S : Finset V)
    (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hPS : ∀ i, Disjoint (P i) S)
    (hcl : ∀ i, ∀ x ∈ P i, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ P i) (hodd : ∀ i, Odd #(P i))
    (hI : #S + 2 ≤ Fintype.card I) : False := by
  have hnb (i : I) (x : V) (hx : x ∈ P i) : G.neighborFinset x ⊆ S ∪ (P i).erase x := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    rcases hcl i x hx y hy with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_erase.2 ⟨hy.ne', h⟩)
  have hsize (i : I) : d + 1 ≤ #S + #(P i) := by
    obtain ⟨x, hx⟩ := card_pos.1 (hodd i).pos
    have h₁ := (card_le_card (hnb i x hx)).trans (card_union_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg, card_erase_of_mem hx] at h₁
    have := (hodd i).pos
    omega
  have hsum : ∑ i, #(P i) + #S ≤ 2 * h := by
    rw [← hn, ← card_biUnion (fun i _ j _ hij => hP i j hij), ← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_biUnion_left]
      exact fun i _ => hPS i
  have hlow (c : ℕ) (hc : ∀ i, c ≤ #(P i)) : Fintype.card I * c ≤ ∑ i, #(P i) := by
    have := card_nsmul_le_sum (univ : Finset I) (fun i => #(P i)) c (fun i _ => hc i)
    simpa using this
  have h1 := hlow 1 (fun i => (hodd i).pos)
  have h2 := hlow (d + 1 - #S) (fun i => by have := hsize i; omega)
  have hsh : #S + 1 ≤ h := by omega
  rcases Nat.eq_zero_or_pos #S with hs | hs
  · -- `S` is empty: two components of size `h`
    rw [hs, Nat.sub_zero] at h2
    have h3 : 2 * (d + 1) ≤ 2 * h := by
      have := Nat.mul_le_mul_right (d + 1) (show 2 ≤ Fintype.card I by omega)
      omega
    have hdh : d + 1 = h := by omega
    have heven : ¬ Odd h := fun ho => by have := hd' ho; omega
    have : 0 < Fintype.card I := by omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.1 this
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card I) i
    have h4 : #(P i) + #(P j) ≤ ∑ i, #(P i) := by
      have := sum_le_sum_of_subset (f := fun i => #(P i)) (subset_univ {i, j})
      rwa [sum_pair hj.symm] at this
    have h5 := hsize i
    have h6 := hsize j
    apply heven
    have h7 : #(P i) = h := by omega
    exact h7 ▸ hodd i
  · -- otherwise `|S| = h - 1` and all components are single vertices
    have h3 : (#S + 2) * (h - #S) ≤ 2 * h - #S := by
      have e₁ := Nat.mul_le_mul hI (show h - #S ≤ d + 1 - #S by omega)
      omega
    have hs' : #S + 1 = h := by
      by_contra hne
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show #S + 2 ≤ h by omega)
      have e₁ : h - #S = a + 2 := by omega
      have e₂ : 2 * h - #S = #S + 4 + 2 * a := by omega
      rw [e₁, e₂] at h3
      nlinarith
    have hone (i : I) : #(P i) = 1 := by
      have h4 := add_sum_erase univ (fun i => #(P i)) (mem_univ i)
      have h5 := card_nsmul_le_sum (univ.erase i) (fun i => #(P i)) 1 (fun i _ => (hodd i).pos)
      rw [card_erase_of_mem (mem_univ i), card_univ, smul_eq_mul, mul_one] at h5
      have := (hodd i).pos
      omega
    obtain ⟨y, hy⟩ := card_pos.1 hs
    choose x hx using fun i => card_eq_one.1 (hone i)
    have hadj (i : I) : G.Adj y (x i) := by
      have h4 := hnb i (x i) (by rw [hx i]; exact mem_singleton_self _)
      rw [hx i, erase_singleton, union_empty] at h4
      have h5 := eq_of_subset_of_card_le h4 (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg]
        omega)
      have h6 : y ∈ G.neighborFinset (x i) := by rw [h5]; exact hy
      rw [SimpleGraph.mem_neighborFinset] at h6
      exact h6.symm
    have hinj : Function.Injective x := by
      intro i j hij
      by_contra hne
      exact disjoint_left.1 (hP i j hne) (by rw [hx i]; exact mem_singleton_self _)
        (by rw [hx j, hij]; exact mem_singleton_self _)
    have h7 : Fintype.card I ≤ d := by
      rw [← hreg y, ← SimpleGraph.card_neighborFinset_eq_degree, ← card_univ,
        ← card_image_of_injective univ hinj]
      refine card_le_card fun z hz => ?_
      obtain ⟨i, -, rfl⟩ := mem_image.1 hz
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj i
    have h8 : d ≤ #S := by
      have : 0 < Fintype.card I := by omega
      obtain ⟨i⟩ := Fintype.card_pos_iff.1 this
      have h4 := card_le_card (hnb i (x i) (by rw [hx i]; exact mem_singleton_self _))
      rw [hx i, erase_singleton, union_empty, SimpleGraph.card_neighborFinset_eq_degree, hreg] at h4
      exact h4
    omega

/-- **Proposition 1.3.6.** -/
theorem prop_1_3_6 (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hn : Even (Fintype.card V))
    (hreg : ∀ v, G.degree v = D) (hD : 2 * ((Fintype.card V + 3) / 4) - 1 ≤ D) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rw [SimpleGraph.tutte]
  intro u hu
  obtain ⟨h, hh⟩ := hn
  have hh2 : Fintype.card V = 2 * h := by omega
  let W := ((⊤ : G.Subgraph).deleteVerts u).verts
  let H : SimpleGraph W := ((⊤ : G.Subgraph).deleteVerts u).coe
  have hW (v : V) : v ∈ W ↔ v ∉ u := by simp [W]
  have hH (x y : W) : H.Adj x y ↔ G.Adj x.1 y.1 := by
    have h₁ := (hW x.1).1 x.2
    have h₂ := (hW y.1).1 y.2
    simp [H, h₁, h₂]
  let P (c : {c // c ∈ H.oddComponents}) : Finset V :=
    univ.filter fun v => ∃ hv : v ∈ W, H.connectedComponentMk ⟨v, hv⟩ = c.1
  have hPc (c) : (#(P c) : ℕ) = c.1.supp.ncard := by
    have e : ((P c : Finset V) : Set V) = Subtype.val '' c.1.supp := by
      ext v
      simp only [P, coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Set.mem_image,
        SimpleGraph.ConnectedComponent.mem_supp_iff]
      constructor
      · rintro ⟨hv, h⟩
        exact ⟨⟨v, hv⟩, h, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
    rw [← Set.ncard_coe_finset, e, Set.ncard_image_of_injective _ Subtype.val_injective]
  have huc : u.ncard = #u.toFinset := Set.ncard_eq_toFinset_card' u
  have hIc : Fintype.card {c // c ∈ H.oddComponents} = H.oddComponents.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hWc : Nat.card W + #u.toFinset = 2 * h := by
    have e : Nat.card W = #(u.toFinset)ᶜ := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [hW]
    rw [e, ← hh2]
    have := card_add_card_compl u.toFinset
    omega
  have hpar := SimpleGraph.odd_ncard_oddComponents H
  have hlt : u.ncard < H.oddComponents.ncard := hu
  refine no_odd_family G hh2 hreg (by omega) (fun ho => ?_) P u.toFinset ?_ ?_ ?_ ?_ ?_
  · obtain ⟨k, hk⟩ := ho
    omega
  · intro c c' hne
    rw [disjoint_left]
    intro v h h'
    obtain ⟨-, hv, e⟩ := mem_filter.1 h
    obtain ⟨-, hv', e'⟩ := mem_filter.1 h'
    exact hne (Subtype.ext (e.symm.trans e'))
  · intro c
    rw [disjoint_left]
    intro v h h'
    obtain ⟨-, hv, -⟩ := mem_filter.1 h
    exact (hW v).1 hv (Set.mem_toFinset.1 h')
  · intro c x hx y hxy
    obtain ⟨-, hv, e⟩ := mem_filter.1 hx
    by_cases hy : y ∈ u
    · exact Or.inl (Set.mem_toFinset.2 hy)
    · refine Or.inr (mem_filter.2 ⟨mem_univ _, (hW y).2 hy, ?_⟩)
      rw [← e]
      exact SimpleGraph.ConnectedComponent.sound
        ((hH ⟨y, (hW y).2 hy⟩ ⟨x, hv⟩).2 hxy.symm).reachable
  · intro c
    rw [hPc]
    exact c.2
  · rw [hIc]
    rw [huc] at hlt
    rcases Nat.lt_or_ge (#u.toFinset + 1) H.oddComponents.ncard with h' | h'
    · exact h'
    · exfalso
      have e : H.oddComponents.ncard = #u.toFinset + 1 := by omega
      rw [e, Nat.odd_iff, Nat.odd_iff] at hpar
      omega

end CKLOT
