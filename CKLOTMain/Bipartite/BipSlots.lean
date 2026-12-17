/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.SlotAssignment

@[expose] public section

/-!
# Slot rows that extend earlier ones

In the bipartite case the coarse special factors are chosen after the chord absorber, hence after
the rows of the fine special factors. `exists_slot_rows_avoiding` assigns rows to a new family of
special path systems while the starts (ends) already used at slot `k` form a given set `U₀ k`
(`E₀ k`). It iterates the one-row lemma `exists_slot_row`.

`card_slots_le` and `card_used_inter_le` bound these sets for a family of existing rows.
-/

namespace CKLOT

open Finset
open scoped Classical

variable {α : Type*}

/-- A vertex is used at no more slots than there are rows whose support contains it. -/
theorem card_slots_le {ι : Type*} [Fintype ι] {T : ℕ} (f : ι → Fin T → α) (supp : ι → Finset α)
    (hinj : ∀ q, Function.Injective (f q)) (hs : ∀ q k, f q k ∈ supp q) (a : α) :
    #(univ.filter fun k => a ∈ univ.image fun q => f q k) ≤ #(univ.filter fun q => a ∈ supp q) := by
  have hex (k : Fin T) (hk : k ∈ univ.filter fun k => a ∈ univ.image fun q => f q k) :
      ∃ q, f q k = a := by
    obtain ⟨q, _, hq⟩ := mem_image.mp (mem_filter.mp hk).2
    exact ⟨q, hq⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  choose! g hg using hex
  apply card_le_card_of_injOn g
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _, hg k hk ▸ hs _ _⟩
  · intro k hk l hl h
    have h₁ := hg k hk
    have h₂ := hg l hl
    rw [h] at h₁
    exact hinj _ (h₁.trans h₂.symm)

/-- At one slot, the vertices used inside `A` are at most the rows meeting `A`. -/
theorem card_used_inter_le {ι : Type*} [Fintype ι] {T : ℕ} (f : ι → Fin T → α)
    (supp : ι → Finset α) (hs : ∀ q k, f q k ∈ supp q) (k : Fin T) (A : Finset α) :
    #((univ.image fun q => f q k) ∩ A) ≤ #(univ.filter fun q => ¬ Disjoint (supp q) A) := by
  refine (card_le_card (t := (univ.filter fun q => ¬ Disjoint (supp q) A).image fun q => f q k)
    ?_).trans card_image_le
  intro a ha
  obtain ⟨h, hA⟩ := mem_inter.mp ha
  obtain ⟨q, _, rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, not_disjoint_iff.mpr ⟨_, hs q k, hA⟩⟩, rfl⟩

/-- Rows for a family of special path systems, avoiding at slot `k` the starts `U₀ k` and the ends
`E₀ k` used before. -/
theorem exists_slot_rows_avoiding {T R O R₀ O₀ : ℕ} (U₀ E₀ : Fin T → Finset α) :
    ∀ {P : ℕ} (supp : Fin P → Finset α) (F Cand : Fin P → Finset (α × α)),
    (∀ p, ∀ c ∈ F p, ∀ d ∈ F p, c ≠ d → Disjoint (pairEnds c) (pairEnds d)) →
    (∀ p, ∀ c ∈ F p, c.1 ≠ c.2) →
    (∀ p, ∀ c ∈ F p, c.1 ∈ supp p ∧ c.2 ∈ supp p) →
    (∀ p, ∀ c ∈ Cand p, c.1 ∈ supp p ∧ c.2 ∈ supp p) →
    (∀ a, #(univ.filter fun q => a ∈ supp q) ≤ R) →
    (∀ p, #(univ.filter fun q => ¬ Disjoint (supp q) (supp p)) ≤ O) →
    (∀ a, #(univ.filter fun k => a ∈ U₀ k) ≤ R₀) →
    (∀ a, #(univ.filter fun k => a ∈ E₀ k) ≤ R₀) →
    (∀ p k, #(U₀ k ∩ supp p) ≤ O₀) → (∀ p k, #(E₀ k ∩ supp p) ≤ O₀) →
    (∀ p, #(F p) + 2 * (R₀ + R) ≤ T) →
    (∀ p (S : Finset α), #S ≤ 2 * T + 2 * (O₀ + O) →
      ∃ c ∈ Cand p, c.1 ∉ S ∧ c.2 ∉ S ∧ c.1 ≠ c.2) →
    ∃ row : Fin P → Fin T → α × α,
      (∀ q k, row q k ∈ F q ∪ Cand q) ∧ (∀ q, ∀ c ∈ F q, ∃ k, row q k = c) ∧
      (∀ q k, (row q k).1 ≠ (row q k).2) ∧
      (∀ q k l, k ≠ l → Disjoint (pairEnds (row q k)) (pairEnds (row q l))) ∧
      (∀ k q q', q ≠ q' → (row q k).1 ≠ (row q' k).1 ∧ (row q k).2 ≠ (row q' k).2) ∧
      ∀ q k, (row q k).1 ∉ U₀ k ∧ (row q k).2 ∉ E₀ k := by
  intro P
  induction P with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨fun q => q.elim0, fun q => q.elim0, fun q => q.elim0, fun q => q.elim0,
      fun q => q.elim0, fun _ q => q.elim0, fun q => q.elim0⟩
  | succ P ih =>
    intro supp F Cand hFm hFl hFs hCs hR hO hU hE hU' hE' hT hCand
    have hcs : Function.Injective (Fin.castSucc : Fin P → Fin (P + 1)) := Fin.castSucc_injective P
    have hR' (a : α) : #(univ.filter fun q : Fin P => a ∈ supp q.castSucc) ≤ R :=
      (card_le_card_of_injOn Fin.castSucc (fun q hq => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
        exact hq) hcs.injOn).trans (hR a)
    have hO' (p : Fin (P + 1)) :
        #(univ.filter fun q : Fin P => ¬ Disjoint (supp q.castSucc) (supp p)) ≤ O :=
      (card_le_card_of_injOn Fin.castSucc (fun q hq => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
        exact hq) hcs.injOn).trans (hO p)
    obtain ⟨prev, h1, h2, h3, h4, h5, h6⟩ := ih (fun q => supp q.castSucc)
      (fun q => F q.castSucc) (fun q => Cand q.castSucc) (fun q => hFm _) (fun q => hFl _)
      (fun q => hFs _) (fun q => hCs _) hR' (fun p => hO' _) hU hE (fun p => hU' _)
      (fun p => hE' _) (fun p => hT _) (fun p => hCand _)
    have hsupp (q : Fin P) (k : Fin T) :
        (prev q k).1 ∈ supp q.castSucc ∧ (prev q k).2 ∈ supp q.castSucc := by
      rcases mem_union.mp (h1 q k) with h | h
      · exact hFs _ _ h
      · exact hCs _ _ h
    have hi1 (q : Fin P) : Function.Injective fun k => (prev q k).1 := by
      intro k l hkl
      by_contra hne
      exact disjoint_left.mp (h4 q k l hne) (mem_pairEnds.mpr (Or.inl rfl))
        (mem_pairEnds.mpr (Or.inl hkl))
    have hi2 (q : Fin P) : Function.Injective fun k => (prev q k).2 := by
      intro k l hkl
      by_contra hne
      exact disjoint_left.mp (h4 q k l hne) (mem_pairEnds.mpr (Or.inr rfl))
        (mem_pairEnds.mpr (Or.inr hkl))
    let U (k : Fin T) := U₀ k ∪ univ.image fun q => (prev q k).1
    let E (k : Fin T) := E₀ k ∪ univ.image fun q => (prev q k).2
    have hcount (V V' : Fin T → Finset α) (a : α)
        (h : #(univ.filter fun k => a ∈ V k) ≤ R₀) (h' : #(univ.filter fun k => a ∈ V' k) ≤ R) :
        #(univ.filter fun k => a ∈ V k ∪ V' k) ≤ R₀ + R := by
      simp only [mem_union, filter_or]
      exact (card_union_le _ _).trans (Nat.add_le_add h h')
    have hinter (V V' A : Finset α) (h : #(V ∩ A) ≤ O₀) (h' : #(V' ∩ A) ≤ O) :
        #((V ∪ V') ∩ A) ≤ O₀ + O := by
      rw [union_inter_distrib_right]
      exact (card_union_le _ _).trans (Nat.add_le_add h h')
    obtain ⟨r, r1, r2, r3, r4, r5⟩ := exists_slot_row (R := R₀ + R) (O := O₀ + O)
      (supp (Fin.last P)) (F (Fin.last P)) (Cand (Fin.last P)) U E (hFm _) (hFl _) (hCs _)
      (fun a => hcount _ _ a (hU a) ((card_slots_le (fun q k => (prev q k).1) _ hi1
        (fun q k => (hsupp q k).1) a).trans (hR' a)))
      (fun a => hcount _ _ a (hE a) ((card_slots_le (fun q k => (prev q k).2) _ hi2
        (fun q k => (hsupp q k).2) a).trans (hR' a)))
      (fun k => hinter _ _ _ (hU' _ k) ((card_used_inter_le (fun q k => (prev q k).1) _
        (fun q k => (hsupp q k).1) k _).trans (hO' _)))
      (fun k => hinter _ _ _ (hE' _ k) ((card_used_inter_le (fun q k => (prev q k).2) _
        (fun q k => (hsupp q k).2) k _).trans (hO' _)))
      (hT _) (hCand _)
    have hnew (k : Fin T) (j : Fin P) : (r k).1 ≠ (prev j k).1 ∧ (r k).2 ≠ (prev j k).2 :=
      ⟨fun h => (r5 k).1 (mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, h.symm⟩)),
        fun h => (r5 k).2 (mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, h.symm⟩))⟩
    let row : Fin (P + 1) → Fin T → α × α := Fin.lastCases r prev
    have hl : row (Fin.last P) = r := Fin.lastCases_last
    have hc (q : Fin P) : row q.castSucc = prev q := Fin.lastCases_castSucc q
    refine ⟨row, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      refine Fin.lastCases ?_ (fun j => ?_) q
      · rw [hl]; exact r1
      · rw [hc]; exact h1 j
    · intro q
      refine Fin.lastCases ?_ (fun j => ?_) q
      · rw [hl]; exact r2
      · rw [hc]; exact h2 j
    · intro q
      refine Fin.lastCases ?_ (fun j => ?_) q
      · rw [hl]; exact r3
      · rw [hc]; exact h3 j
    · intro q
      refine Fin.lastCases ?_ (fun j => ?_) q
      · rw [hl]; exact r4
      · rw [hc]; exact h4 j
    · intro k q q'
      refine Fin.lastCases ?_ (fun j => ?_) q
      · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) q'
        rw [hl, hc]
        exact hnew k j'
      · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) q'
        · rw [hl, hc]
          exact ⟨(hnew k j).1.symm, (hnew k j).2.symm⟩
        · rw [hc, hc]
          exact h5 k j j' (fun h' => h (congrArg Fin.castSucc h'))
    · intro q
      refine Fin.lastCases ?_ (fun j => ?_) q
      · rw [hl]
        exact fun k => ⟨fun h => (r5 k).1 (mem_union_left _ h),
          fun h => (r5 k).2 (mem_union_left _ h)⟩
      · rw [hc]; exact h6 j

end CKLOT
