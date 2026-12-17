/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipFam

@[expose] public section

/-!
# Decoding the Hamilton cycles that carry fixed special path systems

* `FixSys.exists_decode`: a Hamilton cycle of `α ⊕ Fin T` containing an encoded system contracts to
  a Hamilton cycle of `α` following the system (fictive pairs included).
* `decoded_decomposition`: if the encoded cycles partition the encoded arcs, the non-fictive arcs of
  the contracted cycles partition the original arcs.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

attribute [-instance] instDecidableEqSum

variable {α : Type*}

theorem FixSys.exists_decode [Fintype α] {Gd : Digraph α} {A S E : Finset α}
    (X : FixSys Gd A S E) {T : ℕ} {row : Fin T → α × α} (hr : X.IsRow row)
    (σ : Equiv.Perm (α ⊕ Fin T)) (hσ : HasSpanningCycle (fun x y => σ x = y))
    (hX : X.encD row ≤ ⟨fun x y => σ x = y⟩) :
    ∃ τ : Equiv.Perm α, (∀ x y, τ.SameCycle x y) ∧ (∀ x y, X.cons x y → τ x = y) ∧
      ∀ x y, (τ x = y ∧ (x, y) ∉ X.Fict) ↔ (σ (.inl x) = .inl y ∨ (X.routD row).Adj x y) := by
  have hstart (k : Fin T) : σ (.inl (row k).1) = .inr k :=
    dg_le hX (.inl (row k).1) (.inr k) (rfl : (row k).1 = (row k).1)
  have hown : ∀ x y, (rowArcs row).Adj x y → σ x = y := by
    rintro x y (⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩)
    · exact hstart k
    · exact dg_le hX (.inr k) (.inl (row k).2) (rfl : (row k).2 = (row k).2)
  obtain ⟨τ, hτ, hrow, hstep⟩ := decode_row_cycle σ hσ row hown
  have hcons (x y : α) (h : X.cons x y) : τ x = y := by
    by_cases hk : ∃ k, row k = (x, y)
    · obtain ⟨k, hk⟩ := hk
      have := hrow k
      rwa [hk] at this
    · have h₁ : σ (.inl x) = .inl y :=
        dg_le hX (.inl x) (.inl y) (⟨h, fun k hk' => hk ⟨k, hk'⟩⟩ : X.cons x y ∧ _)
      rcases hstep x with h₂ | ⟨k, rfl, _⟩
      · exact Sum.inl_injective (h₂.symm.trans h₁)
      · exact (Sum.inr_ne_inl ((hstart k).symm.trans h₁)).elim
  refine ⟨τ, hτ, hcons, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨rfl, hf⟩
    rcases hstep x with h | ⟨k, hx, hy⟩
    · exact Or.inl h
    · have hk : row k = (x, τ x) := Prod.ext hx.symm hy.symm
      refine Or.inr ⟨⟨?_, hf⟩, k, hk⟩
      have := hr.cons k
      rwa [hk] at this
  · rintro (h | ⟨h, _⟩)
    · have hτx : τ x = y := by
        rcases hstep x with h₂ | ⟨k, rfl, _⟩
        · exact Sum.inl_injective (h₂.symm.trans h)
        · exact (Sum.inr_ne_inl ((hstart k).symm.trans h)).elim
      refine ⟨hτx, fun hf => ?_⟩
      obtain ⟨k, hk⟩ := hr.fict _ hf
      have := hstart k
      rw [hk] at this
      exact Sum.inr_ne_inl (this.symm.trans h)
    · exact ⟨hcons x y h.1, h.2⟩

/-- The non-fictive arcs of the contracted cycles partition the original arcs. -/
theorem decoded_decomposition {I : Type*} {T : ℕ} (σ : I → Equiv.Perm (α ⊕ Fin T))
    (τ : I → Equiv.Perm α) (Fi : I → Finset (α × α)) (real rout : I → Digraph α) (U : Digraph α)
    (hchar : ∀ i x y, (τ i x = y ∧ (x, y) ∉ Fi i) ↔
      (σ i (.inl x) = .inl y ∨ (rout i).Adj x y))
    (hrout : ∀ i, rout i ≤ real i) (hσ : ∀ i i', i ≠ i' → ∀ v, σ i v ≠ σ i' v)
    (hreal : ∀ i i', i ≠ i' → Disjoint (real i) (real i')) (hU : ∀ i, Disjoint U (real i))
    (hun : ∀ x y, (∃ i, σ i (.inl x) = .inl y) ↔
      U.Adj x y ∨ ∃ i, (real i).Adj x y ∧ ¬ (rout i).Adj x y) :
    (∀ i i' x, i ≠ i' → (x, τ i x) ∉ Fi i → (x, τ i' x) ∉ Fi i' → τ i x ≠ τ i' x) ∧
      ∀ x y, (∃ i, τ i x = y ∧ (x, y) ∉ Fi i) ↔ U.Adj x y ∨ ∃ i, (real i).Adj x y := by
  have hmix (i i' : I) (x y : α) (h : σ i (.inl x) = .inl y) (h' : (rout i').Adj x y) : False := by
    rcases (hun x y).mp ⟨i, h⟩ with hu | ⟨j, hj, hn⟩
    · exact disjoint_iff_inf_le.mp (hU i') ⟨hu, hrout i' h'⟩
    · by_cases hji : j = i'
      · exact hn (hji ▸ h')
      · exact disjoint_iff_inf_le.mp (hreal j i' hji) ⟨hj, hrout i' h'⟩
  constructor
  · intro i i' x hne h h' he
    rcases (hchar i x (τ i x)).mp ⟨rfl, h⟩ with h₁ | h₁ <;>
      rcases (hchar i' x (τ i' x)).mp ⟨rfl, h'⟩ with h₂ | h₂
    · exact hσ i i' hne _ (h₁.trans (he ▸ h₂.symm))
    · exact hmix i i' x _ h₁ (he ▸ h₂)
    · exact hmix i' i x _ h₂ (he ▸ h₁)
    · exact disjoint_iff_inf_le.mp (hreal i i' hne) ⟨hrout i h₁, hrout i' (he ▸ h₂)⟩
  · intro x y
    simp only [hchar]
    constructor
    · rintro ⟨i, h | h⟩
      · rcases (hun x y).mp ⟨i, h⟩ with hu | ⟨j, hj, _⟩
        · exact Or.inl hu
        · exact Or.inr ⟨j, hj⟩
      · exact Or.inr ⟨i, hrout i h⟩
    · rintro (h | ⟨i, h⟩)
      · obtain ⟨i, hi⟩ := (hun x y).mpr (Or.inl h)
        exact ⟨i, Or.inl hi⟩
      · by_cases hn : (rout i).Adj x y
        · exact ⟨i, Or.inr hn⟩
        · obtain ⟨j, hj⟩ := (hun x y).mpr (Or.inr ⟨i, h, hn⟩)
          exact ⟨j, Or.inl hj⟩

end CKLOT
