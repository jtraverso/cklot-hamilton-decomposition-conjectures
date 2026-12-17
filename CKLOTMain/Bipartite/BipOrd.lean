/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.Encoded
public import OverfullWork.KuhnOsthusWrappedPairCoordinates
public import OverfullWork.KuhnOsthusExceptionalPairStability
public import OverfullWork.ThinReserveAssembly

@[expose] public section

/-!
# Ordinary coordinates of `α ⊕ Fin T`

The robust decomposition lemma for fixed systems is stated on a vertex type `W` with an
exceptional set `Z`. We use `W = α ⊕ Fin T` and `Z = dummies α T`; this file identifies `↥Zᶜ`
with `α` (`unE`) and transports digraphs, degrees and superregular pairs.

* `ordD D`: the arcs of `D` on the ordinary vertices.
* `hostD D`: the arcs of `D` together with all arcs between ordinary and dummy vertices.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
  OverfullWork.InducedDigraphSampling
open scoped Classical

attribute [-instance] instDecidableEqSum

variable {α : Type*} [Fintype α] {T : ℕ}

theorem inl_mem_ord (x : α) : (Sum.inl x : α ⊕ Fin T) ∈ (dummies α T)ᶜ :=
  mem_compl.mpr fun h => by
    obtain ⟨k, hk⟩ := (mem_dummies _).mp h
    exact Sum.inl_ne_inr hk

theorem inr_mem_dummies (k : Fin T) : (Sum.inr k : α ⊕ Fin T) ∈ dummies α T :=
  (mem_dummies _).mpr ⟨k, rfl⟩

/-- The ordinary vertices of `α ⊕ Fin T`. -/
noncomputable def unE (α : Type*) [Fintype α] (T : ℕ) : α ≃ ↥(dummies α T)ᶜ :=
  Equiv.ofBijective (fun x => ⟨.inl x, inl_mem_ord x⟩) (by
    constructor
    · intro x y h
      exact Sum.inl_injective (congrArg Subtype.val h)
    · rintro ⟨x | k, h⟩
      · exact ⟨x, rfl⟩
      · exact (mem_compl.mp h (inr_mem_dummies k)).elim)

@[simp] theorem unE_val (x : α) : (unE α T x).val = .inl x := rfl

theorem inl_unE_symm (v : ↥(dummies α T)ᶜ) : (Sum.inl ((unE α T).symm v) : α ⊕ Fin T) = v.val := by
  rw [← unE_val, Equiv.apply_symm_apply]

/-- Arcs of `D` on the ordinary vertices. -/
def ordD (T : ℕ) (D : Digraph α) : Digraph (α ⊕ Fin T) :=
  ⟨fun u v => match u, v with
    | .inl x, .inl y => D.Adj x y
    | _, _ => False⟩

/-- Arcs of `D` and all arcs between ordinary and dummy vertices. -/
def hostD (T : ℕ) (D : Digraph α) : Digraph (α ⊕ Fin T) :=
  ⟨fun u v => match u, v with
    | .inl x, .inl y => D.Adj x y
    | .inr _, .inr _ => False
    | _, _ => True⟩

omit [Fintype α] in
theorem ordD_supp {D : Digraph α} {u v : α ⊕ Fin T} (h : (ordD T D).Adj u v) :
    ∃ x y, u = .inl x ∧ v = .inl y ∧ D.Adj x y := by
  rcases u with x | k <;> rcases v with y | l
  · exact ⟨x, y, rfl, rfl, h⟩
  all_goals exact (h : False).elim

theorem induced_ordD (D : Digraph α) : induced (ordD T D) (dummies α T)ᶜ =
    pullDirectedPair (unE α T).symm.toEmbedding (unE α T).symm.toEmbedding D := by
  ext u v
  obtain ⟨x, rfl⟩ := (unE α T).surjective u
  obtain ⟨y, rfl⟩ := (unE α T).surjective v
  change D.Adj x y ↔ D.Adj ((unE α T).symm _) ((unE α T).symm _)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem induced_hostD (D : Digraph α) : induced (hostD T D) (dummies α T)ᶜ =
    pullDirectedPair (unE α T).symm.toEmbedding (unE α T).symm.toEmbedding D := by
  ext u v
  obtain ⟨x, rfl⟩ := (unE α T).surjective u
  obtain ⟨y, rfl⟩ := (unE α T).surjective v
  change D.Adj x y ↔ D.Adj ((unE α T).symm _) ((unE α T).symm _)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

omit [Fintype α] in
theorem map_map_symm {β : Type*} (e : α ≃ β) (A : Finset α) :
    (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
  rw [map_map]
  convert map_refl
  ext x
  simp

theorem lower_pull {D : Digraph α} {ε d : ℝ} {A B : Finset α}
    (h : IsLowerSuperregularPair D ε d A B) :
    IsLowerSuperregularPair
      (pullDirectedPair (unE α T).symm.toEmbedding (unE α T).symm.toEmbedding D) ε d
      (A.map (unE α T).toEmbedding) (B.map (unE α T).toEmbedding) := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  refine ⟨p, h₁, h₂, superregular_pullDirectedPair _ _ _ _ _ _ _ ?_⟩
  rw [map_map_symm, map_map_symm]
  exact h₃

theorem degrees_ordD (D : Digraph α) (x : α) :
    inDegree (ordD T D) (.inl x) = inDegree D x ∧
      outDegree (ordD T D) (.inl x) = outDegree D x := by
  have h₁ : (univ : Finset (α ⊕ Fin T)).filter (fun u => (ordD T D).Adj u (.inl x)) =
      ((univ : Finset α).filter fun u => D.Adj u x).map .inl := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_map]
    rcases u with u | k
    · exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨v, h, he⟩ => (Sum.inl_injective he) ▸ h⟩
    · exact ⟨fun h => (h : False).elim, fun ⟨v, _, he⟩ => (Sum.inl_ne_inr he).elim⟩
  have h₂ : (univ : Finset (α ⊕ Fin T)).filter (fun u => (ordD T D).Adj (.inl x) u) =
      ((univ : Finset α).filter fun u => D.Adj x u).map .inl := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_map]
    rcases u with u | k
    · exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨v, h, he⟩ => (Sum.inl_injective he) ▸ h⟩
    · exact ⟨fun h => (h : False).elim, fun ⟨v, _, he⟩ => (Sum.inl_ne_inr he).elim⟩
  rw [← inProfile_card, ← outProfile_card, ← inProfile_card, ← outProfile_card]
  exact ⟨(congrArg card h₁).trans (card_map _), (congrArg card h₂).trans (card_map _)⟩

theorem degrees_pull_unE (D : Digraph α) (v : ↥(dummies α T)ᶜ) :
    inDegree (pullDirectedPair (unE α T).symm.toEmbedding (unE α T).symm.toEmbedding D) v =
        inDegree D ((unE α T).symm v) ∧
      outDegree (pullDirectedPair (unE α T).symm.toEmbedding (unE α T).symm.toEmbedding D) v =
        outDegree D ((unE α T).symm v) := by
  rw [← inProfile_card, ← outProfile_card, ← inProfile_card, ← outProfile_card]
  constructor
  · apply card_bij (fun u _ => (unE α T).symm u)
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    · intro u _ w _ h
      exact (unE α T).symm.injective h
    · intro u hu
      refine ⟨unE α T u, mem_filter.mpr ⟨mem_univ _, ?_⟩, Equiv.symm_apply_apply _ _⟩
      change D.Adj ((unE α T).symm (unE α T u)) _
      rw [Equiv.symm_apply_apply]
      exact (mem_filter.mp hu).2
  · apply card_bij (fun u _ => (unE α T).symm u)
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    · intro u _ w _ h
      exact (unE α T).symm.injective h
    · intro u hu
      refine ⟨unE α T u, mem_filter.mpr ⟨mem_univ _, ?_⟩, Equiv.symm_apply_apply _ _⟩
      change D.Adj _ ((unE α T).symm (unE α T u))
      rw [Equiv.symm_apply_apply]
      exact (mem_filter.mp hu).2

end CKLOT
