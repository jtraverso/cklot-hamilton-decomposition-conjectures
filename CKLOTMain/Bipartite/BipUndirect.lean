/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipAlphaNum
public import CKLOTMain.Bipartite.BipCorCycle

@[expose] public section

/-!
# From directed cycles with fictive edges to edge-disjoint Hamilton cycles

`undirected_of_decomp`: the Hamilton cycles of `DecompOf` on the clustered vertices `↥B` become
edge-disjoint Hamilton cycles of `V`, once every directed cycle through the `i`-th system can be
rerouted through the balanced exceptional system `JJ i` (`exists_undirected_cycle`), the digraph of
all real arcs has no `2`-cycle, and the edges of the `JJ i` are new and pairwise disjoint.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

variable {V I : Type*} [Fintype V] {B : Finset V}

/-- `u v` is an arc of `D` in one of the two directions. -/
def symAdj (D : Digraph ↥B) (u v : V) : Prop :=
  ∃ x y : ↥B, (x.val = u ∧ y.val = v ∨ x.val = v ∧ y.val = u) ∧ D.Adj x y

theorem symAdj.symm {D : Digraph ↥B} {u v : V} (h : symAdj D u v) : symAdj D v u := by
  obtain ⟨x, y, h | h, hd⟩ := h
  · exact ⟨x, y, Or.inr h, hd⟩
  · exact ⟨x, y, Or.inl h, hd⟩

/-- All real arcs of the systems. -/
def realAll (cns : I → ↥B → ↥B → Prop) (Fi : I → Finset (↥B × ↥B)) : Digraph ↥B :=
  ⟨fun x y => ∃ i, cns i x y ∧ (x, y) ∉ Fi i⟩

theorem undirected_of_decomp {cns : I → ↥B → ↥B → Prop} {Fi : I → Finset (↥B × ↥B)}
    {U : Digraph ↥B} (JJ : I → Finset (List V)) (hD : DecompOf cns Fi U)
    (hcyc : ∀ i, ∀ τ : Equiv.Perm ↥B, (∀ x y, τ.SameCycle x y) → (∀ x y, cns i x y → τ x = y) →
      ∃ C : List V, C.Nodup ∧ (∀ v, v ∈ C) ∧
        CycChain (fun u v => (∃ x y, (x.val = u ∧ y.val = v ∨ x.val = v ∧ y.val = u) ∧ τ x = y ∧
          (x, y) ∉ Fi i) ∨ psAdj (JJ i) u v) C)
    (h2 : ∀ x y, (U ⊔ realAll cns Fi).Adj x y → ¬ (U ⊔ realAll cns Fi).Adj y x)
    (hJ : ∀ i u v, psAdj (JJ i) u v → ¬ symAdj (U ⊔ realAll cns Fi) u v)
    (hJJ : ∀ i j, i ≠ j → ∀ u v, psAdj (JJ i) u v → ¬ psAdj (JJ j) u v) :
    ∃ C : I → List V, (∀ i, (C i).Nodup ∧ (∀ v, v ∈ C i)) ∧
      (∀ i u v, CycAdj (C i) u v → symAdj (U ⊔ realAll cns Fi) u v ∨ psAdj (JJ i) u v) ∧
      ∀ i j, i ≠ j → ∀ u v, CycAdj (C i) u v → ¬ CycAdj (C j) u v := by
  obtain ⟨τ, h₁, h₂, h₃, h₄⟩ := hD
  choose C c₁ c₂ c₃ using fun i => hcyc i (τ i) (h₁ i) (h₂ i)
  let N (i : I) (u v : V) : Prop := ∃ x y : ↥B, (x.val = u ∧ y.val = v ∨ x.val = v ∧ y.val = u) ∧
    τ i x = y ∧ (x, y) ∉ Fi i
  have hNs (i : I) (u v : V) (h : N i u v) : N i v u := by
    obtain ⟨x, y, h | h, h'⟩ := h
    · exact ⟨x, y, Or.inr h, h'⟩
    · exact ⟨x, y, Or.inl h, h'⟩
  have hC (i : I) (u v : V) (h : CycAdj (C i) u v) : N i u v ∨ psAdj (JJ i) u v :=
    CycChain.cycAdj_le (R := fun u v => N i u v ∨ psAdj (JJ i) u v)
      (fun a b h => h.imp (hNs i a b) psAdj.symm) (c₃ i) h
  have harc (i : I) (x y : ↥B) (h : τ i x = y ∧ (x, y) ∉ Fi i) : (U ⊔ realAll cns Fi).Adj x y :=
    (h₄ x y).mp ⟨i, h⟩
  have hN (i : I) (u v : V) (h : N i u v) : symAdj (U ⊔ realAll cns Fi) u v := by
    obtain ⟨x, y, hxy, h'⟩ := h
    exact ⟨x, y, hxy, harc i x y h'⟩
  refine ⟨C, fun i => ⟨c₁ i, c₂ i⟩, fun i u v h => (hC i u v h).imp (hN i u v) id, ?_⟩
  intro i j hij u v hi hj
  rcases hC i u v hi with a | a <;> rcases hC j u v hj with b | b
  · obtain ⟨x, y, hxy, hx, hx'⟩ := a
    obtain ⟨x', y', hxy', hy, hy'⟩ := b
    have hcase : (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
      rcases hxy with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;> rcases hxy' with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
      · exact Or.inl ⟨Subtype.ext (a₁.trans b₁.symm), Subtype.ext (a₂.trans b₂.symm)⟩
      · exact Or.inr ⟨Subtype.ext (a₁.trans b₂.symm), Subtype.ext (a₂.trans b₁.symm)⟩
      · exact Or.inr ⟨Subtype.ext (a₁.trans b₂.symm), Subtype.ext (a₂.trans b₁.symm)⟩
      · exact Or.inl ⟨Subtype.ext (a₁.trans b₁.symm), Subtype.ext (a₂.trans b₂.symm)⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine h₃ i j x hij ?_ ?_ (hx.trans hy.symm)
      · rw [hx]; exact hx'
      · rw [hy]; exact hy'
    · exact h2 _ _ (harc i _ _ ⟨hx, hx'⟩) (harc j _ _ ⟨hy, hy'⟩)
  · exact hJ j u v b (hN i u v a)
  · exact hJ i u v a (hN j u v b)
  · exact hJJ i j hij u v a b

end CKLOT
