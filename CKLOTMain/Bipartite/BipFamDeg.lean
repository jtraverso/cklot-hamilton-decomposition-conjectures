/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipFam

@[expose] public section

/-!
# A special factor has in- and outdegree one everywhere

The consecutive pairs (fictive ones included) of the special path systems of one special factor
form a digraph with all in- and outdegrees `1`. This is
`winding_interval_factor_exact_semidegrees` of the dependency, used without dummies.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

attribute [-instance] instDecidableEqSum

variable {α J : Type*} [Fintype α] [Fintype J] {f q : ℕ}

/-- The consecutive pairs of a system. -/
def FixSys.consD {Gd : Digraph α} {A S E : Finset α} (X : FixSys Gd A S E) : Digraph α := ⟨X.cons⟩

/-- The same paths with every consecutive pair regarded as a real arc. -/
theorem FixSys.exists_top {Gd : Digraph α} {A S E : Finset α} (X : FixSys Gd A S E) :
    ∃ Y : FixSys (⟨fun _ _ => True⟩ : Digraph α) A S E, Y.P = X.P ∧ Y.Fict = ∅ :=
  ⟨⟨X.P, ∅, ⟨X.sys.len, X.sys.nodup, X.sys.disj, fun p hp =>
      (X.sys.chain p hp).imp fun _ _ _ => Or.inl trivial⟩, X.head, X.last, X.cardS, X.cardE, X.cover,
    by simp, by simp, by simp⟩, rfl, rfl⟩

theorem fam_round_degree {Gd : Digraph α} {C : J × Fin (f * q) → Finset α} {hq : 0 < q} {s : ℕ}
    (hf : 2 ≤ f) (hs : ∀ i, #(C i) = s) (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hc : ∀ x, ∃ i, x ∈ C i)
    (X : ∀ j : J × Fin f, FixSys Gd (famA C hq j) (famS C hq j) (famS C hq (famNext J f j))) :
    Pairwise (fun i j => Disjoint (X i).consD (X j).consD) ∧
      ∀ v, inDegree (⨆ j, (X j).consD) v = 1 ∧ outDegree (⨆ j, (X j).consD) v = 1 := by
  choose Y hY₁ hY₂ using fun j => (X j).exists_top
  have hrow (j : J × Fin f) : (Y j).IsRow (T := 0) (fun k => k.elim0) :=
    ⟨fun k => k.elim0, fun k => k.elim0, fun e he => by rw [hY₂] at he; simp at he, fun k => k.elim0⟩
  let CW (i : J × Fin (f * q)) : Finset (α ⊕ Fin 0) := (C i).map .inl
  have hset (j : J × Fin f) : (famA C hq j).map (.inl : α ↪ α ⊕ Fin 0) =
      univ.biUnion (fun p => CW (j.1, intervalPosition j.2 p)) ∪
        CW ((famNext J f j).1, intervalPosition (famNext J f j).2 ⟨0, hq⟩) := by
    rw [famA, map_union]
    congr 1
    ext x
    simp only [CW, mem_map, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨v, ⟨j, hv⟩, he⟩ => ⟨j, v, hv, he⟩, fun ⟨j, v, hv, he⟩ => ⟨v, ⟨j, hv⟩, he⟩⟩
  have hex (j : J × Fin f) : ∃ F : OriginalInterval (⟨fun _ _ => True⟩ : Digraph (α ⊕ Fin 0))
      (dummies α 0) (univ.biUnion (fun p => CW (j.1, intervalPosition j.2 p)) ∪
        CW ((famNext J f j).1, intervalPosition (famNext J f j).2 ⟨0, hq⟩))
      (CW (j.1, intervalPosition j.2 ⟨0, hq⟩))
      (CW ((famNext J f j).1, intervalPosition (famNext J f j).2 ⟨0, hq⟩)),
      F.digraph = ordD 0 (X j).consD := by
    obtain ⟨F, hF⟩ := (Y j).exists_originalInterval (hrow j)
      (G := (⟨fun _ _ => True⟩ : Digraph (α ⊕ Fin 0))) (fun _ _ _ => trivial)
    refine ⟨F.castSets (hset j) rfl rfl, (F.castSets_digraph _ _ _).trans (hF.trans ?_)⟩
    ext u v
    rcases u with x | k
    · rcases v with y | k
      · change ((Y j).cons x y ∧ ∀ k : Fin 0, _) ↔ (X j).cons x y
        unfold FixSys.cons
        rw [hY₁]
        exact ⟨fun h => h.1, fun h => ⟨h, fun k => k.elim0⟩⟩
      · exact k.elim0
    · exact k.elim0
  choose F hF using hex
  obtain ⟨h₁, h₂⟩ := winding_interval_factor_exact_semidegrees (Z := dummies α 0) CW hq hf s
    (fun i => (card_map _).trans (hs i)) (fun i j hij => (disjoint_map _).mpr (hd i j hij))
    (fun x _ => by
      rcases x with x | k
      · obtain ⟨i, hi⟩ := hc x
        exact ⟨i, mem_map_of_mem _ hi⟩
      · exact k.elim0) F
  refine ⟨fun i j hij => ?_, fun v => ?_⟩
  · have h : Disjoint (F i).digraph (F j).digraph := h₁ hij
    change Disjoint (X i).consD (X j).consD
    rw [hF, hF] at h
    rw [disjoint_iff_inf_le]
    rintro x y ⟨a, b⟩
    exact dg_false (x := .inl x) (y := .inl y) h a b
  · have h := h₂ (.inl v)
    have hv : (Sum.inl v : α ⊕ Fin 0) ∉ dummies α 0 := mem_compl.mp (inl_mem_ord v)
    simp only [hv, ite_false] at h
    have hsup : (⨆ i, (F i).digraph) = ordD 0 (⨆ j, (X j).consD) := by
      ext u w
      simp only [Digraph.iSup_adj, hF]
      rcases u with x | k
      · rcases w with y | k
        · exact (Digraph.iSup_adj (f := fun j => (X j).consD) (a := x) (b := y)).symm
        · exact k.elim0
      · exact k.elim0
    obtain ⟨d₁, d₂⟩ := degrees_ordD (T := 0) (⨆ j, (X j).consD) v
    rw [← hsup] at d₁ d₂
    exact ⟨d₁.symm.trans h.1, d₂.symm.trans h.2⟩

end CKLOT
