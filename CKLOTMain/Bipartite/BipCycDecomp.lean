/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma4211
public import OverfullWork.RobustHamiltonDecomposition

/-!
# Edge-disjoint Hamilton cycles and Hamilton decompositions

* `card_cyc_nbrs`: in a union of edge-disjoint Hamilton cycles every degree is twice their number;
* `degree_delCyc_eq`: degrees after deleting edge-disjoint Hamilton cycles;
* `hamiltonDecomposition_of_cycles`: `k` edge-disjoint Hamilton cycles in a `2k`-regular graph are a
  Hamilton decomposition.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem card_cycAdj_nbrs {T : List V} (hnd : T.Nodup) (hall : ∀ v, v ∈ T)
    (h3 : 3 ≤ Fintype.card V) {G : SimpleGraph V} (hG : ∀ u v, CycAdj T u v → G.Adj u v) (v : V) :
    #(univ.filter fun w => CycAdj T v w) = 2 := by
  have hlen : 3 ≤ T.length := by
    have h : T.toFinset = univ := by
      ext v
      simp [hall v]
    have h' := List.toFinset_card_of_nodup hnd
    rw [h, card_univ] at h'
    omega
  apply le_antisymm
  · refine le_trans (card_le_card fun w hw => ?_)
      ((SimpleGraph.card_neighborFinset_eq_degree _ v).trans_le (degree_cycGraph_le hnd v))
    rw [SimpleGraph.mem_neighborFinset, cycGraph_adj]
    have h := (mem_filter.mp hw).2
    exact ⟨(hG _ _ h).ne, h⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := exists_two_cycAdj hnd hlen (hall v)
    rw [← card_pair hab]
    refine card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hw with rfl | hw
    · exact ha
    · rw [mem_singleton.mp hw]
      exact hb

theorem card_cyc_nbrs {I : Type*} [Fintype I] {T : I → List V}
    (hT : ∀ i, (T i).Nodup ∧ ∀ v, v ∈ T i) (h3 : 3 ≤ Fintype.card V) {G : SimpleGraph V}
    (hG : ∀ i u v, CycAdj (T i) u v → G.Adj u v)
    (hd : ∀ i j, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v) (v : V) :
    ∃ S : Finset V, (∀ w, w ∈ S ↔ ∃ i, CycAdj (T i) v w) ∧ #S = 2 * Fintype.card I := by
  refine ⟨univ.biUnion fun i => univ.filter fun w => CycAdj (T i) v w, fun w => by simp, ?_⟩
  rw [card_biUnion]
  · rw [sum_congr rfl (fun i _ => card_cycAdj_nbrs (hT i).1 (hT i).2 h3 (hG i) v)]
    simp [mul_comm]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [disjoint_left]
    intro w hi hj
    exact hd i j hij v w (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem degree_delCyc_eq (G : SimpleGraph V) [DecidableRel G.Adj] {T : ℕ → List V} {r : ℕ}
    (hT : ∀ j < r, (T j).Nodup ∧ (∀ v, v ∈ T j) ∧ CycChain G.Adj (T j))
    (hd : ∀ i < r, ∀ j < r, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v)
    (h3 : 3 ≤ Fintype.card V) (v : V) : (delCyc G T r).degree v + 2 * r = G.degree v := by
  have hG (i : Fin r) (u v) (h : CycAdj (T i) u v) : G.Adj u v :=
    (hT i i.2).2.2.cycAdj_le (fun a b h => h.symm) h
  obtain ⟨S, hS, h₁⟩ := card_cyc_nbrs (I := Fin r) (T := fun i => T i)
    (fun i => ⟨(hT i i.2).1, (hT i i.2).2.1⟩) h3 hG
    (fun i j hij => hd i i.2 j j.2 (fun h => hij (Fin.ext h))) v
  rw [Fintype.card_fin] at h₁
  rw [← h₁, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_union_of_disjoint]
  · congr 1
    ext w
    rw [mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hS]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact h.1
      · exact hG i _ _ h
    · intro h
      by_cases h' : ∃ i : Fin r, CycAdj (T i) v w
      · exact Or.inr h'
      · exact Or.inl ⟨h, fun ⟨j, hj, hc⟩ => h' ⟨⟨j, hj⟩, hc⟩⟩
  · rw [disjoint_left]
    intro w h h'
    rw [SimpleGraph.mem_neighborFinset] at h
    obtain ⟨i, hi⟩ := (hS w).mp h'
    exact h.2 ⟨i, i.2, hi⟩

theorem hamiltonDecomposition_of_cycles {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (h3 : 3 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree (2 * k)) {T : Fin k → List V}
    (hT : ∀ i, (T i).Nodup ∧ ∀ v, v ∈ T i) (hG : ∀ i u v, CycAdj (T i) u v → G.Adj u v)
    (hd : ∀ i j, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v) :
    Nonempty (HamiltonDecomposition G k) := by
  have hadj (i : Fin k) {u v : V} : (cycGraph (T i)).Adj u v ↔ CycAdj (T i) u v := by
    rw [cycGraph_adj]
    exact ⟨fun h => h.2, fun h => ⟨(hG i _ _ h).ne, h⟩⟩
  refine ⟨⟨fun i => cycGraph (T i), fun i u v h => hG i u v ((hadj i).mp h), ?_, ?_, ?_⟩⟩
  · intro v w hvw
    obtain ⟨S, hS, h₁⟩ := card_cyc_nbrs hT h3 hG hd v
    rw [Fintype.card_fin] at h₁
    have h₂ : S = G.neighborFinset v := by
      apply eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨i, hi⟩ := (hS w).mp hw
        rw [SimpleGraph.mem_neighborFinset]
        exact hG i _ _ hi
      · rw [h₁, SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    have h₃ : w ∈ S := by
      rw [h₂, SimpleGraph.mem_neighborFinset]
      exact hvw
    obtain ⟨i, hi⟩ := (hS w).mp h₃
    refine ⟨i, (hadj i).mpr hi, fun j hj => ?_⟩
    by_contra hne
    exact hd j i hne v w ((hadj j).mp hj) hi
  · intro i v
    rw [← card_cycAdj_nbrs (hT i).1 (hT i).2 h3 (hG i) v, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    rw [SimpleGraph.mem_neighborFinset, hadj, mem_filter]
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  · intro i
    have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
    have hc := cycChain_cycAdj (T i)
    have hall := (hT i).2
    have hnd := (hT i).1
    obtain ⟨x, L, hTi⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (hall v₀))
    refine ⟨T i, x, hnd, hall, by rw [hTi]; rfl, ?_⟩
    have h : T i ++ [x] = T i ++ (T i).take 1 := by rw [hTi]; rfl
    rw [h]
    exact List.IsChain.imp (fun u v h => (hadj i).mpr h) hc

end CKLOT
