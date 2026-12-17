/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipUndirect
public import CKLOTMain.Bipartite.BipStarDeg
public import CKLOTMain.Bipartite.BipFamDeg
public import OverfullWork.ChenShanFixedParityAbsorber

@[expose] public section

/-!
# The graph of reserves and balanced exceptional systems, and its degrees ((4.4.1))

`robG U cns Fi JJ`: the undirected graph of the reserve arcs `U`, the real arcs of the special path
systems and the edges of the balanced exceptional systems `JJ i`.

* `robG_degree_mem`: degree of a clustered vertex: the degree in `U` plus `2` for every special
  factor (a system and its `J` have the same degree at such a vertex, real or fictive).
* `robG_degree_exc`: an exceptional vertex has degree `2 |I|`.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedSpanningConfiguration
  OverfullWork.InducedDigraphSampling
open scoped Classical

attribute [-instance] Subtype.instDecidableEq

variable {V I : Type*} [Fintype V] [Fintype I] {B : Finset V}

/-- The undirected graph of `U`, the real arcs and the systems `JJ i`. -/
def robG (U : Digraph ↥B) (cns : I → ↥B → ↥B → Prop) (Fi : I → Finset (↥B × ↥B))
    (JJ : I → Finset (List V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (symAdj (U ⊔ realAll cns Fi) u v ∨ ∃ i, psAdj (JJ i) u v)
  symm := ⟨fun u v h => ⟨h.1.symm, h.2.imp symAdj.symm fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

variable {U : Digraph ↥B} {cns : I → ↥B → ↥B → Prop} {Fi : I → Finset (↥B × ↥B)}
  {JJ : I → Finset (List V)}

theorem robG_adj {u v : V} : (robG U cns Fi JJ).Adj u v ↔
    u ≠ v ∧ (symAdj (U ⊔ realAll cns Fi) u v ∨ ∃ i, psAdj (JJ i) u v) := Iff.rfl

/-- The neighbours contributed by the systems `JJ i`. -/
theorem card_J_nbrs (hnd : ∀ i, ∀ p ∈ JJ i, p.Nodup)
    (hJJ : ∀ i j, i ≠ j → ∀ u v, psAdj (JJ i) u v → ¬ psAdj (JJ j) u v) (v : V) :
    #(univ.filter fun w => ∃ i, psAdj (JJ i) v w) = ∑ i, (psGraph (JJ i)).degree v := by
  have h : (univ.filter fun w => ∃ i, psAdj (JJ i) v w) =
      univ.biUnion fun i => univ.filter fun w => psAdj (JJ i) v w := by
    ext w
    simp
  rw [h, card_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset, psGraph_adj]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    obtain ⟨p, hp, h | h⟩ := h
    · exact ne_of_pair_infix (hnd i p hp) h
    · exact (ne_of_pair_infix (hnd i p hp) h).symm
  · intro i _ j _ hij
    change Disjoint _ _
    rw [disjoint_left]
    intro w hi hj
    exact hJJ i j hij v w (mem_filter.mp hi).2 (mem_filter.mp hj).2

/-- The neighbours of a clustered vertex along the arcs of an oriented digraph. -/
theorem card_sym_nbrs (D : Digraph ↥B) (h2 : ∀ x y, D.Adj x y → ¬ D.Adj y x) (v : ↥B) :
    #(univ.filter fun w => symAdj D v.val w) = inDegree D v + outDegree D v := by
  have h : (univ.filter fun w => symAdj D v.val w) =
      ((univ.filter fun x => D.Adj x v).map (Function.Embedding.subtype _)) ∪
        ((univ.filter fun x => D.Adj v x).map (Function.Embedding.subtype _)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_map]
    constructor
    · rintro ⟨x, y, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩, h⟩
      · exact Or.inr ⟨y, (Subtype.ext h₁ : x = v) ▸ h, h₂⟩
      · exact Or.inl ⟨x, (Subtype.ext h₂ : y = v) ▸ h, h₁⟩
    · rintro (⟨x, h, rfl⟩ | ⟨x, h, rfl⟩)
      · exact ⟨x, v, Or.inr ⟨rfl, rfl⟩, h⟩
      · exact ⟨v, x, Or.inl ⟨rfl, rfl⟩, h⟩
  rw [h, card_union_of_disjoint, card_map, card_map]
  · rfl
  · rw [disjoint_left]
    intro w h₁ h₂
    obtain ⟨x, hx, rfl⟩ := mem_map.mp h₁
    obtain ⟨y, hy, he⟩ := mem_map.mp h₂
    have : y = x := Subtype.ext he
    subst this
    exact h2 _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2

/-- In- and outdegree of a system split into real arcs and fictive pairs. -/
theorem cons_degree_split (C : ↥B → ↥B → Prop) (F : Finset (↥B × ↥B)) (hF : ∀ e ∈ F, C e.1 e.2)
    (hne : ∀ x y, C x y → x ≠ y) (v : ↥B) :
    inDegree (⟨C⟩ : Digraph ↥B) v + outDegree (⟨C⟩ : Digraph ↥B) v =
      (inDegree (⟨fun x y => C x y ∧ (x, y) ∉ F⟩ : Digraph ↥B) v +
        outDegree (⟨fun x y => C x y ∧ (x, y) ∉ F⟩ : Digraph ↥B) v) +
      #(F.filter fun e => v = e.1 ∨ v = e.2) := by
  have h₁ : inDegree (⟨C⟩ : Digraph ↥B) v =
      inDegree (⟨fun x y => C x y ∧ (x, y) ∉ F⟩ : Digraph ↥B) v + #(F.filter fun e => v = e.2) := by
    have h : #(univ.filter fun x => C x v) = #(univ.filter fun x => C x v ∧ (x, v) ∉ F) +
        #(univ.filter fun x => C x v ∧ (x, v) ∈ F) := by
      rw [← card_filter_add_card_filter_not (s := univ.filter fun x => C x v)
        (p := fun x => (x, v) ∉ F), filter_filter, filter_filter]
      simp only [not_not]
    have h' : #(univ.filter fun x => C x v ∧ (x, v) ∈ F) = #(F.filter fun e => v = e.2) := by
      apply card_bij (fun x _ => (x, v))
      · intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).2.2, rfl⟩
      · intro x _ y _ h
        exact congrArg Prod.fst h
      · rintro ⟨a, b⟩ he
        obtain ⟨he, hb⟩ := mem_filter.mp he
        change v = b at hb
        subst hb
        exact ⟨a, mem_filter.mpr ⟨mem_univ _, hF _ he, he⟩, rfl⟩
    rw [← h']
    unfold inDegree inNeighbours
    convert h
  have h₂ : outDegree (⟨C⟩ : Digraph ↥B) v =
      outDegree (⟨fun x y => C x y ∧ (x, y) ∉ F⟩ : Digraph ↥B) v + #(F.filter fun e => v = e.1) := by
    have h : #(univ.filter fun x => C v x) = #(univ.filter fun x => C v x ∧ (v, x) ∉ F) +
        #(univ.filter fun x => C v x ∧ (v, x) ∈ F) := by
      rw [← card_filter_add_card_filter_not (s := univ.filter fun x => C v x)
        (p := fun x => (v, x) ∉ F), filter_filter, filter_filter]
      simp only [not_not]
    have h' : #(univ.filter fun x => C v x ∧ (v, x) ∈ F) = #(F.filter fun e => v = e.1) := by
      apply card_bij (fun x _ => (v, x))
      · intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).2.2, rfl⟩
      · intro x _ y _ h
        exact congrArg Prod.snd h
      · rintro ⟨a, b⟩ he
        obtain ⟨he, hb⟩ := mem_filter.mp he
        change v = a at hb
        subst hb
        exact ⟨b, mem_filter.mpr ⟨mem_univ _, hF _ he, he⟩, rfl⟩
    rw [← h']
    unfold outDegree
    convert h
  have h₃ : #(F.filter fun e => v = e.1 ∨ v = e.2) =
      #(F.filter fun e => v = e.1) + #(F.filter fun e => v = e.2) := by
    rw [filter_or, card_union_of_disjoint]
    rw [disjoint_left]
    intro e h h'
    obtain ⟨he, h₁⟩ := mem_filter.mp h
    exact hne _ _ (hF e he) (h₁.symm.trans (mem_filter.mp h').2)
  omega

/-- The degree of a clustered vertex. `s` is the total degree of the systems, fictive pairs
included. -/
theorem robG_degree_mem (h2 : ∀ x y, (U ⊔ realAll cns Fi).Adj x y → ¬ (U ⊔ realAll cns Fi).Adj y x)
    (hUr : Disjoint U (realAll cns Fi))
    (hrr : Pairwise fun i j => Disjoint (⟨fun x y => cns i x y ∧ (x, y) ∉ Fi i⟩ : Digraph ↥B)
      ⟨fun x y => cns j x y ∧ (x, y) ∉ Fi j⟩)
    (hF : ∀ i, ∀ e ∈ Fi i, cns i e.1 e.2) (hne : ∀ i x y, cns i x y → x ≠ y)
    (hnd : ∀ i, ∀ p ∈ JJ i, p.Nodup)
    (hJ : ∀ i u v, psAdj (JJ i) u v → ¬ symAdj (U ⊔ realAll cns Fi) u v)
    (hJJ : ∀ i j, i ≠ j → ∀ u v, psAdj (JJ i) u v → ¬ psAdj (JJ j) u v) (v : ↥B)
    (hdeg : ∀ i, (psGraph (JJ i)).degree v.val = #((Fi i).filter fun e => v = e.1 ∨ v = e.2)) :
    (robG U cns Fi JJ).degree v.val = inDegree U v + outDegree U v +
      ∑ i, (inDegree (⟨cns i⟩ : Digraph ↥B) v + outDegree (⟨cns i⟩ : Digraph ↥B) v) := by
  have hset : (robG U cns Fi JJ).neighborFinset v.val =
      (univ.filter fun w => symAdj (U ⊔ realAll cns Fi) v.val w) ∪
        univ.filter fun w => ∃ i, psAdj (JJ i) v.val w := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, robG_adj]
    simp only [mem_union, mem_filter, mem_univ, true_and]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨x, y, hxy, h⟩ | ⟨i, p, hp, h | h⟩
    · intro he
      have hx : x = y := by
        rcases hxy with ⟨a, b⟩ | ⟨a, b⟩
        · exact Subtype.ext (a.trans (he.trans b.symm))
        · exact Subtype.ext (a.trans (he.symm.trans b.symm))
      subst hx
      exact h2 _ _ h h
    · exact ne_of_pair_infix (hnd i p hp) h
    · exact (ne_of_pair_infix (hnd i p hp) h).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, card_union_of_disjoint, card_sym_nbrs _ h2,
    card_J_nbrs hnd hJJ]
  · obtain ⟨ho, hi⟩ := degrees_sup_of_disjoint U (realAll cns Fi) (disjoint_iff_inf_le.mp hUr) v
    have hR : realAll cns Fi = ⨆ i, (⟨fun x y => cns i x y ∧ (x, y) ∉ Fi i⟩ : Digraph ↥B) := by
      ext x y
      rw [Digraph.iSup_adj]
      exact Iff.rfl
    rw [ho, hi, hR, inDegree_iSup_of_disjoint _ hrr, outDegree_iSup_of_disjoint _ hrr,
      sum_congr rfl (fun i _ => hdeg i),
      sum_congr rfl (fun i _ => cons_degree_split (cns i) (Fi i) (hF i) (hne i) v)]
    simp only [sum_add_distrib]
    ring
  · rw [disjoint_left]
    intro w h h'
    obtain ⟨i, hi⟩ := (mem_filter.mp h').2
    exact hJ i _ _ hi (mem_filter.mp h).2

/-- The degree of an exceptional vertex. -/
theorem robG_degree_exc (hnd : ∀ i, ∀ p ∈ JJ i, p.Nodup)
    (hJJ : ∀ i j, i ≠ j → ∀ u v, psAdj (JJ i) u v → ¬ psAdj (JJ j) u v) {v : V} (hv : v ∉ B)
    (hdeg : ∀ i, (psGraph (JJ i)).degree v = 2) :
    (robG U cns Fi JJ).degree v = 2 * Fintype.card I := by
  have hset : (robG U cns Fi JJ).neighborFinset v = univ.filter fun w => ∃ i, psAdj (JJ i) v w := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, robG_adj]
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, ⟨x, y, ⟨h₁, -⟩ | ⟨-, h₁⟩, -⟩ | h⟩
      · exact (hv (h₁ ▸ x.prop)).elim
      · exact (hv (h₁ ▸ y.prop)).elim
      · exact h
    · rintro ⟨i, hi⟩
      refine ⟨?_, Or.inr ⟨i, hi⟩⟩
      obtain ⟨p, hp, h | h⟩ := hi
      · exact ne_of_pair_infix (hnd i p hp) h
      · exact (ne_of_pair_infix (hnd i p hp) h).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, card_J_nbrs hnd hJJ,
    sum_congr rfl (fun i _ => hdeg i)]
  simp [mul_comm]

end CKLOT
