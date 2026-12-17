/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipGrobDir
public import CKLOTMain.Bipartite.BipRobGraph

@[expose] public section

/-!
# The robustly decomposable graph, undirected part (memoir §4.7, Steps 4 and 8)

From a `DirRob` we form the graph `G^rob` of the reserves, the real arcs of the special factors and
the balanced exceptional systems, compute its degrees, and show that together with every regular
bipartite graph on `A ∪ B` it contains the required number of edge-disjoint Hamilton cycles.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.InducedDigraphSampling
  OverfullWork.DirectedSpanningConfiguration
open scoped Classical

attribute [-instance] Subtype.instDecidableEq

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {K L : ℕ} [NeZero K]

theorem IsKMPartition.isPart4 {m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) :
    IsPart4 (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ := by
  have hA (v) (h : v ∈ clusterUnion Acl) : v ∉ A₀ ∪ B₀ := by
    obtain ⟨i, hi⟩ := mem_clusterUnion.mp h
    exact disjoint_left.mp (hP.disj_A_exc i) hi
  have hB (v) (h : v ∈ clusterUnion Bcl) : v ∉ A₀ ∪ B₀ := by
    obtain ⟨i, hi⟩ := mem_clusterUnion.mp h
    exact disjoint_left.mp (hP.disj_B_exc i) hi
  have hAB (v) (h : v ∈ clusterUnion Acl) : v ∉ clusterUnion Bcl := by
    intro h'
    obtain ⟨i, hi⟩ := mem_clusterUnion.mp h
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp h'
    exact disjoint_left.mp (hP.disj_AB i j) hi hj
  refine ⟨disjoint_left.mpr fun v h h' => hA v h (mem_union_left _ h'),
    disjoint_left.mpr fun v h h' => hB v h (mem_union_right _ h'), ?_⟩
  ext v
  have h₁ := hA v
  have h₂ := hB v
  have h₃ := hAB v
  have h₄ : v ∈ A₀ → v ∉ B₀ := fun h => disjoint_left.mp hP.disj_exc h
  have h₅ : v ∈ A₀ ∨ v ∈ B₀ ∨ v ∈ clusterUnion Acl ∨ v ∈ clusterUnion Bcl := by
    rcases hP.cover v with h | h | ⟨i, h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (mem_clusterUnion.mpr ⟨i, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (mem_clusterUnion.mpr ⟨i, h⟩)))
  simp only [mem_compl, mem_union, not_or] at *
  tauto

/-- The cells of `cellB` partition the clustered vertices evenly. -/
theorem cellB_facts {m k : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {Asub Bsub : Fin K → Fin L → Finset V}
    (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (hk : k = 2 * K) :
    (∀ i, #(cellB (clusterUnion Acl ∪ clusterUnion Bcl) Asub Bsub k i) = m / L) ∧
      (∀ i j, i ≠ j → Disjoint (cellB (clusterUnion Acl ∪ clusterUnion Bcl) Asub Bsub k i)
        (cellB (clusterUnion Acl ∪ clusterUnion Bcl) Asub Bsub k j)) ∧
      ∀ x, ∃ i, x ∈ cellB (clusterUnion Acl ∪ clusterUnion Bcl) Asub Bsub k i := by
  obtain ⟨c, hc⟩ := exists_position hP.part hk
  replace hc (v x) : c v = x ↔ v.val ∈ ccl Acl Bcl x.val := hc v x
  have hlab (h : Fin L) (x : Fin k) (v : ↥(clusterUnion Acl ∪ clusterUnion Bcl))
      (hv : v.val ∈ csub Asub Bsub h x.val) : c v = x := (hc v x).mpr (csub_sub_ccl hP _ _ hv)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h, x⟩
    exact (card_subtype_of_sub ((csub_sub_ccl hP h x.val).trans (ccl_sub _))).trans
      (card_csub hP _ _)
  · rintro ⟨h, x⟩ ⟨h', y⟩ hne
    rw [disjoint_left]
    intro v hv hv'
    have hv₁ : v.val ∈ csub Asub Bsub h x.val := mem_subtype.mp hv
    have hv₂ : v.val ∈ csub Asub Bsub h' y.val := mem_subtype.mp hv'
    have hxy : x = y := (hlab h x v hv₁).symm.trans (hlab h' y v hv₂)
    subst hxy
    by_cases he : h = h'
    · exact hne (by rw [he])
    · exact disjoint_left.mp (csub_disj hP _ _ _ he) hv₁ hv₂
  · intro v
    have hv : v.val ∈ ccl Acl Bcl (c v).val := (hc v (c v)).mp rfl
    rw [ccl_eq_biUnion hP] at hv
    obtain ⟨h, -, hh⟩ := mem_biUnion.mp hv
    exact ⟨(h, c v), mem_subtype.mpr hh⟩

theorem intervalVerts_sub {m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {Asub Bsub : Fin K → Fin L → Finset V}
    (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (h : Fin L) (s len : ℕ) :
    intervalVerts Asub Bsub h s len ⊆ clusterUnion Acl ∪ clusterUnion Bcl := by
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · obtain ⟨t, -, hv⟩ := mem_biUnion.mp hv
    exact mem_union_left _ (mem_clusterUnion.mpr ⟨_, hP.subA _ _ hv⟩)
  · obtain ⟨t, -, hv⟩ := mem_biUnion.mp hv
    exact mem_union_right _ (mem_clusterUnion.mpr ⟨_, hP.subB _ _ hv⟩)

section BF

variable {Gd : Digraph V} {Gu : SimpleGraph V} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
  {Asub Bsub : Fin K → Fin L → Finset V} {ε₀ : ℝ} {m q f n : ℕ} {hn : 0 < n}
  {J : Fin q → Fin f → Fin L → Finset (List V)}
  {X : Fam (subD (clusterUnion Acl ∪ clusterUnion Bcl) Gd.Adj)
    (cellB (clusterUnion Acl ∪ clusterUnion Bcl) Asub Bsub (f * n)) hn q}
  {Lab : Fin q → Fin f → Fin L → List (JSkel V)} {U : Fin q → Fin f → Fin L → List V}
  {S : Fin q → Fin f → Fin L → List (Seg V)} {Ps : Fin q → Fin f → Fin L → Finset (List V)}

theorem BESFam.a0b0 (hJ : BESFam Gu A₀ B₀ Acl Bcl Asub Bsub ε₀ q f J) (j i h) :
    IsA0B0Sys (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (J j i h) := by
  obtain ⟨I, hI⟩ := hJ.bes
  exact isA0B0Sys_of_bes (hJ.sys j i h) (hI j i h).1
    (fun i _ hv => mem_clusterUnion.mpr ⟨i, hv⟩) (fun i _ hv => mem_clusterUnion.mpr ⟨i, hv⟩)

/-- Every Hamilton cycle through a special path system can be rerouted through its `J`. -/
theorem BFData.cycle (h : BFData (Gd := Gd) (clusterUnion Acl ∪ clusterUnion Bcl) A₀ B₀ Acl Bcl
      Asub Bsub ε₀ m q f n hn J X Lab U S Ps)
    (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub)
    (hJ : BESFam Gu A₀ B₀ Acl Bcl Asub Bsub ε₀ q f J) (j i s)
    (τ : Equiv.Perm ↥(clusterUnion Acl ∪ clusterUnion Bcl)) (hτ : ∀ x y, τ.SameCycle x y)
    (hfol : ∀ x y, (X j (s, i)).cons x y → τ x = y) :
    ∃ C : List V, C.Nodup ∧ (∀ v, v ∈ C) ∧
      CycChain (fun u v => (∃ x y, (x.val = u ∧ y.val = v ∨ x.val = v ∧ y.val = u) ∧ τ x = y ∧
        (x, y) ∉ (X j (s, i)).Fict) ∨ psAdj (J j i s) u v) C := by
  have hB := h.beps j i s
  obtain ⟨C, c₁, c₂, c₃, -⟩ := exists_undirected_cycle rfl hP.part.isPart4 hB (hJ.sys j i s) τ hτ
    (fun x y hxy => hfol x y ((h.cons j i s x y).mpr hxy))
    (fun p hp v hv => intervalVerts_sub hP s _ _ ((hB.sps.verts v).mp ⟨p, hp, hv⟩))
  refine ⟨C, c₁, c₂, List.IsChain.imp (fun u v huv => ?_) c₃⟩
  refine huv.imp ?_ id
  rintro ⟨x, y, hxy, h₁, h₂⟩
  exact ⟨x, y, hxy, h₁, fun hf => h₂ (List.mem_toFinset.mp ((h.fict j i s x y).mp hf))⟩

/-- A `J` and its fictive matching have the same degree at a clustered vertex. -/
theorem BFData.degree_fict (h : BFData (Gd := Gd) (clusterUnion Acl ∪ clusterUnion Bcl) A₀ B₀ Acl
      Bcl Asub Bsub ε₀ m q f n hn J X Lab U S Ps)
    (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub)
    (hJ : BESFam Gu A₀ B₀ Acl Bcl Asub Bsub ε₀ q f J) (j i s)
    (v : ↥(clusterUnion Acl ∪ clusterUnion Bcl)) :
    (psGraph (J j i s)).degree v.val =
      #((X j (s, i)).Fict.filter fun e => v = e.1 ∨ v = e.2) := by
  have hB := h.beps j i s
  have hv : v.val ∉ A₀ ∪ B₀ := by
    rcases mem_union.mp v.prop with hv | hv
    · obtain ⟨i, hi⟩ := mem_clusterUnion.mp hv
      exact disjoint_left.mp (hP.part.disj_A_exc i) hi
    · obtain ⟨i, hi⟩ := mem_clusterUnion.mp hv
      exact disjoint_left.mp (hP.part.disj_B_exc i) hi
  rw [degree_psGraph_eq_fict (hJ.sys j i s) (hJ.a0b0 j i s) hB.label
    (fun e he e' he' hne => hB.sps.fict_match e (List.mem_toFinset.mpr he) e'
      (List.mem_toFinset.mpr he') hne) hv]
  symm
  apply card_bij (fun e _ => (e.1.val, e.2.val))
  · rintro ⟨x, y⟩ he
    obtain ⟨h₁, h₂⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(h.fict j i s x y).mp h₁, h₂.imp (congrArg _) (congrArg _)⟩
  · rintro ⟨x, y⟩ - ⟨x', y'⟩ - he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  · rintro ⟨a, b⟩ he
    obtain ⟨h₁, h₂⟩ := mem_filter.mp he
    obtain ⟨ha, hb, -⟩ := hB.label.jstar_mem (List.mem_toFinset.mp h₁)
    refine ⟨(⟨a, mem_union_left _ ha⟩, ⟨b, mem_union_right _ hb⟩), mem_filter.mpr
      ⟨(h.fict j i s _ _).mpr h₁, ?_⟩, rfl⟩
    exact h₂.imp Subtype.ext Subtype.ext

/-- Exceptional systems have no edges between the two sides inside `A ∪ B`. -/
theorem BESFam.no_cross (hJ : BESFam Gu A₀ B₀ Acl Bcl Asub Bsub ε₀ q f J)
    (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) (j i s) {u v : V} (h : psAdj (J j i s) u v)
    (huv : (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Bcl) ∨
      (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Acl)) : False := by
  obtain ⟨I, hI⟩ := hJ.bes
  have hu : u ∈ clusterUnion Acl ∪ clusterUnion Bcl := by
    rcases huv with h | h
    · exact mem_union_left _ h.1
    · exact mem_union_right _ h.1
  have hv : v ∈ clusterUnion Acl ∪ clusterUnion Bcl := by
    rcases huv with h | h
    · exact mem_union_right _ h.2
    · exact mem_union_left _ h.2
  have hAB {w : V} {x y : Fin K} (h₁ : w ∈ Acl x) (h₂ : w ∈ Bcl y) : False :=
    disjoint_left.mp (hP.disj_AB x y) h₁ h₂
  rcases (hI j i s).1.edgesAB u v h hu hv with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases huv with ⟨c, d⟩ | ⟨c, d⟩ <;>
    obtain ⟨x, hx⟩ := mem_clusterUnion.mp c <;> obtain ⟨y, hy⟩ := mem_clusterUnion.mp d <;>
    first
      | exact hAB a hx
      | exact hAB b hy
      | exact hAB hx a
      | exact hAB hy b

/-- The total degree of a family at a clustered vertex. -/
theorem fam_total_degree {α J : Type*} [Fintype α] [Fintype J] {Gd : Digraph α} {f q r s : ℕ}
    {C : J × Fin (f * q) → Finset α} {hq : 0 < q} (hf : 2 ≤ f) (hs : ∀ i, #(C i) = s)
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (hc : ∀ x, ∃ i, x ∈ C i) (X : Fam Gd C hq r) (v : α) :
    ∑ i : Fin r × (J × Fin f), (inDegree (⟨(X i.1 i.2).cons⟩ : Digraph α) v +
      outDegree (⟨(X i.1 i.2).cons⟩ : Digraph α) v) = 2 * r := by
  rw [Fintype.sum_prod_type]
  have h (a : Fin r) : ∑ j, (inDegree (⟨(X a j).cons⟩ : Digraph α) v +
      outDegree (⟨(X a j).cons⟩ : Digraph α) v) = 2 := by
    obtain ⟨h₁, h₂⟩ := fam_round_degree hf hs hd hc (X a)
    have h₃ := h₂ v
    rw [inDegree_iSup_of_disjoint _ h₁, outDegree_iSup_of_disjoint _ h₁] at h₃
    rw [sum_add_distrib]
    exact congrArg₂ (· + ·) h₃.1 h₃.2
  rw [sum_congr rfl (fun a _ => h a)]
  simp [mul_comm]

end BF

end CKLOT
