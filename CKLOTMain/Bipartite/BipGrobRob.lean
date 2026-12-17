/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipGrobUnd

@[expose] public section

/-!
# The robustly decomposable graph (memoir §4.7, Steps 4 and 8)

`IsGrob G₂ A B N r JJ Rob`: the graph `Rob` consists of edges of `G₂` and of the systems `JJ`, has
degrees `2N - 2r` on `A ∪ B` and `2N` on the exceptional set, and for every `2r`-regular bipartite
graph `H` on `A ∪ B` disjoint from `Rob` there are `N` edge-disjoint Hamilton cycles in `H ∪ Rob`.
`DirRob.isGrob` produces it from the directed data.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.InducedDigraphSampling
  OverfullWork.DirectedSpanningConfiguration
open scoped Classical

attribute [-instance] Subtype.instDecidableEq

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {K : ℕ} [NeZero K]

/-- The robustly decomposable graph. -/
structure IsGrob {I : Type*} (G₂ : V → V → Prop) (A B : Finset V) (N r : ℕ)
    (JJ : I → Finset (List V)) (Rob : SimpleGraph V) : Prop where
  edges : ∀ u v, Rob.Adj u v → G₂ u v ∨ ∃ i, psAdj (JJ i) u v
  deg : ∀ v ∈ A ∪ B, Rob.degree v + 2 * r = 2 * N
  degV : ∀ v ∉ A ∪ B, Rob.degree v = 2 * N
  dec : ∀ H : SimpleGraph V, (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
    (∀ v ∈ A ∪ B, H.degree v = 2 * r) → (∀ u v, H.Adj u v → ¬ Rob.Adj u v) →
    ∃ C : Fin N → List V, (∀ i, (C i).Nodup ∧ ∀ v, v ∈ C i) ∧
      (∀ i u v, CycAdj (C i) u v → H.Adj u v ∨ Rob.Adj u v) ∧
      ∀ i j, i ≠ j → ∀ u v, CycAdj (C i) u v → ¬ CycAdj (C j) u v

/-- The fine and the coarse systems together. -/
def allJ {f r₃ sC : ℕ} (JF : Fin r₃ → Fin f → Fin f → Finset (List V))
    (JC : Fin sC → Fin 7 → Fin 1 → Finset (List V)) :
    (Fin r₃ × (Fin f × Fin f)) ⊕ (Fin sC × (Fin 1 × Fin 7)) → Finset (List V) := fun i =>
  match i with
  | .inl i => JF i.1 i.2.2 i.2.1
  | .inr i => JC i.1 i.2.2 i.2.1

/-- The restriction of a bipartite graph to the clustered vertices keeps the degrees. -/
theorem degree_comap_val {B : Finset V} (H : SimpleGraph V) (hH : ∀ u v, H.Adj u v → v ∈ B)
    (v : ↥B) : (H.comap (Subtype.val : ↥B → V)).degree v = H.degree v.val := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_bij (fun x _ => x.val)
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  · intro x _ y _ h
    exact Subtype.ext h
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    refine ⟨⟨x, hH _ _ hx⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hx

theorem DirRob.isGrob {Gd : Digraph V} {Gu : SimpleGraph V} {f m n q r₃ sC rca r : ℕ}
    {ε₀ δ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {Asub Bsub : Fin K → Fin f → Finset V} {hn : 0 < n} {hq : 0 < q}
    {JF : Fin r₃ → Fin f → Fin f → Finset (List V)} {JC : Fin sC → Fin 7 → Fin 1 → Finset (List V)}
    (X : DirRob Gd A₀ B₀ Acl Bcl Asub Bsub ε₀ m n q r₃ sC rca r hn hq JF JC)
    (hS : IsBiSchemeDirW Gd K f m ε₀ δ A₀ B₀ Acl Bcl Asub Bsub) (hf2 : 2 ≤ f)
    (hk : f * n = 2 * K) (hk7 : 7 * q = 2 * K)
    (hJF : BESFam Gu A₀ B₀ Acl Bcl Asub Bsub ε₀ r₃ f JF)
    (hJC : BESFam Gu A₀ B₀ Acl Bcl (fun i (_ : Fin 1) => Acl i) (fun i _ => Bcl i) ε₀ sC 7 JC)
    (hJJ : ∀ i j, i ≠ j → ∀ u v, psAdj (allJ JF JC i) u v → ¬ psAdj (allJ JF JC j) u v)
    (hco : sC + (f * f - 1) * r₃ = rca + r) :
    ∃ Rob, IsGrob (fun u v => Gd.Adj u v ∨ Gd.Adj v u) (clusterUnion Acl) (clusterUnion Bcl)
      (f * f * r₃ + 7 * sC) r (allJ JF JC) Rob := by
  have hP := hS.part
  have hP1 := hS.one.part
  let B := clusterUnion Acl ∪ clusterUnion Bcl
  let cns := allCons X.Xf X.Xc
  let Fi := allFict X.Xf X.Xc
  let JJ := allJ JF JC
  let W := X.CA ⊔ X.Pa
  -- all arcs are arcs of `Gd`
  have hreal (i x y) (h : cns i x y ∧ (x, y) ∉ Fi i) : Gd.Adj x.val y.val := by
    rcases i with i | i
    · exact (X.Xf i.1 i.2).realD_le h
    · exact X.le' ((X.Xc i.1 i.2).realD_le h)
  have harcs (x y) (h : (W ⊔ realAll cns Fi).Adj x y) : Gd.Adj x.val y.val := by
    rcases h with (h | h) | ⟨i, h⟩
    · exact X.leCA h
    · exact X.lePa h
    · exact hreal i x y h
  have hnd (i) : ∀ p ∈ JJ i, p.Nodup := by
    rcases i with i | i
    · exact (hJF.sys i.1 i.2.2 i.2.1).nodup
    · exact (hJC.sys i.1 i.2.2 i.2.1).nodup
  have hcross (i u v) (h : psAdj (JJ i) u v) (huv : (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Bcl) ∨
      (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Acl)) : False := by
    rcases i with i | i
    · exact hJF.no_cross hP.part _ _ _ h huv
    · exact hJC.no_cross hP.part _ _ _ h huv
  have hrr : Pairwise fun i j => Disjoint (⟨fun x y => cns i x y ∧ (x, y) ∉ Fi i⟩ : Digraph ↥B)
      ⟨fun x y => cns j x y ∧ (x, y) ∉ Fi j⟩ := by
    rintro (⟨a, i⟩ | ⟨a, i⟩) (⟨b, j⟩ | ⟨b, j⟩) hne
    · exact X.fine.disj a b i j (fun h => hne (congrArg Sum.inl h))
    · exact X.disjfc a b i j
    · exact (X.disjfc b a j i).symm
    · exact X.coarse.disj a b i j (fun h => hne (congrArg Sum.inr h))
  have hWr : Disjoint W (realAll cns Fi) := by
    rw [disjoint_iff_inf_le]
    rintro x y ⟨h | h, (i | i), h'⟩
    · exact dg_false (X.disjAf i.1 i.2) h h'
    · exact dg_false (X.disjAc i.1 i.2) h h'
    · exact dg_false (X.disjPf i.1 i.2) h h'
    · exact dg_false (X.disjPc i.1 i.2) h h'
  have hJsym (i u v) (h : psAdj (JJ i) u v) : ¬ symAdj (W ⊔ realAll cns Fi) u v := by
    rintro ⟨x, y, hxy, h'⟩
    have hb := hS.bip _ _ (harcs x y h')
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcross i _ _ h hb
    · exact hcross i _ _ h.symm hb
  have hcard : Fintype.card ((Fin r₃ × (Fin f × Fin f)) ⊕ (Fin sC × (Fin 1 × Fin 7))) =
      f * f * r₃ + 7 * sC := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  refine ⟨robG W cns Fi JJ, ?_, ?_, ?_, ?_⟩
  · rintro u v ⟨-, ⟨x, y, hxy, h⟩ | h⟩
    · left
      have := harcs x y h
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl this
      · exact Or.inr this
    · exact Or.inr h
  · intro v hv
    obtain ⟨F₁, F₂, F₃⟩ := cellB_facts hP hk
    obtain ⟨C₁, C₂, C₃⟩ := cellB_facts hP1 hk7
    have h₁ := robG_degree_mem (U := W) (cns := cns) (Fi := Fi) (JJ := JJ)
      (fun x y h h' => hS.oriented _ _ (harcs x y h) (harcs y x h')) hWr hrr
      (fun i e he => by
        rcases i with i | i
        · exact (X.Xf i.1 i.2).fict_in e he
        · exact (X.Xc i.1 i.2).fict_in e he)
      (fun i x y h => by
        rcases i with i | i
        · exact (X.Xf i.1 i.2).cons_ne h
        · exact (X.Xc i.1 i.2).cons_ne h)
      hnd hJsym hJJ ⟨v, hv⟩
      (fun i => by
        rcases i with i | i
        · exact X.fine.degree_fict hP hJF i.1 i.2.2 i.2.1 ⟨v, hv⟩
        · exact X.coarse.degree_fict hP1 hJC i.1 i.2.2 i.2.1 ⟨v, hv⟩)
    have h₂ : ∑ i, (inDegree (⟨cns i⟩ : Digraph ↥B) ⟨v, hv⟩ +
        outDegree (⟨cns i⟩ : Digraph ↥B) ⟨v, hv⟩) = 2 * r₃ + 2 * sC := by
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (fam_total_degree hf2 F₁ F₂ F₃ X.Xf ⟨v, hv⟩)
        (fam_total_degree (by norm_num) C₁ C₂ C₃ X.Xc ⟨v, hv⟩)
    obtain ⟨h₃, h₄⟩ := degrees_sup_of_disjoint X.CA X.Pa
      (fun x y h => dg_false X.disj h.2 h.1) ⟨v, hv⟩
    have h₅ := X.degCA ⟨v, hv⟩
    have h₆ := X.degPa ⟨v, hv⟩
    have h₇ : f * f * r₃ = (f * f - 1) * r₃ + r₃ := by
      have : 1 ≤ f * f := Nat.mul_pos (by omega) (by omega)
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le this
      rw [hl, Nat.add_sub_cancel_left]
      ring
    change (robG W cns Fi JJ).degree v = _ at h₁
    rw [h₁, h₂]
    change inDegree (X.CA ⊔ X.Pa) _ + outDegree (X.CA ⊔ X.Pa) _ + _ + _ = _
    rw [h₃, h₄, h₅.1, h₅.2, h₆.1, h₆.2, h₇]
    omega
  · intro v hv
    have hv' : v ∈ A₀ ∪ B₀ := by
      by_contra h
      rcases hP.part.cover v with h' | h' | ⟨i, h' | h'⟩
      · exact h (mem_union_left _ h')
      · exact h (mem_union_right _ h')
      · exact hv (mem_union_left _ (mem_clusterUnion.mpr ⟨i, h'⟩))
      · exact hv (mem_union_right _ (mem_clusterUnion.mpr ⟨i, h'⟩))
    rw [robG_degree_exc (B := B) hnd hJJ hv (fun i => by
      rcases i with i | i
      · exact degree_psGraph_V0 hP.part.isPart4 (hJF.sys i.1 i.2.2 i.2.1) (hJF.a0b0 _ _ _) v hv'
      · exact degree_psGraph_V0 hP.part.isPart4 (hJC.sys i.1 i.2.2 i.2.1) (hJC.a0b0 _ _ _) v hv'),
      hcard]
  · intro H hbip hdeg hdis
    have hHB (u v) (h : H.Adj u v) : v ∈ B := by
      rcases hbip u v h with h | h
      · exact mem_union_right _ h.2
      · exact mem_union_left _ h.2
    obtain ⟨Ho, ⟨o₁, o₂, o₃⟩, o₄⟩ := OverfullWork.DirectedRobustExpansion.exists_balanced_even_regular_orientation
      (H.comap (Subtype.val : ↥B → V)) r (fun v => (degree_comap_val H hHB v).trans (hdeg v v.prop))
    have hnot {x y : ↥B} (h : Ho.Adj x y) : ¬ symAdj (W ⊔ realAll cns Fi) x.val y.val :=
      fun h' => hdis _ _ (o₁ x y h) ⟨fun he => (o₁ x y h).ne (Subtype.ext he), Or.inl h'⟩
    have hnot' {x y : ↥B} (h : Ho.Adj x y) : ¬ (W ⊔ realAll cns Fi).Adj x y :=
      fun h' => hnot h ⟨x, y, Or.inl ⟨rfl, rfl⟩, h'⟩
    have hD := X.rob Ho (fun v => ⟨(o₄ v).2, (o₄ v).1⟩) (fun x y h => hbip _ _ (o₁ x y h))
      (disjoint_iff_inf_le.mpr fun x y h => hnot' h.1 (Or.inl (Or.inl h.2)))
      (disjoint_iff_inf_le.mpr fun x y h => hnot' h.1 (Or.inl (Or.inr h.2)))
      (fun a j => disjoint_iff_inf_le.mpr fun x y h => hnot' h.1 (Or.inr ⟨.inl (a, j), h.2⟩))
      (fun a j => disjoint_iff_inf_le.mpr fun x y h => hnot' h.1 (Or.inr ⟨.inr (a, j), h.2⟩))
    have hsplit {x y : ↥B} (h : ((Ho ⊔ W) ⊔ realAll cns Fi).Adj x y) :
        Ho.Adj x y ∨ (W ⊔ realAll cns Fi).Adj x y := by
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    obtain ⟨C, c₁, c₂, c₃⟩ := undirected_of_decomp (U := Ho ⊔ W) (cns := cns) (Fi := Fi) JJ hD
      (fun i τ t₁ t₂ => by
        rcases i with i | i
        · exact X.fine.cycle hP hJF i.1 i.2.2 i.2.1 τ t₁ t₂
        · exact X.coarse.cycle hP1 hJC i.1 i.2.2 i.2.1 τ t₁ t₂)
      (fun x y h h' => by
        rcases hsplit h with h | h <;> rcases hsplit h' with h' | h'
        · exact o₃ x y ⟨h, h'⟩
        · exact hnot h ⟨y, x, Or.inr ⟨rfl, rfl⟩, h'⟩
        · exact hnot h' ⟨x, y, Or.inr ⟨rfl, rfl⟩, h⟩
        · exact hS.oriented _ _ (harcs x y h) (harcs y x h'))
      (fun i u v h => by
        rintro ⟨x, y, hxy, h'⟩
        rcases hsplit h' with h' | h'
        · have hb := hbip _ _ (o₁ x y h')
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcross i _ _ h hb
          · exact hcross i _ _ h.symm hb
        · exact hJsym i u v h ⟨x, y, hxy, h'⟩)
      hJJ
    let e := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨fun i => C (e i), fun i => c₁ _, fun i u v h => ?_, fun i j hij =>
      c₃ _ _ (fun h => hij (e.injective h))⟩
    rcases c₂ _ u v h with ⟨x, y, hxy, h⟩ | h
    · rcases hsplit h with h | h
      · left
        have := o₁ x y h
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this
        · exact this.symm
      · right
        refine ⟨?_, Or.inl ⟨x, y, hxy, h⟩⟩
        have hne : x.val ≠ y.val := fun he => hS.oriented _ _ (harcs x y h)
          (by have := harcs x y h; rwa [he] at this ⊢)
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm
    · right
      refine ⟨?_, Or.inr ⟨_, h⟩⟩
      obtain ⟨p, hp, h | h⟩ := h
      · exact ne_of_pair_infix (hnd _ p hp) h
      · exact (ne_of_pair_infix (hnd _ p hp) h).symm

end CKLOT
