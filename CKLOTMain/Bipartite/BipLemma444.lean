/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipLemma444Aux

/-!
# Lemma 4.4.4: edge-disjoint balanced exceptional factors

**Lemma 4.4.4** (`lemma_4_4_4`). Let `(G, P, P')` be a `[K, L, m, ε₀, ε]`-bi-scheme, `f ∣ K`,
`f ≥ 2`, and for all `j < q`, `i < f`, `h < L` let `J j i h` be an `(i₁, i₂, i₃, i₄)`-BES of style `h`
whose indices lie in the interior of the `i`-th interval of the canonical interval partition. Then
there are balanced exceptional factors `BF_1, …, BF_q` with parameters `(L, f)` (`IsBF`), `BF_j`
containing the BES `J j · ·`, whose (non-fictive) edges are pairwise disjoint (over all
`(j, i, h)`) and lie in `G`.

Proof as in the memoir: choose the `qfL` balanced exceptional path systems one by one with
`lemma_4_4_3'`, each in `G` minus the edges chosen before. Every vertex lies in at most `3` of the
intervals of one factor (one style, at most three intervals: interior or one of the two shared
end clusters, plus the wrap-around), so at most `3q` arcs at each vertex and in each direction are
deleted, and `IsBiSchemeDirW.of_deletion` keeps a `[K, L, m, ε₀, ε']`-bi-scheme (only
(BSch1')–(BSch3') are needed, so no count of common neighbourhoods).

Explicit numerics (memoir: `ε, Lq/m ≪ ε' ≪ 1`): `6q ≤ (ε' − ε)ε' m/L` and the hypotheses of
`lemma_4_4_3` for `ε'`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {K L : ℕ} [NeZero K]

theorem idx_of_mod {f len i t c : ℕ} (hK : f * len = K) (hlen : 0 < len) (hi : i < f)
    (ht : t ≤ len) (hc : (i * len + t) % K = c) : i = c / len ∨ i = c / len - 1 ∨ i = f - 1 := by
  have hif : i + 1 ≤ f := hi
  have hm1 : (i + 1) * len ≤ f * len := Nat.mul_le_mul_right _ hif
  have h1 : i * len + t ≤ K := by rw [← hK]; nlinarith
  rcases h1.lt_or_eq with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at hc
    subst hc
    have h2 : i ≤ (i * len + t) / len := (Nat.le_div_iff_mul_le hlen).2 (by omega)
    have h3 : (i * len + t) / len ≤ i + 1 := Nat.div_le_of_le_mul (by nlinarith)
    omega
  · right; right
    by_contra hne
    have h4 : i + 2 ≤ f := by omega
    have h5 : (i + 2) * len ≤ f * len := Nat.mul_le_mul_right _ h4
    nlinarith

theorem loc_of_mem_iv {Asub Bsub : Fin K → Fin L → Finset V} {h : Fin L} {s len : ℕ} {u : V}
    (hu : u ∈ intervalVerts Asub Bsub h s len) :
    ∃ t ≤ len, u ∈ Asub (cyc K (s + t)) h ∨ (t < len ∧ u ∈ Bsub (cyc K (s + t)) h) := by
  simp only [intervalVerts, mem_union, mem_biUnion, mem_range] at hu
  rcases hu with ⟨t, ht, hu⟩ | ⟨t, ht, hu⟩
  · exact ⟨t, by omega, Or.inl hu⟩
  · exact ⟨t, ht.le, Or.inr ⟨ht, hu⟩⟩

section Part

variable {m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
  {Asub Bsub : Fin K → Fin L → Finset V}

theorem same_cell (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) {u : V} {c c' : Fin K}
    {h h' : Fin L}
    (hu : u ∈ Asub c h ∨ u ∈ Bsub c h) (hu' : u ∈ Asub c' h' ∨ u ∈ Bsub c' h') :
    c = c' ∧ h = h' := by
  rcases hu with hu | hu <;> rcases hu' with hu' | hu'
  · have hc : c = c' := by
      by_contra hne
      exact disjoint_left.1 (hP.part.disj_A hne) (hP.subA _ _ hu) (hP.subA _ _ hu')
    subst hc
    refine ⟨rfl, ?_⟩
    by_contra hne
    exact disjoint_left.1 (hP.disjA c hne) hu hu'
  · exact absurd (hP.subB _ _ hu') (disjoint_left.1 (hP.part.disj_AB _ _) (hP.subA _ _ hu))
  · exact absurd (hP.subB _ _ hu) (disjoint_left.1 (hP.part.disj_AB _ _) (hP.subA _ _ hu'))
  · have hc : c = c' := by
      by_contra hne
      exact disjoint_left.1 (hP.part.disj_B hne) (hP.subB _ _ hu) (hP.subB _ _ hu')
    subst hc
    refine ⟨rfl, ?_⟩
    by_contra hne
    exact disjoint_left.1 (hP.disjB c hne) hu hu'

/-- Every vertex lies in at most `3q` of the intervals `(j, i, h)`. -/
theorem card_tasks_le (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) {q f len : ℕ}
    (hK : f * len = K) (hlen : 0 < len) (u : V) :
    #((univ : Finset (Fin q × Fin f × Fin L)).filter
      fun x => u ∈ intervalVerts Asub Bsub x.2.2 ((x.2.1 : ℕ) * len) len) ≤ 3 * q := by
  by_cases hex : ∃ x : Fin q × Fin f × Fin L,
      u ∈ intervalVerts Asub Bsub x.2.2 ((x.2.1 : ℕ) * len) len
  swap
  · push_neg at hex
    rw [filter_false_of_mem fun x _ => hex x]
    simp
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨t₀, -, ht₀⟩ := loc_of_mem_iv hx₀
  set c₀ := cyc K ((x₀.2.1 : ℕ) * len + t₀) with hc₀
  have hu₀ : u ∈ Asub c₀ x₀.2.2 ∨ u ∈ Bsub c₀ x₀.2.2 := by
    rcases ht₀ with h | h
    · exact Or.inl h
    · exact Or.inr h.2
  set Tf := (univ : Finset (Fin f)).filter fun i : Fin f => i.val = (c₀ : ℕ) / len ∨
    i.val = (c₀ : ℕ) / len - 1 ∨ i.val = f - 1 with hTf
  have hTf3 : #Tf ≤ 3 := by
    refine (card_le_card_of_injOn (fun i : Fin f => (i : ℕ))
      (t := {(c₀ : ℕ) / len, (c₀ : ℕ) / len - 1, f - 1}) ?_ ?_).trans card_le_three
    · intro i hi
      simp only [hTf, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hi
    · intro a _ b _ hab
      exact Fin.ext hab
  have hsub : (univ : Finset (Fin q × Fin f × Fin L)).filter
      (fun x => u ∈ intervalVerts Asub Bsub x.2.2 ((x.2.1 : ℕ) * len) len) ⊆
      (univ : Finset (Fin q)) ×ˢ (Tf ×ˢ {x₀.2.2}) := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨t, ht, hxt⟩ := loc_of_mem_iv hx.2
    have hu : u ∈ Asub (cyc K ((x.2.1 : ℕ) * len + t)) x.2.2 ∨
        u ∈ Bsub (cyc K ((x.2.1 : ℕ) * len + t)) x.2.2 := by
      rcases hxt with h | h
      · exact Or.inl h
      · exact Or.inr h.2
    obtain ⟨hc, hh⟩ := same_cell hP hu hu₀
    simp only [mem_product, mem_univ, true_and, mem_singleton]
    refine ⟨?_, hh⟩
    rw [hTf, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hval : ((x.2.1 : ℕ) * len + t) % K = (c₀ : ℕ) := by
      rw [← hc]; rfl
    exact idx_of_mod hK hlen x.2.1.isLt ht hval
  refine (card_le_card hsub).trans ?_
  rw [card_product, card_product, card_univ, Fintype.card_fin, card_singleton]
  nlinarith

end Part

theorem length_filter_toList {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (s.toList.filter p).length = #(s.filter p) := by
  rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList s).filter _)]
  congr 1; ext a; simp

/-- **Lemma 4.4.4.** -/
theorem lemma_4_4_4 {G : Digraph V} (Gu : SimpleGraph V) {m q f : ℕ} {ε₀ ε ε' : ℝ}
    {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin L → Finset V}
    (hSch : IsBiSchemeDirW G K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub)
    (hf : 2 ≤ f) (hdvd : f ∣ K)
    (J : Fin q → Fin f → Fin L → Finset (List V))
    (I : Fin q → Fin f → Fin L → Fin K × Fin K × Fin K × Fin K)
    (hJ : ∀ j i h, IsBES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ Acl Bcl (I j i h).1
      (I j i h).2.1 (I j i h).2.2.1 (I j i h).2.2.2 ε₀ (J j i h))
    (hJP : ∀ j i h, IsPathSys Gu.Adj (J j i h))
    (hstyle : ∀ j i h, ∀ p ∈ J j i h, ∀ v ∈ p, v ∈ A₀ ∪ B₀ ∪ Asub (I j i h).1 h ∪
      Asub (I j i h).2.1 h ∪ Bsub (I j i h).2.2.1 h ∪ Bsub (I j i h).2.2.2 h)
    (hint : ∀ j i h, ∀ c ∈ [(I j i h).1, (I j i h).2.1, (I j i h).2.2.1, (I j i h).2.2.2],
      ∃ t, 1 ≤ t ∧ t < K / f ∧ c = cyc K ((i : ℕ) * (K / f) + t))
    (hε : ε ≤ ε') (hε'0 : 0 < ε') (hε' : ε' ≤ 1 / 6) (hm : 0 < m / L)
    (hc : 2 * ((3 * q : ℕ) : ℝ) ≤ (ε' - ε) * ε' * ((m / L : ℕ) : ℝ))
    (hN1 : (2 * ((K / f : ℕ) : ℝ) + 8) * (4 * ε₀ * Fintype.card V + 1) < (1 - ε') * m / (5 * L))
    (hN2 : ε' * ((m : ℝ) / L) + 2 + 4 * ε₀ * Fintype.card V ≤ (1 / 2 - ε') * ((m : ℝ) / L)) :
    ∃ (Lab : Fin q → Fin f → Fin L → List (JSkel V)) (U : Fin q → Fin f → Fin L → List V)
      (S : Fin q → Fin f → Fin L → List (Seg V)) (Ps : Fin q → Fin f → Fin L → Finset (List V)),
      (∀ j, IsBF G.Adj A₀ B₀ Acl Bcl Asub Bsub ε₀ m f (J j) (Lab j) (U j) (S j) (Ps j)) ∧
      (∀ x x' : Fin q × Fin f × Fin L, x ≠ x' →
        Disjoint (realPairs (insert (U x.1 x.2.1 x.2.2 ++ segL (S x.1 x.2.1 x.2.2))
            (Ps x.1 x.2.1 x.2.2)) (jstar (Lab x.1 x.2.1 x.2.2)).toFinset)
          (realPairs (insert (U x'.1 x'.2.1 x'.2.2 ++ segL (S x'.1 x'.2.1 x'.2.2))
            (Ps x'.1 x'.2.1 x'.2.2)) (jstar (Lab x'.1 x'.2.1 x'.2.2)).toFinset)) ∧
      (∀ x : Fin q × Fin f × Fin L, ∀ e ∈ realPairs (insert (U x.1 x.2.1 x.2.2 ++
        segL (S x.1 x.2.1 x.2.2)) (Ps x.1 x.2.1 x.2.2)) (jstar (Lab x.1 x.2.1 x.2.2)).toFinset,
        G.Adj e.1 e.2) := by
  have hP := hSch.part
  have hf0 : 0 < f := by omega
  have hK0 : 0 < K := NeZero.pos K
  set len := K / f with hlendef
  have hK : f * len = K := Nat.mul_div_cancel' hdvd
  have hlen1 : 1 ≤ len := by
    rcases Nat.eq_zero_or_pos len with h0 | h0
    · rw [h0] at hK; omega
    · exact h0
  have hlenK : len < K := Nat.div_lt_self hK0 (by omega)
  let W : Fin q × Fin f × Fin L → Finset V :=
    fun x => intervalVerts Asub Bsub x.2.2 ((x.2.1 : ℕ) * len) len
  let Good : Fin q × Fin f × Fin L → List (JSkel V) × List V × List (Seg V) × Finset (List V) →
      Prop := fun x X => IsBEPS G.Adj A₀ B₀ Acl Bcl Asub Bsub ε₀ x.2.2 ((x.2.1 : ℕ) * len) len
        (m / L) (J x.1 x.2.1 x.2.2) X.1 X.2.1 X.2.2.1 X.2.2.2
  let E : List (JSkel V) × List V × List (Seg V) × Finset (List V) → Finset (V × V) :=
    fun X => realPairs (insert (X.2.1 ++ segL X.2.2.1) X.2.2.2) (jstar X.1).toFinset
  have hbuild : ∀ D : Finset (V × V), (∀ u, #(D.filter fun e => e.1 = u) ≤ 3 * q) →
      (∀ v, #(D.filter fun e => e.2 = v) ≤ 3 * q) → ∀ k, ∃ X, Good k X ∧ Disjoint (E X) D ∧
        (∀ u, #((E X).filter fun e => e.1 = u) ≤ if u ∈ W k then 1 else 0) ∧
        (∀ v, #((E X).filter fun e => e.2 = v) ≤ if v ∈ W k then 1 else 0) := by
    intro D hout hin k
    have hD := isSparseDeletion_delD G hout hin
    have hSch' := hSch.of_deletion hD hε hε'0 (by linarith) hm hc
    obtain ⟨Lab, U, S, Ps, hB⟩ := lemma_4_4_3' hSch' hlen1 hlenK Gu (hJ k.1 k.2.1 k.2.2)
      (hJP k.1 k.2.1 k.2.2) (hstyle k.1 k.2.1 k.2.2) (hint k.1 k.2.1 k.2.2) hε'0.le hε' hN1 hN2
    refine ⟨(Lab, U, S, Ps), hB.mono fun u v h => h.1, ?_, fun u => ?_, fun v => ?_⟩
    · rw [disjoint_left]
      intro e he heD
      have := realPairs_adj hB.sps.sys he
      exact this.2 heD
    · exact realPairs_out_le hB.sps.sys (W k) (fun v hv => (hB.sps.verts v).1 hv) u
    · exact realPairs_in_le hB.sps.sys (W k) (fun v hv => (hB.sps.verts v).1 hv) v
  have hcount : ∀ u, ((univ : Finset (Fin q × Fin f × Fin L)).toList.filter
      fun k => u ∈ W k).length ≤ 3 * q := by
    intro u
    rw [length_filter_toList]
    exact card_tasks_le hP hK (by omega) u
  obtain ⟨F, hF1, -, hF3⟩ := iterate_tasks W Good E (3 * q) hbuild _ (nodup_toList _) ∅
    (fun u => by simpa using hcount u) (fun v => by simpa using hcount v)
  refine ⟨fun j i h => (F (j, i, h)).1, fun j i h => (F (j, i, h)).2.1,
    fun j i h => (F (j, i, h)).2.2.1, fun j i h => (F (j, i, h)).2.2.2, ?_, ?_, ?_⟩
  · intro j i h
    exact hF1 (j, i, h) (mem_toList.2 (mem_univ _))
  · intro x x' hxx
    exact hF3 x (mem_toList.2 (mem_univ _)) x' (mem_toList.2 (mem_univ _)) hxx
  · intro x e he
    have hB := hF1 x (mem_toList.2 (mem_univ _))
    exact realPairs_adj hB.sps.sys he

end CKLOT
