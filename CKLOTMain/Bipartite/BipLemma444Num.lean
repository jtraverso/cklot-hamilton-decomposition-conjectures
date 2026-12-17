/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipLemma444

/-!
# Lemma 4.4.4 from the constant hierarchy

`lemma_4_4_4` has explicit numerical hypotheses in an auxiliary `ε'`. Here they are discharged:

* `lemma_4_4_4_simple`: `ε' := 1/8` (any fixed `ε' ≤ 1/6` works, the memoir's `ε ≪ ε' ≪ 1` is not
  needed); hypotheses `ε ≤ 1/16`, `768 q ≤ m/L`, `8 + 16 ε₀ n ≤ m/L`,
  `40 (2K/f + 8)(4 ε₀ n + 1) < 7 m/L`.
* `lemma_4_4_4_hier`: the hierarchy form `ε ≤ 1/16`, `ε₀ ≤ 1/2`, `3000 ε₀ K² L ≤ 1`,
  `100 K L < m`, `768 q L ≤ m` (the order `n` is bounded by `4 K m` through the partition).
* `qL_bound_CA`, `q_bound_PCA`: the two applications in Step 4 of the proof of Theorem 1.3.5
  (`q = r₃ = 2 r K₁ / L` with `r = γ m₁`, `1536 γ K₁ ≤ 1`; `q = r_⋄ ≤ 2 γ₁ m₁` with `L = 1`,
  `1536 γ₁ ≤ 1`) satisfy `768 q L ≤ m`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {K L : ℕ} [NeZero K]

/-- **Lemma 4.4.4** with `ε' = 1/8`. -/
theorem lemma_4_4_4_simple {G : Digraph V} (Gu : SimpleGraph V) {m q f : ℕ} {ε₀ ε : ℝ}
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
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 16) (hq : 768 * q ≤ m / L)
    (hA : 8 + 16 * ε₀ * Fintype.card V ≤ ((m / L : ℕ) : ℝ))
    (hB : 40 * (2 * ((K / f : ℕ) : ℝ) + 8) * (4 * ε₀ * Fintype.card V + 1) <
      7 * ((m / L : ℕ) : ℝ)) :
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
  have hn0 : (0 : ℝ) ≤ ε₀ * Fintype.card V :=
    (Nat.cast_nonneg _).trans hP.part.card_exc
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0; simp at hA; linarith
    · exact h0
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  set M := m / L with hMdef
  have hMc : ((M : ℕ) : ℝ) = (m : ℝ) / L := Nat.cast_div hP.dvd hLR
  have hqR : (768 : ℝ) * q ≤ M := by exact_mod_cast hq
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hm : 0 < M := by
    have : (0 : ℝ) < M := by nlinarith
    exact_mod_cast this
  have h5 : (m : ℝ) / (5 * L) = M / 5 := by rw [hMc]; field_simp
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  refine lemma_4_4_4 (ε' := 1 / 8) Gu hSch hf hdvd J I hJ hJP hstyle hint (by linarith)
    (by norm_num) (by norm_num) hm ?_ ?_ ?_
  · push_cast
    have : (1 / 16 : ℝ) * M ≤ (1 / 8 - ε) * M := mul_le_mul_of_nonneg_right (by linarith) hM0
    nlinarith
  · rw [mul_div_assoc, h5]
    linarith
  · rw [← hMc]
    linarith

theorem card_univ_le_of_klm {m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {Asub Bsub : Fin K → Fin L → Finset V} (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub)
    (hε₀ : ε₀ ≤ 1 / 2) : (Fintype.card V : ℝ) ≤ 4 * K * m := by
  have hcA : #(clusterUnion Acl) = K * m := by
    unfold clusterUnion
    rw [card_biUnion (fun i _ i' _ hii' => hP.part.disj_A hii')]
    simp [hP.part.card_A]
  have hcB : #(clusterUnion Bcl) = K * m := by
    unfold clusterUnion
    rw [card_biUnion (fun i _ i' _ hii' => hP.part.disj_B hii')]
    simp [hP.part.card_B]
  have hsub : (univ : Finset V) ⊆ clusterUnion Acl ∪ clusterUnion Bcl ∪ (A₀ ∪ B₀) := by
    intro v _
    rcases hP.part.cover v with h0 | h0 | ⟨i, hi | hi⟩
    · exact mem_union_right _ (mem_union_left _ h0)
    · exact mem_union_right _ (mem_union_right _ h0)
    · exact mem_union_left _ (mem_union_left _ (mem_clusterUnion.2 ⟨i, hi⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_clusterUnion.2 ⟨i, hi⟩))
  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_univ, hcA, hcB] at h1
  have h1R : (Fintype.card V : ℝ) ≤ K * m + K * m + #(A₀ ∪ B₀) := by exact_mod_cast h1
  have h2 := hP.part.card_exc
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  nlinarith

/-- **Lemma 4.4.4** under hierarchy-type hypotheses. -/
theorem lemma_4_4_4_hier {G : Digraph V} (Gu : SimpleGraph V) {m q f : ℕ} {ε₀ ε : ℝ}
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
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 16) (hε₀0 : 0 ≤ ε₀)
    (hε₀ : 3000 * ε₀ * (K : ℝ) ^ 2 * L ≤ 1) (hmK : 100 * K * L < m) (hq : 768 * q * L ≤ m) :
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
  have hK1 : 1 ≤ K := NeZero.pos K
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0
      have := hP.dvd
      rw [zero_dvd_iff] at this
      omega
    · exact h0
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  set M := m / L with hMdef
  have hMc : ((M : ℕ) : ℝ) = (m : ℝ) / L := Nat.cast_div hP.dvd hLR.ne'
  have hmM : (m : ℝ) = M * L := by rw [hMc]; field_simp
  have hMK : (100 : ℝ) * K < M := by
    have : ((100 * K * L : ℕ) : ℝ) < m := by exact_mod_cast hmK
    push_cast at this
    rw [hmM] at this
    nlinarith
  have hε₀half : ε₀ ≤ 1 / 2 := by
    have hX : (1 : ℝ) ≤ (K : ℝ) ^ 2 * L := by
      have : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      nlinarith
    have e : 3000 * ε₀ * (K : ℝ) ^ 2 * L = 3000 * ε₀ * ((K : ℝ) ^ 2 * L) := by ring
    rw [e] at hε₀
    by_contra hc
    push_neg at hc
    nlinarith [mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ ε₀ - 1 / 2)]
  have hn := card_univ_le_of_klm hP hε₀half
  -- `16 ε₀ K m ≤ M / 100`
  have hkey : 16 * ε₀ * K * (m : ℝ) ≤ M / 100 := by
    rw [hmM]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have h1 : 16 * ε₀ * K * (M * L) * (3000 * K) = 16 * M * (3000 * ε₀ * (K : ℝ) ^ 2 * L) := by
      ring
    have h2 : 16 * ε₀ * K * (M * L) * (3000 * K) ≤ 16 * M := by
      rw [h1]; nlinarith
    have h3 : (0 : ℝ) ≤ 16 * ε₀ * K * (M * L) := by positivity
    nlinarith
  have hen : 4 * ε₀ * (Fintype.card V : ℝ) ≤ M / 100 := by
    have : ε₀ * (Fintype.card V : ℝ) ≤ ε₀ * (4 * K * m) := mul_le_mul_of_nonneg_left hn hε₀0
    nlinarith
  have hen0 : 0 ≤ ε₀ * (Fintype.card V : ℝ) := by positivity
  have hlenK : ((K / f : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.div_le_self K f
  refine lemma_4_4_4_simple Gu hSch hf hdvd J I hJ hJP hstyle hint hε0 hε ?_ ?_ ?_
  · rw [Nat.le_div_iff_mul_le hL]; exact hq
  · nlinarith
  · have h1 : 40 * (2 * ((K / f : ℕ) : ℝ) + 8) ≤ 400 * K := by nlinarith
    have h2 : (0 : ℝ) ≤ 4 * ε₀ * Fintype.card V + 1 := by positivity
    have hX : 4 * ε₀ * (Fintype.card V : ℝ) ≤ 16 * ε₀ * K * m := by
      have : ε₀ * (Fintype.card V : ℝ) ≤ ε₀ * (4 * K * m) := mul_le_mul_of_nonneg_left hn hε₀0
      nlinarith
    have hY : (K : ℝ) * (16 * ε₀ * K * m) ≤ 16 * M / 3000 := by
      rw [hmM]
      have e : (K : ℝ) * (16 * ε₀ * K * (M * L)) = 16 * M * (ε₀ * (K : ℝ) ^ 2 * L) := by ring
      rw [e]
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      nlinarith
    have hZ : (K : ℝ) * (4 * ε₀ * Fintype.card V) ≤ K * (16 * ε₀ * K * m) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    calc 40 * (2 * ((K / f : ℕ) : ℝ) + 8) * (4 * ε₀ * Fintype.card V + 1)
        ≤ 400 * K * (4 * ε₀ * Fintype.card V + 1) := mul_le_mul_of_nonneg_right h1 h2
      _ = 400 * ((K : ℝ) * (4 * ε₀ * Fintype.card V)) + 400 * K := by ring
      _ < 7 * (M : ℝ) := by nlinarith

/-- Step 4, chord absorber: `q = r₃` with `q L = 2 r K`, `r ≤ γ m`, `1536 γ K ≤ 1`. -/
theorem qL_bound_CA {q L r K m : ℕ} {γ : ℝ} (hqL : q * L = 2 * r * K) (hr : (r : ℝ) ≤ γ * m)
    (hγ : 1536 * γ * K ≤ 1) : 768 * q * L ≤ m := by
  have h1 : ((768 * q * L : ℕ) : ℝ) = 1536 * r * K := by
    have : ((q * L : ℕ) : ℝ) = 2 * r * K := by exact_mod_cast hqL
    push_cast at this ⊢; nlinarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h2 : (1536 : ℝ) * r * K ≤ m := by
    have : (1536 : ℝ) * r * K ≤ 1536 * (γ * m) * K := by
      have := mul_le_mul_of_nonneg_right hr hK; nlinarith
    nlinarith
  exact_mod_cast h1 ▸ h2

/-- Step 4, parity extended cycle switcher: `L = 1`, `q = r_⋄ ≤ 2 γ₁ m`, `1536 γ₁ ≤ 1`. -/
theorem q_bound_PCA {q m : ℕ} {γ₁ : ℝ} (hq : (q : ℝ) ≤ 2 * γ₁ * m) (hγ : 1536 * γ₁ ≤ 1) :
    768 * q * 1 ≤ m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have : (768 : ℝ) * q ≤ m := by nlinarith
  have : ((768 * q * 1 : ℕ) : ℝ) ≤ m := by push_cast; linarith
  exact_mod_cast this

end CKLOT
