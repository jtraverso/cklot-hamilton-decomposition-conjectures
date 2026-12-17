/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipGrobMain
public import CKLOTMain.Bipartite.BipSelect
public import CKLOTMain.Bipartite.BipBESFamily
public import CKLOTMain.Bipartite.BipApproxWeak

@[expose] public section

/-!
# Auxiliary facts for the proof of Theorem 1.3.5

* `IsBiFramework.mono`: bi-frameworks are monotone in the constants and in `K`.
* `klm_of_partition`: a `(K f)`-partition read as a `(K, f)`-partition.
* `bipG`, `isBiScheme_bipG`: the bipartite part of a graph of large minimum degree is a bi-scheme.
* `select_arith`: there are enough localized exceptional systems for Step 3.
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

attribute [-instance] Subtype.instDecidableEq

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem IsBiFramework.mono {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' ε₁ ε₁' : ℝ} {K K' D : ℕ}
    {A A₀ B B₀ : Finset V} (h : IsBiFramework G ε ε' K D A A₀ B B₀) (h₁ : ε ≤ ε₁) (h₂ : ε' ≤ ε₁')
    (hK : K' ∣ K) : IsBiFramework G ε₁ ε₁' K' D A A₀ B B₀ := by
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have e₁ : ε * Fintype.card V ≤ ε₁ * Fintype.card V := mul_le_mul_of_nonneg_right h₁ hn
  have e₂ : ε' * Fintype.card V ≤ ε₁' * Fintype.card V := mul_le_mul_of_nonneg_right h₂ hn
  have e₃ : 2 * ε * (Fintype.card V : ℝ) ^ 2 ≤ 2 * ε₁ * (Fintype.card V : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact ⟨h.part, h.bal, h.eA.trans e₃, h.eB.trans e₃, h.card_eq, hK.trans h.dvd, h.b_le_a,
    h.small.trans e₁, fun v hv => (h.intA v hv).trans e₂, fun v hv => (h.intB v hv).trans e₂,
    h.noA0B0, fun v hv => (h.halfA v hv).trans (by linarith),
    fun v hv => (h.halfB v hv).trans (by linarith)⟩

/-- A `(K f)`-partition as a `(K, f)`-partition. -/
theorem klm_of_partition {K f m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {A' B' : Fin (K * f) → Finset V}
    (hP : IsKMPartition (K * f) (m / f) ε₀ A₀ B₀ A' B') (hfm : f ∣ m) :
    IsKLMPartition K f m ε₀ A₀ B₀ (fun i => univ.biUnion fun h => A' (finProdFinEquiv (i, h)))
        (fun i => univ.biUnion fun h => B' (finProdFinEquiv (i, h)))
        (fun i h => A' (finProdFinEquiv (i, h))) (fun i h => B' (finProdFinEquiv (i, h))) ∧
      clusterUnion (fun i => univ.biUnion fun h => A' (finProdFinEquiv (i, h))) = clusterUnion A' ∧
      clusterUnion (fun i => univ.biUnion fun h => B' (finProdFinEquiv (i, h))) = clusterUnion B' := by
  have hne {i i' : Fin K} {h h' : Fin f} (hne : (i, h) ≠ (i', h')) :
      (finProdFinEquiv (i, h) : Fin (K * f)) ≠ finProdFinEquiv (i', h') :=
    finProdFinEquiv.injective.ne hne
  have hcard (C : Fin (K * f) → Finset V) (hC : ∀ i, #(C i) = m / f)
      (hd : Pairwise fun i j => Disjoint (C i) (C j)) (i : Fin K) :
      #(univ.biUnion fun h => C (finProdFinEquiv (i, h))) = m := by
    rw [card_biUnion (fun h _ h' _ hh => hd (hne fun he => hh (Prod.ext_iff.1 he).2)),
      sum_congr rfl (fun h _ => hC _), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_div_cancel' hfm
  have hdisj (C : Fin (K * f) → Finset V) (hd : Pairwise fun i j => Disjoint (C i) (C j)) :
      Pairwise fun i j => Disjoint (univ.biUnion fun h => C (finProdFinEquiv (i, h)))
        (univ.biUnion fun h => C (finProdFinEquiv (j, h))) := by
    intro i j hij
    change Disjoint _ _
    rw [disjoint_biUnion_left]
    intro h _
    rw [disjoint_biUnion_right]
    intro h' _
    exact hd (hne fun he => hij (Prod.ext_iff.1 he).1)
  have hU (C : Fin (K * f) → Finset V) :
      clusterUnion (fun i => univ.biUnion fun h => C (finProdFinEquiv (i, h))) = clusterUnion C := by
    ext v
    rw [mem_clusterUnion, mem_clusterUnion]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨h, -, hh⟩ := mem_biUnion.1 hi
      exact ⟨_, hh⟩
    · rintro ⟨x, hx⟩
      obtain ⟨⟨i, h⟩, rfl⟩ := finProdFinEquiv.surjective x
      exact ⟨i, mem_biUnion.2 ⟨h, mem_univ _, hx⟩⟩
  refine ⟨⟨⟨hcard A' hP.card_A hP.disj_A, hcard B' hP.card_B hP.disj_B, hdisj A' hP.disj_A,
    hdisj B' hP.disj_B, fun i j => ?_, fun i => ?_, fun i => ?_, hP.disj_exc, fun v => ?_,
    hP.card_exc⟩, hfm, fun i h => hP.card_A _, fun i h => hP.card_B _,
    fun i h v hv => mem_biUnion.2 ⟨h, mem_univ _, hv⟩,
    fun i h v hv => mem_biUnion.2 ⟨h, mem_univ _, hv⟩,
    fun i h h' hh => hP.disj_A (hne fun he => hh (Prod.ext_iff.1 he).2),
    fun i h h' hh => hP.disj_B (hne fun he => hh (Prod.ext_iff.1 he).2)⟩, hU A', hU B'⟩
  · rw [disjoint_biUnion_left]
    intro h _
    rw [disjoint_biUnion_right]
    exact fun h' _ => hP.disj_AB _ _
  · rw [disjoint_biUnion_left]
    exact fun h _ => hP.disj_A_exc _
  · rw [disjoint_biUnion_left]
    exact fun h _ => hP.disj_B_exc _
  · rcases hP.cover v with h | h | ⟨x, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
      exact Or.inr (Or.inr ⟨i, h.imp (fun h => mem_biUnion.2 ⟨j, mem_univ _, h⟩)
        (fun h => mem_biUnion.2 ⟨j, mem_univ _, h⟩)⟩)

/-- The edges of `G` between `A` and `B`. -/
def bipG (G : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem isBiScheme_bipG {G : SimpleGraph V} [DecidableRel G.Adj] {K f m : ℕ} {ε₀ ε x : ℝ}
    {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin f → Finset V}
    (hP : IsKLMPartition K f m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (hf : 0 < f)
    (hA : ∀ v ∈ clusterUnion Bcl, (#(clusterUnion Acl) : ℝ) ≤ neighboursIn G (clusterUnion Acl) v + x)
    (hB : ∀ v ∈ clusterUnion Acl, (#(clusterUnion Bcl) : ℝ) ≤ neighboursIn G (clusterUnion Bcl) v + x)
    (hx : x * f ≤ ε * m) :
    IsBiScheme (bipG G (clusterUnion Acl) (clusterUnion Bcl)) K f m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub := by
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  have key (X Y : Finset V) (Z : Finset V) (hZ : Z ⊆ X) (hZc : #Z = m / f) (v : V) (hv : v ∈ Y)
      (hX : (#X : ℝ) ≤ neighboursIn G X v + x) (P : V → Prop)
      (hPr : ∀ w ∈ X, G.Adj v w → P w) : (1 - ε) * m / f ≤ (#(Z.filter P) : ℝ) := by
    have h₁ := card_filter_add_card_filter_not (s := Z) (p := P)
    have h₂ : #(Z.filter fun w => ¬ P w) + neighboursIn G X v ≤ #X := by
      rw [neighboursIn_eq_card_filter_adj, ← card_union_of_disjoint]
      · exact card_le_card (union_subset ((filter_subset _ _).trans hZ) (filter_subset _ _))
      · rw [disjoint_left]
        intro w h h'
        exact (mem_filter.1 h).2 (hPr w (mem_filter.1 h').1 (mem_filter.1 h').2)
    have h₁R : (#(Z.filter P) : ℝ) + #(Z.filter fun w => ¬ P w) = m / f := by
      rw [← Nat.cast_div hP.dvd hfR.ne', ← hZc]
      exact_mod_cast h₁
    have h₂R : (#(Z.filter fun w => ¬ P w) : ℝ) + neighboursIn G X v ≤ #X := by exact_mod_cast h₂
    have h₃ : x ≤ ε * m / f := by
      rw [le_div_iff₀ hfR]
      exact hx
    have h₄ : (1 - ε) * m / f = m / f - ε * m / f := by ring
    rw [h₄]
    linarith
  refine ⟨hP, fun u v h => h.2, fun v hv i h => ?_, fun v hv i h => ?_⟩
  · exact key _ _ _ (fun w hw => mem_clusterUnion.2 ⟨i, hP.subA i h hw⟩) (hP.cardA i h) v hv
      (hA v hv) _ (fun w hw h => ⟨h, Or.inr ⟨hv, hw⟩⟩)
  · exact key _ _ _ (fun w hw => mem_clusterUnion.2 ⟨i, hP.subB i h hw⟩) (hP.cardB i h) v hv
      (hB v hv) _ (fun w hw h => ⟨h, Or.inl ⟨hv, hw⟩⟩)

/-- There are enough localized exceptional systems. -/
theorem select_arith {f tK q : ℕ} {n : ℝ} (hf : 42 ≤ f)
    (hn : n ≤ 10 * (((f ^ 9 * f : ℕ) : ℝ) ^ 4 * tK)) (hq : (q : ℝ) * f ^ 9 ≤ n / 1000) :
    q ≤ (f ^ 9 / f - 1) ^ 4 * tK ∧ q ≤ (f ^ 9 / 7 - 1) ^ 4 * tK := by
  have hf0 : 0 < f := by omega
  have hfR : (42 : ℝ) ≤ f := by exact_mod_cast hf
  have hfp : (0 : ℝ) < (f : ℝ) ^ 9 := by positivity
  have htK : (0 : ℝ) ≤ tK := Nat.cast_nonneg _
  -- `q ≤ f ^ 31 tK / 100`
  have h₁ : (q : ℝ) ≤ (f : ℝ) ^ 31 * tK / 100 := by
    have e : 10 * (((f ^ 9 * f : ℕ) : ℝ) ^ 4 * tK) = 10 * ((f : ℝ) ^ 31 * tK) * f ^ 9 := by
      push_cast
      ring
    rw [e] at hn
    have h : (q : ℝ) * f ^ 9 ≤ (f : ℝ) ^ 31 * tK / 100 * f ^ 9 := by linarith
    exact le_of_mul_le_mul_right h hfp
  have e₈ : f ^ 9 / f = f ^ 8 := by
    rw [pow_succ, Nat.mul_div_cancel _ hf0]
  have h₈ : 2 ≤ f ^ 8 := by
    calc 2 ≤ f := by omega
      _ = f ^ 1 := (pow_one f).symm
      _ ≤ f ^ 8 := Nat.pow_le_pow_right hf0 (by norm_num)
  have h₉ : 28 ≤ f ^ 9 := by
    calc 28 ≤ f := by omega
      _ = f ^ 1 := (pow_one f).symm
      _ ≤ f ^ 9 := Nat.pow_le_pow_right hf0 (by norm_num)
  have fin (y : ℕ) (h : (f : ℝ) ^ 31 / 100 ≤ (y : ℝ) ^ 4) : q ≤ y ^ 4 * tK := by
    have h' := mul_le_mul_of_nonneg_right h htK
    have : (q : ℝ) ≤ ((y ^ 4 * tK : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  constructor
  · apply fin
    rw [e₈]
    have h₂ : (f : ℝ) ^ 8 / 2 ≤ ((f ^ 8 - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 : ℝ) ≤ (f : ℝ) ^ 8 := by exact_mod_cast h₈
      push_cast
      linarith
    have h₃ := pow_le_pow_left₀ (by positivity) h₂ 4
    have e : ((f : ℝ) ^ 8 / 2) ^ 4 = (f : ℝ) ^ 31 * (f / 16) := by ring
    rw [e] at h₃
    refine le_trans ?_ h₃
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · apply fin
    have h₂ : (f : ℝ) ^ 9 / 14 ≤ ((f ^ 9 / 7 - 1 : ℕ) : ℝ) := by
      have h₃ : f ^ 9 ≤ 14 * (f ^ 9 / 7 - 1) := by omega
      have h₄ : ((f ^ 9 : ℕ) : ℝ) ≤ 14 * ((f ^ 9 / 7 - 1 : ℕ) : ℝ) := by exact_mod_cast h₃
      push_cast at h₄ ⊢
      linarith
    have h₃ := pow_le_pow_left₀ (by positivity) h₂ 4
    have e : ((f : ℝ) ^ 9 / 14) ^ 4 = (f : ℝ) ^ 31 * (f ^ 5 / 38416) := by ring
    rw [e] at h₃
    refine le_trans ?_ h₃
    rw [div_eq_mul_inv]
    have h₅ : (42 : ℝ) ^ 5 ≤ (f : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hfR 5
    norm_num at h₅
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end CKLOT
