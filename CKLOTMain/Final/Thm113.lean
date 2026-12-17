/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipStatement135
public import CKLOTMain.Final.Thm113Aux
public import CKLOTBipartite.BipStatement

/-!
# Theorem 1.1.3 (Hamilton decomposition conjecture) from Theorems 1.3.3, 1.3.4, 1.3.5

`Theorem113`: there is `n₀` such that every `D`-regular graph on `n ≥ n₀` vertices with
`D ≥ ⌊n/2⌋` decomposes into `⌊D/2⌋` Hamilton cycles and `D mod 2` perfect matchings.

`theorem113_of_135 : Theorem135 → Theorem113` follows memoir §1.3.1: by the trichotomy
(Lemma 1.3.2) `G` is close to `K_{n/2,n/2}` (then `2ε`-bipartite, and Theorem 1.3.5 applies to
`G`, or to `G − M` for a perfect matching `M` if `D` is odd), close to `2K_{n/2}` (Theorem 1.3.3,
`theorem133`, with minimum cut `F ≥ D` by Proposition 2.2.1(ii)), or a robust expander
(Theorem 1.3.4, `cms_theorem_5_5` of PALOMAR-2026-11-22-000032, after removing a perfect matching if `D` is odd).
`Theorem135` (the bipartite case) is proved in `CKLOTMain/Bipartite/BipTheorem135.lean`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore OverfullWork.DirectedRobustExpansion
open scoped Classical

universe u

/-- **Theorem 1.1.3** of CKLOT (the Hamilton decomposition conjecture for large `n`). -/
def Theorem113 : Prop :=
  ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), n₀ ≤ Fintype.card V → Fintype.card V / 2 ≤ D → (∀ v, G.degree v = D) →
    HamMatchDecomp G (D / 2) (D % 2)

theorem isRealRobust_mono_nu {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ν ν' τ : ℝ} (hν' : ν' ≤ ν)
    (h : OverfullWork.RobustExpansion.IsRealRobust G ν τ) :
    OverfullWork.RobustExpansion.IsRealRobust G ν' τ := by
  intro S hlo hhi
  have h1 := h S hlo hhi
  have hsub : OverfullWork.RobustExpansion.realNeighbourhood G ν S ⊆
      OverfullWork.RobustExpansion.realNeighbourhood G ν' S := by
    intro v hv
    simp only [OverfullWork.RobustExpansion.realNeighbourhood, mem_filter, mem_univ,
      true_and] at hv ⊢
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    nlinarith
  have h2 : (#(OverfullWork.RobustExpansion.realNeighbourhood G ν S) : ℝ) ≤
      #(OverfullWork.RobustExpansion.realNeighbourhood G ν' S) := by
    exact_mod_cast card_le_card hsub
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  nlinarith

theorem even_card_mul_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hreg : ∀ v, G.degree v = D) : Even (Fintype.card V * D) := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
  rw [Finset.sum_congr rfl fun v _ => hreg v, sum_const, card_univ, smul_eq_mul] at hsum
  exact ⟨#G.edgeFinset, by omega⟩

/-- **Theorem 1.1.3 modulo Theorem 1.3.5** (memoir §1.3.1). -/
theorem theorem113_of_135 (h135 : Theorem135.{u}) : Theorem113.{u} := by
  obtain ⟨ε1, hε1, n1, H135⟩ := h135
  obtain ⟨ε3, hε3, n3, H133⟩ := theorem133.{u}
  obtain ⟨τ, hτ, hcms⟩ := cms_theorem_5_5.{u} (1 / 3) (by norm_num)
  set ε : ℝ := min (ε1 / 2) ε3 with hεdef
  have hε : 0 < ε := lt_min (by linarith) hε3
  have hεε1 : 2 * ε ≤ ε1 := by have := min_le_left (ε1 / 2) ε3; linarith
  have hεε3 : ε ≤ ε3 := min_le_right _ _
  obtain ⟨ν, hν, htri⟩ := trichotomy ε τ hε hτ
  obtain ⟨ρ, hρ, N, htri'⟩ := htri ν hν le_rfl
  obtain ⟨Nc, hcms'⟩ := hcms (ν / 2) (by positivity)
  set c : ℕ := ⌈1 / ε⌉₊ + ⌈4 / ν⌉₊ + ⌈1 / ρ⌉₊ + ⌈1 / ε1⌉₊ + 10 with hc
  refine ⟨n1 + n3 + N + Nc + c, ?_⟩
  intro V _ _ G _ D hn hD hreg
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcn : (c : ℝ) ≤ n := by
    show ((c : ℕ) : ℝ) ≤ (Fintype.card V : ℝ); exact_mod_cast (by omega : c ≤ Fintype.card V)
  have hceil : ∀ x : ℝ, (⌈x⌉₊ : ℝ) ≤ c → x ≤ n := fun x hx =>
    (Nat.le_ceil x).trans (hx.trans hcn)
  have p1 : (0 : ℝ) ≤ ⌈1 / ε⌉₊ := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ ⌈4 / ν⌉₊ := Nat.cast_nonneg _
  have p3 : (0 : ℝ) ≤ ⌈1 / ρ⌉₊ := Nat.cast_nonneg _
  have p4 : (0 : ℝ) ≤ ⌈1 / ε1⌉₊ := Nat.cast_nonneg _
  have hcs : (c : ℝ) = ⌈1 / ε⌉₊ + ⌈4 / ν⌉₊ + ⌈1 / ρ⌉₊ + ⌈1 / ε1⌉₊ + 10 := by rw [hc]; push_cast; ring
  have hc1 : (⌈1 / ε⌉₊ : ℝ) ≤ c := by linarith
  have hc2 : (⌈4 / ν⌉₊ : ℝ) ≤ c := by linarith
  have hc3 : (⌈1 / ρ⌉₊ : ℝ) ≤ c := by linarith
  have hc4 : (⌈1 / ε1⌉₊ : ℝ) ≤ c := by linarith
  have hεn : 1 ≤ ε * n := by have := hceil _ hc1; rwa [div_le_iff₀ hε, mul_comm] at this
  have hνn : 4 ≤ ν * n := by have := hceil _ hc2; rwa [div_le_iff₀ hν, mul_comm] at this
  have hρn : 1 ≤ ρ * n := by have := hceil _ hc3; rwa [div_le_iff₀ hρ, mul_comm] at this
  have hε1n : 1 ≤ ε1 * n := by have := hceil _ hc4; rwa [div_le_iff₀ hε1, mul_comm] at this
  have h10 : 10 ≤ Fintype.card V := by omega
  have h3 : 3 ≤ Fintype.card V := by omega
  have hDr : (n - 1) / 2 ≤ D := by
    have : Fintype.card V ≤ 2 * D + 1 := by omega
    have : (Fintype.card V : ℝ) ≤ 2 * D + 1 := by exact_mod_cast this
    linarith
  have hDn : (D : ℝ) ≤ n := by
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have := (hreg v) ▸ G.degree_lt_card_verts v
    have : D ≤ Fintype.card V := this.le
    show (D : ℝ) ≤ (Fintype.card V : ℝ); exact_mod_cast this
  have hev := even_card_mul_degree G hreg
  -- perfect matchings when `D` is odd
  have hPM : Odd D → ∃ M : G.Subgraph, M.IsPerfectMatching := by
    intro hodd
    have hneven : Even (Fintype.card V) := by
      rcases Nat.even_mul.1 hev with h | h
      · exact h
      · exact absurd h (Nat.not_even_iff_odd.2 hodd)
    have hmin : Fintype.card V ≤ 2 * G.minDegree := by
      have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
      have hle : D ≤ G.minDegree :=
        SimpleGraph.le_minDegree_of_forall_le_degree G D fun v => (hreg v).ge
      obtain ⟨k, hk⟩ := hneven
      omega
    exact Plantholt.exists_isPerfectMatching_of_minDegree G hneven hmin
  have hdeg : ∀ v, (1 / 2 - ρ) * n ≤ G.degree v := by
    intro v; rw [hreg v]; nlinarith
  rcases htri' G (by omega) hdeg with hb | htc | hr
  · -- close to `K_{n/2,n/2}`: Theorem 1.3.5
    have hB : IsEpsBipartite G ε1 :=
      isEpsBipartite_mono le_rfl hεε1 (isEpsBipartite_of_closeBip G hreg hεn hDn hb)
    rcases Nat.even_or_odd D with he | ho
    · obtain ⟨P⟩ := H135 G D (by omega) he (by nlinarith) hreg hB
      have h := hamMatch_of_hamDecomp P h3
      rwa [show D % 2 = 0 from Nat.even_iff.1 he]
    · obtain ⟨M, hM⟩ := hPM ho
      have hdeg' : ∀ v, (G \ M.spanningCoe).degree v = D - 1 := fun v => by
        have := DenseHamDecomp.degree_sdiff_perfectMatching G hM v
        rw [hreg v] at this; omega
      have hev' : Even (D - 1) := by obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega⟩
      have hB' : IsEpsBipartite (G \ M.spanningCoe) ε1 :=
        isEpsBipartite_mono sdiff_le le_rfl hB
      have hD1 : (1 / 2 - ε1) * n ≤ ((D - 1 : ℕ) : ℝ) := by
        have : 1 ≤ D := ho.pos
        rw [Nat.cast_sub this]; push_cast; nlinarith
      obtain ⟨P⟩ := H135 (G \ M.spanningCoe) (D - 1) (by omega) hev' hD1 hdeg' hB'
      have h := hamMatch_of_hamDecomp_matching hM P h3
      have e1 : (D - 1) / 2 = D / 2 := by obtain ⟨k, hk⟩ := ho; omega
      have e2 : D % 2 = 1 := Nat.odd_iff.1 ho
      rwa [e1, ← e2] at h
  · -- close to two cliques: Theorem 1.3.3
    have htc3 : IsCloseTwoCliques G ε3 := by
      obtain ⟨A, hA, h⟩ := htc
      refine ⟨A, hA, h.trans ?_⟩
      have : 0 ≤ n ^ 2 := by positivity
      nlinarith
    obtain ⟨F, hF⟩ := exists_minCut G (by omega)
    have hD' := two_clique_degree hD hev
    have h := H133 G D F (by omega) hreg hD' htc3 hF
    have hDF : min D F = D := min_eq_left (le_minCut G hreg hD hD' hF)
    rw [hDF, show D - 2 * (D / 2) = D % 2 by omega] at h
    exact h
  · -- robust expander: Theorem 1.3.4
    have hr2 := isRealRobust_mono_nu G (ν' := ν / 2) (by linarith) hr
    rcases Nat.even_or_odd D with he | ho
    · obtain ⟨k, hk⟩ := he
      obtain ⟨P⟩ := hcms' G k (by omega) (by
        have : (D : ℝ) = k + k := by rw [hk]; push_cast; ring
        nlinarith) hr2 (fun v => by rw [hreg v]; omega)
      have h := hamMatch_of_hamDecomp P h3
      rwa [show D / 2 = k by omega, show D % 2 = 0 by omega]
    · obtain ⟨M, hM⟩ := hPM ho
      obtain ⟨k, hk⟩ := ho
      have hrM := isRealRobust_sdiff_matching G hM hν.le (by linarith) hr
      obtain ⟨P⟩ := hcms' (G \ M.spanningCoe) k (by omega) (by
        have : (D : ℝ) = 2 * k + 1 := by rw [hk]; push_cast; ring
        nlinarith) hrM (fun v => by
          have := DenseHamDecomp.degree_sdiff_perfectMatching G hM v
          rw [hreg v] at this; omega)
      have h := hamMatch_of_hamDecomp_matching hM P h3
      rwa [show D / 2 = k by omega, show D % 2 = 1 by omega]

end CKLOT
