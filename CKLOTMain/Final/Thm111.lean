/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Final.Thm113
public import CKLOTMain.Final.Prop136
public import CKLOTMain.Bipartite.BipTheorem135

/-!
# Theorems 1.1.3 and 1.1.1 (Hamilton decomposition and 1-factorization conjectures)

* `theorem113 : Theorem113`: the Hamilton decomposition conjecture for large `n`;
* `theorem111 : Theorem111`: for `n ≥ n₀` even and `D ≥ 2⌈n/4⌉ - 1`, every `D`-regular graph on `n`
  vertices has a 1-factorization (`HasOneFactorization`: its edge set is the disjoint union of `D`
  perfect matchings, given as fixed-point-free involutions).

For `D ≥ n/2` Theorem 1.1.1 follows from Theorem 1.1.3, since a Hamilton cycle on an even number of
vertices is the union of two perfect matchings (`HamMatchDecomp.oneFactorization`). The remaining
case `D = n/2 - 1` (`n ≡ 0 mod 4`, `D` odd) follows memoir §1.3.1 with Proposition 1.3.6.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore OverfullWork.DirectedRobustExpansion
open scoped Classical

universe u

/-- **Theorem 1.1.3** (the Hamilton decomposition conjecture for large `n`). -/
theorem theorem113 : Theorem113.{u} := theorem113_of_135 theorem135_spec

/-- The edges of `G` are partitioned into `D` perfect matchings. -/
def HasOneFactorization {V : Type*} (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∃ M : Fin D → V → V, (∀ t v, M t (M t v) = v ∧ M t v ≠ v) ∧
    (∀ u v, G.Adj u v ↔ ∃ t, M t u = v) ∧ ∀ t t' v, t ≠ t' → M t v ≠ M t' v

/-- **Theorem 1.1.1** of CKLOT (the 1-factorization conjecture for large `n`). -/
def Theorem111 : Prop :=
  ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), n₀ ≤ Fintype.card V → Even (Fintype.card V) →
    2 * ((Fintype.card V + 3) / 4) - 1 ≤ D → (∀ v, G.degree v = D) → HasOneFactorization G D

/-- A Hamilton cycle on an even number of vertices is the union of two perfect matchings. -/
theorem cycle_two_matchings {V : Type*} [Fintype V] [DecidableEq V] {T : List V} (hnd : T.Nodup)
    (hall : ∀ v, v ∈ T) (h3 : 3 ≤ T.length) (hev : Even (Fintype.card V)) :
    ∃ M : Bool → V → V, (∀ b v, M b (M b v) = v ∧ M b v ≠ v) ∧
      (∀ u v, CycAdj T u v ↔ ∃ b, M b u = v) ∧ ∀ v, M true v ≠ M false v := by
  have hlen : T.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext v
    simp [hall v]
  have hk : 2 ∣ T.length := by rw [hlen]; exact hev.two_dvd
  let e : V ≃ Fin T.length :=
    (Equiv.ofBijective T.get ⟨List.nodup_iff_injective_get.1 hnd, fun v => List.mem_iff_get.1 (hall v)⟩).symm
  have he (i) : e (T.get i) = i := by
    change e (e.symm i) = i
    exact e.apply_symm_apply i
  have he' (v) : T.get (e v) = v := e.symm_apply_apply v
  let R := finRotate T.length
  have hp (i) : parK (R i) = !parK i := parK_rotate hk i
  have hp' (i) : parK (R.symm i) = !parK i := by
    have := hp (R.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    simp
  let N (b : Bool) (i : Fin T.length) : Fin T.length := if parK i = b then R i else R.symm i
  have hRR (i) : R i ≠ R.symm i := by
    intro h
    have := congrArg R h
    rw [Equiv.apply_symm_apply] at this
    exact finRotate_finRotate_ne h3 i this
  have hne (i) : R i ≠ i := by
    intro h
    have := hp i
    rw [h] at this
    simp at this
  have hne' (i) : R.symm i ≠ i := by
    intro h
    have := hp' i
    rw [h] at this
    simp at this
  have hNN (b i) : N b (N b i) = i := by
    by_cases h : parK i = b
    · have h₁ : N b i = R i := if_pos h
      have h₂ : parK (R i) ≠ b := by rw [hp, h]; simp
      rw [h₁]
      exact (if_neg h₂).trans (R.symm_apply_apply i)
    · have h₁ : N b i = R.symm i := if_neg h
      have h₂ : parK (R.symm i) = b := by
        rw [hp']
        cases b <;> cases hh : parK i <;> simp_all
      rw [h₁]
      exact (if_pos h₂).trans (R.apply_symm_apply i)
  have hNne (b i) : N b i ≠ i := by
    by_cases h : parK i = b
    · rw [show N b i = R i from if_pos h]
      exact hne i
    · rw [show N b i = R.symm i from if_neg h]
      exact hne' i
  have hNor (i j) : (j = R i ∨ j = R.symm i) ↔ ∃ b, N b i = j := by
    constructor
    · rintro (h | h)
      · exact ⟨parK i, (if_pos rfl).trans h.symm⟩
      · exact ⟨!parK i, (if_neg (by simp)).trans h.symm⟩
    · rintro ⟨b, h⟩
      by_cases hb : parK i = b
      · exact Or.inl (h.symm.trans (if_pos hb))
      · exact Or.inr (h.symm.trans (if_neg hb))
  refine ⟨fun b v => T.get (N b (e v)), fun b v => ⟨?_, fun h => ?_⟩, fun u v => ?_, fun v h => ?_⟩
  · change T.get (N b (e (T.get (N b (e v))))) = v
    rw [he, hNN, he']
  · have := congrArg e h
    rw [he] at this
    exact hNne b (e v) this
  · have h₁ := cycAdj_get_iff hnd (e u) v
    rw [he'] at h₁
    rw [h₁]
    constructor
    · intro h
      have h₂ : e v = R (e u) ∨ e v = R.symm (e u) := h.imp
        (fun h => by rw [h]; exact he _) (fun h => by rw [h]; exact he _)
      obtain ⟨b, hb⟩ := (hNor _ _).1 h₂
      exact ⟨b, by change T.get (N b (e u)) = v; rw [hb, he']⟩
    · rintro ⟨b, hb⟩
      have h₂ : N b (e u) = e v := by
        have := congrArg e hb
        rwa [he] at this
      exact ((hNor _ _).2 ⟨b, h₂⟩).imp (fun h => by rw [← he' v, h]) (fun h => by rw [← he' v, h])
  · have h₁ : N true (e v) = N false (e v) := by
      have := congrArg e h
      rwa [he, he] at this
    cases hh : parK (e v)
    · rw [show N true (e v) = R.symm (e v) from if_neg (by simp [hh]),
        show N false (e v) = R (e v) from if_pos hh] at h₁
      exact hRR _ h₁.symm
    · rw [show N true (e v) = R (e v) from if_pos hh,
        show N false (e v) = R.symm (e v) from if_neg (by simp [hh])] at h₁
      exact hRR _ h₁

theorem HamMatchDecomp.oneFactorization {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h p D : ℕ} (hG : HamMatchDecomp G h p) (hev : Even (Fintype.card V)) (hD : 2 * h + p = D) :
    HasOneFactorization G D := by
  obtain ⟨T, M, t₁, t₂, t₃, t₄, t₅, t₆⟩ := hG
  choose C c₁ c₂ c₃ using fun s => cycle_two_matchings (t₁ s).1 (t₁ s).2.1 (t₁ s).2.2 hev
  have hcard : Fintype.card ((Fin h × Bool) ⊕ Fin p) = D := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let N : (Fin h × Bool) ⊕ Fin p → V → V := Sum.elim (fun i => C i.1 i.2) M
  have n₁ : ∀ t v, N t (N t v) = v ∧ N t v ≠ v := by
    rintro (⟨s, b⟩ | t) v
    · exact c₁ s b v
    · exact t₂ t v
  have n₂ : ∀ u v, G.Adj u v ↔ ∃ t, N t u = v := by
    intro u v
    rw [t₃, Sum.exists, Prod.exists]
    exact or_congr (exists_congr fun s => c₂ s u v) Iff.rfl
  have n₃ : ∀ t t' v, t ≠ t' → N t v ≠ N t' v := by
    rintro (⟨s, b⟩ | t) (⟨s', b'⟩ | t') v hne he
    · by_cases hs : s = s'
      · subst hs
        cases b <;> cases b'
        · exact hne rfl
        · exact c₃ s v he.symm
        · exact c₃ s v he
        · exact hne rfl
      · exact t₄ s s' v (C s b v) hs ((c₂ s _ _).2 ⟨b, rfl⟩) ((c₂ s' _ _).2 ⟨b', he.symm⟩)
    · exact t₆ s t' v ((c₂ s _ _).2 ⟨b, he⟩)
    · exact t₆ s' t v ((c₂ s' _ _).2 ⟨b', he.symm⟩)
    · exact t₅ t t' v (fun h => hne (by rw [h])) he
  refine ⟨fun t => N (e t), fun t v => n₁ _ v, fun u v => ?_, fun t t' v hne =>
    n₃ _ _ v (e.injective.ne hne)⟩
  rw [n₂]
  exact ⟨fun ⟨t, ht⟩ => ⟨e.symm t, by
    change N (e (e.symm t)) u = v
    rw [Equiv.apply_symm_apply]
    exact ht⟩,
    fun ⟨t, ht⟩ => ⟨e t, ht⟩⟩

/-- The case `D = n/2 - 1` odd of Theorem 1.1.1. -/
theorem theorem111_tight : ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ), n₀ ≤ Fintype.card V → Fintype.card V = 2 * (D + 1) → Odd D →
    (∀ v, G.degree v = D) → HasOneFactorization G D := by
  obtain ⟨ε1, hε1, n1, H135⟩ := theorem135_spec.{u}
  obtain ⟨ε3, hε3, n3, H133⟩ := theorem133.{u}
  obtain ⟨τ, hτ, hcms⟩ := cms_theorem_5_5.{u} (1 / 3) (by norm_num)
  set ε : ℝ := min (ε1 / 2) ε3 with hεdef
  have hε : 0 < ε := lt_min (by linarith) hε3
  have hεε1 : 2 * ε ≤ ε1 := by have := min_le_left (ε1 / 2) ε3; linarith
  have hεε3 : ε ≤ ε3 := min_le_right _ _
  obtain ⟨ν, hν, htri⟩ := trichotomy ε τ hε hτ
  obtain ⟨ρ, hρ, N, htri'⟩ := htri ν hν le_rfl
  obtain ⟨Nc, hcms'⟩ := hcms (ν / 2) (by positivity)
  set c : ℕ := ⌈1 / ε⌉₊ + ⌈4 / ν⌉₊ + ⌈1 / ρ⌉₊ + ⌈2 / ε1⌉₊ + 12 with hc
  refine ⟨n1 + n3 + N + Nc + c, ?_⟩
  intro V _ _ G _ D hn hnD ho hreg
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hceil (x : ℝ) (hx : ⌈x⌉₊ ≤ Fintype.card V) : x ≤ n := (Nat.le_ceil x).trans (Nat.cast_le.2 hx)
  have hεn : 1 ≤ ε * n := by
    have := hceil (1 / ε) (by omega); rwa [div_le_iff₀ hε, mul_comm] at this
  have hνn : 4 ≤ ν * n := by
    have := hceil (4 / ν) (by omega); rwa [div_le_iff₀ hν, mul_comm] at this
  have hρn : 1 ≤ ρ * n := by
    have := hceil (1 / ρ) (by omega); rwa [div_le_iff₀ hρ, mul_comm] at this
  have hε1n : 2 ≤ ε1 * n := by
    have := hceil (2 / ε1) (by omega); rwa [div_le_iff₀ hε1, mul_comm] at this
  have h3 : 3 ≤ Fintype.card V := by omega
  have hev : Even (Fintype.card V) := ⟨D + 1, by omega⟩
  have hDn' : n = 2 * D + 2 := by
    rw [hn_def, hnD]
    push_cast
    ring
  have h12 : (12 : ℝ) ≤ n := by
    have : 12 ≤ Fintype.card V := by omega
    rw [hn_def]
    exact_mod_cast this
  have hDn : (D : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    linarith
  obtain ⟨k, hk⟩ := ho
  obtain ⟨M, hM⟩ := prop_1_3_6 G hev hreg (by omega)
  have hdeg' : ∀ v, (G \ M.spanningCoe).degree v = D - 1 := fun v => by
    have := DenseHamDecomp.degree_sdiff_perfectMatching G hM v
    rw [hreg v] at this
    omega
  have hkR : (D : ℝ) = 2 * k + 1 := by rw [hk]; push_cast; ring
  rcases htri' G (by omega) (fun v => by rw [hreg v]; linarith) with hb | htc | hr
  · have hB' : IsEpsBipartite (G \ M.spanningCoe) ε1 :=
      isEpsBipartite_mono sdiff_le hεε1 (isEpsBipartite_of_closeBip G hreg hεn hDn hb)
    have hD1 : (1 / 2 - ε1) * n ≤ ((D - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    obtain ⟨P⟩ := H135 (G \ M.spanningCoe) (D - 1) (by omega) ⟨k, by omega⟩ hD1 hdeg' hB'
    exact (hamMatch_of_hamDecomp_matching hM P h3).oneFactorization hev (by omega)
  · have htc3 : IsCloseTwoCliques G ε3 := by
      obtain ⟨A, hA, h⟩ := htc
      refine ⟨A, hA, h.trans ?_⟩
      have : 0 ≤ n ^ 2 := by positivity
      nlinarith
    obtain ⟨F, hF⟩ := exists_minCut G (by omega)
    have h := H133 G D F (by omega) hreg (by omega) htc3 hF
    refine h.oneFactorization hev ?_
    have := min_le_left D F
    omega
  · have hrM := isRealRobust_sdiff_matching G hM hν.le (by linarith) hr
    obtain ⟨P⟩ := hcms' (G \ M.spanningCoe) k (by omega) (by linarith) hrM (fun v => by
      rw [hdeg' v]
      omega)
    exact (hamMatch_of_hamDecomp_matching hM P h3).oneFactorization hev (by omega)

/-- **Theorem 1.1.1** (the 1-factorization conjecture for large `n`). -/
theorem theorem111 : Theorem111.{u} := by
  obtain ⟨n₁, h₁⟩ := theorem113.{u}
  obtain ⟨n₂, h₂⟩ := theorem111_tight.{u}
  refine ⟨n₁ + n₂ + 1, ?_⟩
  intro V _ _ G _ D hn hev hD hreg
  obtain ⟨h, hh⟩ := hev
  rcases Nat.lt_or_ge D (Fintype.card V / 2) with hlt | hge
  · exact h₂ G D (by omega) (by omega) (Nat.odd_iff.2 (by omega)) hreg
  · exact (h₁ G D (by omega) hge hreg).oneFactorization ⟨h, hh⟩ (by omega)

end CKLOT
