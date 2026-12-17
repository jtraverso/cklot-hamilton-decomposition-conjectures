/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipLemma461Mu
public import CKLOTBipartite.BipTheorem138

/-!
# The approximate decomposition step of Theorem 1.3.5 (memoir §4.7, Steps 5–7)

`approx_main`: let `G` be part of a bi-framework, with degree `D + 2r` on `A ∪ B` and `D` on
`A₀ ∪ B₀`, where `D + 2r` is slightly smaller than `|A|` and `2r ≥ θ n`. Then `G` has `D / 2`
edge-disjoint Hamilton cycles, and all edges that they do not use join `A` to `B`. The proof is that
of `thm138_main`, with Lemma 4.6.1 applied with the density defect `μ = 1 - (D + 2r) / |A|`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

set_option linter.unusedSectionVars false

universe u

set_option maxHeartbeats 16000000 in
/-- **Memoir §4.7, Steps 5–7**, with explicit constants. -/
theorem approx_main (θ μ₀ : ℝ) (hθ : 0 < θ) (K : ℕ) (hK : 2 ≤ K) (hKe : Even K)
    (p εg η ρ β ε' ε₁ ε₂ ε₃ ε₄ ε₀ : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1 / 16) (hεg : 0 < εg) (hεg' : εg ≤ 1 / 10240)
    (hη0 : 0 ≤ η) (hηε : μ₀ + η ≤ εg ^ 2 / 16) (hμ₀ : 0 ≤ μ₀)
    (hρ : η + 4 * p ≤ ρ / 8) (hρ8 : ρ ≤ 1 / 8) (hρα : ρ ≤ θ)
    (hKp : 384 ≤ εg ^ 2 * p * K)
    (h4 : 0 < ε₄) (h4' : 400 * ε₄ ≤ 1)
    (hγ : 8 * (3 * β + ε' + ε₁ + 20 * K * ε₄) ≤ η)
    (h3 : 0 < ε₃) (h34 : 1000 * ε₃ ≤ ε₄) (h34' : 16 * (K : ℝ) ^ 2 * ε₃ ≤ ε₄)
    (h2 : 0 < ε₂) (h21 : ε₂ ≤ 1) (h23 : 9 * ε₂ ≤ 2 * ε₃ ^ 2)
    (h1 : 0 < ε₁) (h1' : 48000 * ε₁ ≤ 1) (h14 : 1000 * ε₁ ≤ ε₄)
    (hβ : 0 < β) (hε' : 0 ≤ ε') (hβ2 : 4 * (K : ℝ) ^ 2 * β ≤ ε₂ ^ 2)
    (hε'2 : 2048 * (K : ℝ) ^ 6 * ε' ≤ ε₂ ^ 2)
    (hβ1 : 8 * (K : ℝ) ^ 4 * β ≤ ε₁ ^ 2) (hβ1' : (K : ℝ) ^ 2 * β ≤ ε₁)
    (hε'1 : (K : ℝ) ^ 2 * ε' ≤ 5 * ε₁)
    (hβ4 : 400000 * K * β ≤ ε₄) (hβ4' : 6400 * (K : ℝ) ^ 6 * β < ε₄ ^ 2)
    (hnumc : 40 * β / ε₄ + 2 * ε' + 4 * β ≤ ε₄ / 100) (hQc : 80 * β / ε₄ + β ≤ 1 / 640)
    (h0β : 803 * β ≤ ε₀) (hU : 32 * K * (ε' + β + 6 * ε₀) ≤ η)
    (hb1 : 1024 * (K : ℝ) ^ 2 * ε₀ < η) (hb2 : 256 * K * ε₀ ≤ 1) (he₀c : 512 * K * ε₀ ≤ p)
    (hℓc : 16 * K * ε₀ ≤ (p ^ 3 * εg / 32768) ^ 3)
    (hβs : β ≤ 1 / 1400) (hε's : ε' ≤ 1 / 200) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D rs : ℕ) (A A₀ B B₀ : Finset V),
      n₀ ≤ Fintype.card V → IsBiFramework G β ε' K D A A₀ B B₀ → Even D →
      (∀ v ∈ A ∪ B, G.degree v = D + 2 * rs) → (∀ v ∈ A₀ ∪ B₀, G.degree v = D) →
      (2 / 5 : ℝ) * Fintype.card V ≤ D → D + 2 * rs ≤ #A →
      (1 - μ₀) * (#A : ℝ) ≤ (D + 2 * rs : ℕ) → θ * Fintype.card V ≤ 2 * rs →
      ∃ T : Fin (D / 2) → List V,
        (∀ i, (T i).Nodup ∧ (∀ v, v ∈ T i) ∧ CycChain G.Adj (T i)) ∧
        (∀ i j, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v) ∧
        ∀ u v, G.Adj u v → (∀ i, ¬ CycAdj (T i) u v) → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  obtain ⟨Nb, hNb⟩ := lemma_4_3_1.{u} K (by omega) ε₁ ε₂ h1 h2 h21
  obtain ⟨Nc, hNc⟩ := cor_4_3_10.{u} K (by omega) ε₁ ε₂ h1 h2
  obtain ⟨Nd, hNd⟩ := lemma_4_6_1_mu.{u} K (2 * K - 1) (by omega) hKe (by omega) p εg hp hp1 hεg hεg'
  set L : ℝ := 200 * (1 + (K : ℝ) ^ 5) / ε₄ + 2 / β + 128 * K / η + 4096 + 4096 * K / p ^ 2 +
    8 * K / β + 800 * (K : ℝ) ^ 4 / ε₄ + (K : ℝ) ^ 4 / (ε₃ * ε₄) + 1600 * K / ε₄ with hL
  refine ⟨Nb + 4 * Nc + 4 * K * Nd + ⌈L⌉₊, ?_⟩
  intro V _ _ G _ D rs A A₀ B B₀ hnV hBF hDe hdegAB hdeg0 hD25 hDA hDμ hrs
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hnL : L ≤ n := (Nat.le_ceil L).trans (by
    have : ⌈L⌉₊ ≤ Fintype.card V := by omega
    exact Nat.cast_le.2 this)
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hε₀ : 0 < ε₀ := by linarith
  have hηp : 0 < η := lt_of_le_of_lt (by positivity) hb1
  have q1 : 0 ≤ 200 * (1 + (K : ℝ) ^ 5) / ε₄ := by positivity
  have q2 : 0 ≤ 2 / β := by positivity
  have q3 : 0 ≤ 128 * (K : ℝ) / η := by positivity
  have q5 : 0 ≤ 4096 * (K : ℝ) / p ^ 2 := by positivity
  have q6 : 0 ≤ 8 * (K : ℝ) / β := by positivity
  have q7 : 0 ≤ 800 * (K : ℝ) ^ 4 / ε₄ := by positivity
  have q8 : 0 ≤ (K : ℝ) ^ 4 / (ε₃ * ε₄) := by positivity
  have q9 : 0 ≤ 1600 * (K : ℝ) / ε₄ := by positivity
  have hn0 : 0 < n := by linarith
  have hK5 : (0 : ℝ) ≤ (K : ℝ) ^ 5 := by positivity
  have l1 : 200 * (1 + (K : ℝ) ^ 5) ≤ ε₄ * n := by
    have : 200 * (1 + (K : ℝ) ^ 5) / ε₄ ≤ n := by linarith
    have := (div_le_iff₀ h4).1 this; linarith
  have l2 : 2 ≤ β * n := by
    have : 2 / β ≤ n := by linarith
    have := (div_le_iff₀ hβ).1 this; linarith
  have l3 : 128 * (K : ℝ) ≤ η * n := by
    have : 128 * (K : ℝ) / η ≤ n := by linarith
    have := (div_le_iff₀ hηp).1 this; linarith
  have l5 : 4096 * (K : ℝ) ≤ p ^ 2 * n := by
    have : 4096 * (K : ℝ) / p ^ 2 ≤ n := by linarith
    have := (div_le_iff₀ (by positivity)).1 this; linarith
  have l6 : 8 * (K : ℝ) ≤ β * n := by
    have : 8 * (K : ℝ) / β ≤ n := by linarith
    have := (div_le_iff₀ hβ).1 this; linarith
  have l7 : 800 * (K : ℝ) ^ 4 ≤ ε₄ * n := by
    have : 800 * (K : ℝ) ^ 4 / ε₄ ≤ n := by linarith
    have := (div_le_iff₀ h4).1 this; linarith
  have l8 : (K : ℝ) ^ 4 ≤ ε₃ * ε₄ * n := by
    have : (K : ℝ) ^ 4 / (ε₃ * ε₄) ≤ n := by linarith
    have := (div_le_iff₀ (by positivity)).1 this; linarith
  have l9 : 1600 * (K : ℝ) ≤ ε₄ * n := by
    have : 1600 * (K : ℝ) / ε₄ ≤ n := by linarith
    have := (div_le_iff₀ h4).1 this; linarith
  have hNn : Nb + 4 * Nc + 4 * K * Nd ≤ Fintype.card V := by omega
  have hNnR : ((Nb + 4 * Nc + 4 * K * Nd : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hNn
  push_cast at hNnR
  have hNb0 : (0 : ℝ) ≤ Nb := Nat.cast_nonneg _
  have hNc0 : (0 : ℝ) ≤ Nc := Nat.cast_nonneg _
  have hNd0 : (0 : ℝ) ≤ (K : ℝ) * Nd := by positivity
  have hNc' : 4 * (Nc : ℝ) ≤ n := by linarith
  have hNd' : 4 * (K : ℝ) * Nd ≤ n := by linarith
  have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hK42 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hβn := mul_le_mul_of_nonneg_right hβs hn0.le
  have hεg1 : εg ^ 2 ≤ 1 := pow_le_one₀ hεg.le (by linarith)
  have hη12 : η ≤ 1 / 2 := by linarith
  clear_value L
  clear q1 q2 q3 q5 q6 q7 q8 q9 hnL hL
  have hpart := hBF.part
  have hcs := hpart.card_sum
  have hsmall := hBF.small
  have hcAB := hBF.card_eq
  have hcsR : (#A : ℝ) + #A₀ + #B + #B₀ = n := by rw [hndef]; exact_mod_cast hcs
  have hcABR : (#A : ℝ) = #B := by exact_mod_cast hcAB
  have hA0 : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
  have hAhi : (#A : ℝ) ≤ n / 2 := by linarith
  have hDAR : (D : ℝ) + 2 * rs ≤ #A := by exact_mod_cast hDA
  have hrs0 : (0 : ℝ) ≤ rs := Nat.cast_nonneg _
  have hD1lo : n / 200 ≤ (D : ℝ) := by linarith
  have hD1hi : (D : ℝ) ≤ n / 2 := by linarith
  have hdeg (v : V) : G.degree v = D + 2 * rs ∨ G.degree v = D := by
    by_cases h : v ∈ A ∪ B
    · exact Or.inl (hdegAB v h)
    · refine Or.inr (hdeg0 v ?_)
      by_cases h' : v ∈ A ∪ A₀
      · rcases mem_union.1 h' with h' | h'
        · exact absurd (mem_union_left _ h') h
        · exact mem_union_left _ h'
      · have : v ∈ B ∪ B₀ := by rw [← hpart.compl_eq]; exact mem_compl.2 h'
        rcases mem_union.1 this with h' | h'
        · exact absurd (mem_union_right _ h') h
        · exact mem_union_right _ h'
  have hdegG1 : ∀ v, D ≤ G.degree v := fun v => by rcases hdeg v with h | h <;> omega
  have hdegF1 : ∀ v, (2 / 5 : ℝ) * n ≤ G.degree v := fun v =>
    hD25.trans (Nat.cast_le.2 (hdegG1 v))
  have hFA1 := hBF.intA
  have hFB1 := hBF.intB
  -- Step 2: Lemma 4.3.1
  obtain ⟨Acl, Bcl, hP, hFAcl, hFBcl⟩ := hNb G G β ε' D A A₀ B B₀ hBF (by omega) hdegG1
    (by rw [← hndef]; linarith) hβ.le
    (by have : β ≤ (K : ℝ) ^ 2 * β := le_mul_of_one_le_left hβ.le hK2
        linarith) hε' hβ2 hε'2
  set m := #A / K with hmdef
  have hAm : #A = K * m := (Nat.mul_div_cancel' hBF.dvd).symm
  push_cast at hsmall
  have hAlo : n / 4 ≤ (#A : ℝ) := by linarith
  have hAlo' : (1 - β) * n / 2 ≤ (#A : ℝ) := by linarith
  have hAmR : (#A : ℝ) = K * m := by exact_mod_cast hAm
  have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmlo : n / (4 * K) ≤ (m : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith
  have hmhi : (m : ℝ) ≤ n / (2 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hnK : n / K ≤ 4 * m := by rw [div_le_iff₀ hK0]; linarith
  -- Step 3: Corollary 4.3.10
  obtain ⟨c, k, hsplit, hk1, hk2⟩ := exists_k_split K D hK hDe ε₄ h4 (by linarith)
    (by have := mul_le_mul_of_nonneg_left hD1lo h4.le; linarith)
  set tK := K / 2 * c with htK
  set t3 := K ^ 2 * tK with ht3
  set ε₄a : ℝ := k / (10 * D) with hε₄a
  have hD1pos : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD1lo
  have hka : (k : ℝ) = 10 * ε₄a * D := by rw [hε₄a]; field_simp
  have hε₄lo : ε₄ ≤ ε₄a := by rw [hε₄a, le_div_iff₀ (by positivity)]; linarith
  have hε₄hi : ε₄a ≤ 2 * ε₄ := by rw [hε₄a, div_le_iff₀ (by positivity)]; linarith
  have hD1N : (D : ℝ) = 2 * ((K : ℝ) ^ 4 * tK + k) := by rw [hsplit]; push_cast; ring
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have htK0 : (0 : ℝ) ≤ tK := Nat.cast_nonneg _
  obtain ⟨T2, J, hT2, hT2d, hJ, hJT2, hJd, -, hleft⟩ := hNc G G m β ε' ε₃ ε₄a ε₀ D t3 tK k
    A A₀ B B₀ Acl Bcl hBF hP (by omega)
    (by have : (Nc : ℝ) ≤ #A := by linarith
        exact_mod_cast this) le_rfl hdegF1 hFA1 hFB1 hβ.le hε' hβ1 hβ1'
    (by have : β ≤ (K : ℝ) ^ 2 * β := le_mul_of_one_le_left hβ.le hK2
        linarith) hε'1 h1' h23 h3 (h34.trans hε₄lo) (h34'.trans hε₄lo) (by linarith)
    (h14.trans hε₄lo) (by linarith) (by linarith) (by linarith)
    (by have := mul_le_mul_of_nonneg_right hε₄lo hn0.le; linarith)
    (by have := mul_le_mul_of_nonneg_right hε₄lo hn0.le; linarith)
    (by have := mul_le_mul_of_nonneg_right hε₄lo (show 0 ≤ ε₃ * n by positivity); linarith)
    (by have a := mul_le_mul_of_nonneg_right hβ4 hn0.le
        have b := mul_le_mul_of_nonneg_left hD1lo h4.le
        have c := mul_le_mul_of_nonneg_right hε₄lo hD1pos.le
        linarith)
    (by have b := mul_le_mul_of_nonneg_left hD1lo h4.le
        have c := mul_le_mul_of_nonneg_right hε₄lo hD1pos.le
        linarith)
    (by have := mul_le_mul_of_nonneg_right h0β hn0.le; linarith)
    (by have e : (1 - 20 * ε₄a) * D = D - 2 * k := by rw [hka]; ring
        rw [e, eq_div_iff (by positivity), ht3]
        push_cast
        rw [hD1N]
        ring) rfl hka
    (by rw [hsplit, ht3]; ring)
    (by have key := num_tsplit β n D ε₄ ε₄a ((K : ℝ) ^ 2) tK hβ hn0 (by positivity) htK0
          (by have e : 2 * ((K : ℝ) ^ 2) ^ 2 * tK = 2 * (K : ℝ) ^ 4 * tK := by ring
              rw [e]; linarith) hD1lo h4 hε₄lo
          (by have e : ((K : ℝ) ^ 2) ^ 3 = (K : ℝ) ^ 6 := by ring
              rw [e]; exact hβ4')
        have e1 : ((t3 : ℕ) : ℝ) = (K : ℝ) ^ 2 * tK := by rw [ht3]; push_cast; ring
        have e2 : (4 * ((K : ℝ) ^ 2) ^ 2) = 4 * (K : ℝ) ^ 4 := by ring
        rw [e1, ← e2]; exact key)
    (num_hnum β ε' n D ε₄ ε₄a k hβ.le hε' hn0 h4 hε₄lo hD1lo hka hnumc (by linarith))
    (num_hQ β n ε₄ k #A hβ.le hn0 h4 (num_k_lo n D ε₄ ε₄a k hn0 h4 hε₄lo hD1lo hka) hQc
      (by linarith) hAlo)
  have hT2nd : ∀ j < k, (T2 j).Nodup := fun j hj => (hT2 j hj).1
  set F2 := delCyc G T2 k with hF2
  -- Step 4: Lemma 4.6.1
  set J46 : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → Finset (List V) :=
    fun s => J s.2.1 (finProdFinEquiv (s.1, s.2.2)) with hJ46
  have hBnA : ∀ v ∈ B, v ∉ A := by
    intro v hv hvA
    have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.compl_eq]; exact mem_union_left _ hv
    exact (mem_compl.1 this) (mem_union_left _ hvA)
  have hAcl : ∀ i, Acl i ⊆ A := fun i v hv => by
    rw [← hP.unionA]; exact mem_biUnion.2 ⟨i, mem_univ _, hv⟩
  have hBcl : ∀ i, Bcl i ⊆ B := fun i v hv => by
    rw [← hP.unionB]; exact mem_biUnion.2 ⟨i, mem_univ _, hv⟩
  have hJ46 : ∀ s, IsPathSys F2.Adj (J46 s) ∧
      IsBES A A₀ B B₀ Acl Bcl s.2.1.1 s.2.1.2.1 s.2.1.2.2.1 s.2.1.2.2.2 ε₀ (J46 s) := fun s =>
    ⟨(hJ _ _).1.mono_used fun u v h hp =>
      ⟨h, fun ⟨i, hi, hc⟩ => hJT2 _ _ i hi u v hp hc⟩, (hJ _ _).2⟩
  have hJ46d : ∀ s s', s ≠ s' → ∀ u v, psAdj (J46 s) u v → ¬ psAdj (J46 s') u v := by
    intro s s' hss u v h h'
    refine hJd _ _ _ _ (fun e => hss ?_) u v h h'
    simp only [Prod.mk.injEq] at e
    have e2 := finProdFinEquiv.injective e.2
    simp only [Prod.mk.injEq] at e2
    exact Prod.ext e2.1 (Prod.ext e.1 e2.2)
  set s : ℝ := (D + 2 * rs : ℝ) / K with hs
  set μ : ℝ := 1 - (D + 2 * rs : ℝ) / #A with hμ
  have hApos : (0 : ℝ) < #A := by linarith
  have hμm : (1 - μ) * m = s := by
    have hm1 : (0 : ℝ) < m := by
      by_contra h
      have : (m : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      rw [hAmR, this, mul_zero] at hApos
      exact lt_irrefl _ hApos
    rw [hμ, hs, hAmR]
    field_simp
    ring
  have hμ0 : 0 ≤ μ := by
    rw [hμ, sub_nonneg, div_le_one hApos]
    exact hDAR
  have hμ1 : μ ≤ μ₀ := by
    have h : (1 - μ₀) ≤ (D + 2 * rs : ℝ) / #A := by
      rw [le_div_iff₀ hApos]
      push_cast at hDμ
      exact hDμ
    rw [hμ]
    linarith
  set δ := ⌈s - (3 * β + ε' + ε₁ + 20 * K * ε₄) * n / K⌉₊ with hδdef
  set Δ := ⌊s + ε₁ * n / K⌋₊ with hΔdef
  have hkk : (2 * k : ℝ) ≤ 20 * ε₄ * n := by
    have := mul_le_mul_of_nonneg_left hD1hi h4.le
    linarith
  -- degrees into a cluster of the other side
  have hcl (X Y Y₀ : Finset V) (Ycl : Finset V) (u : V) (hu : u ∈ A ∪ B)
      (hcov : ∀ w, w ∈ X ∨ w ∈ Y ∨ w ∈ Y₀) (hX : (neighboursIn G X u : ℝ) ≤ ε' * n)
      (hY₀ : (#Y₀ : ℝ) ≤ β * n)
      (hY : |(neighboursIn G Ycl u : ℝ) - neighboursIn G Y u / K| ≤ ε₁ * n / K) :
      δ ≤ #(Ycl.filter (F2.Adj u ·)) ∧ #(Ycl.filter (F2.Adj u ·)) ≤ Δ := by
    have k1 := card_filter_delCyc_ge G hT2nd Ycl u
    rw [← neighboursIn_eq_card_filter_adj] at k1
    obtain ⟨k2, k2'⟩ := abs_le.1 hY
    have k3 := degree_le_split G X Y Y₀ hcov u
    have k4 : (neighboursIn G Y u : ℝ) ≤ D + 2 * rs := by
      have : neighboursIn G Y u ≤ G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact card_filter_le _ _
      rw [hdegAB u hu] at this
      exact_mod_cast this
    have k3R : (D + 2 * rs : ℝ) ≤ neighboursIn G X u + neighboursIn G Y u + #Y₀ := by
      rw [hdegAB u hu] at k3
      exact_mod_cast k3
    constructor
    · refine Nat.ceil_le.2 ?_
      have k1R : (neighboursIn G Ycl u : ℝ) ≤ #(Ycl.filter (F2.Adj u ·)) + 2 * k := by
        exact_mod_cast k1
      have hX' : (D + 2 * rs : ℝ) - (3 * β + ε') * n ≤ (neighboursIn G Y u : ℝ) := by
        have : 0 ≤ β * n := mul_nonneg hβ.le hn0.le
        linarith
      have hdiv := div_le_div_of_nonneg_right hX' hK0.le
      have e1 : s - (3 * β + ε' + ε₁ + 20 * K * ε₄) * n / K =
          ((D + 2 * rs : ℝ) - (3 * β + ε') * n) / K - ε₁ * n / K - 20 * ε₄ * n := by
        rw [hs]
        field_simp
        ring
      rw [e1]
      linarith
    · refine Nat.le_floor ?_
      have k5 : #(Ycl.filter (F2.Adj u ·)) ≤ neighboursIn G Ycl u := by
        rw [neighboursIn_eq_card_filter_adj]
        exact card_le_card fun w hw => mem_filter.2 ⟨(mem_filter.1 hw).1, (mem_filter.1 hw).2.1⟩
      have hdiv := div_le_div_of_nonneg_right k4 hK0.le
      have k5R : (#(Ycl.filter (F2.Adj u ·)) : ℝ) ≤ neighboursIn G Ycl u := Nat.cast_le.2 k5
      have e : s = (D + 2 * rs : ℝ) / K := hs
      rw [e]
      linarith
  have hclA (a b : Fin K) (u : V) (hu : u ∈ Acl a) :
      δ ≤ #((Bcl b).filter (F2.Adj u ·)) ∧ #((Bcl b).filter (F2.Adj u ·)) ≤ Δ :=
    hcl (A ∪ A₀) B B₀ (Bcl b) u (mem_union_left _ (hAcl a hu)) (fun w => by
      by_cases h : w ∈ A ∪ A₀
      · exact Or.inl h
      · have : w ∈ B ∪ B₀ := by rw [← hpart.compl_eq]; exact mem_compl.2 h
        rcases mem_union.1 this with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')) (hFA1 u (hAcl a hu)) (by linarith) (hFBcl u b)
  have hclB (a b : Fin K) (w : V) (hw : w ∈ Bcl b) :
      δ ≤ #((Acl a).filter (F2.Adj · w)) ∧ #((Acl a).filter (F2.Adj · w)) ≤ Δ := by
    have e : (Acl a).filter (F2.Adj · w) = (Acl a).filter (F2.Adj w ·) :=
      filter_congr fun x _ => ⟨fun h => h.symm, fun h => h.symm⟩
    rw [e]
    exact hcl (B ∪ B₀) A A₀ (Acl a) w (mem_union_right _ (hBcl b hw)) (fun x => by
      by_cases h : x ∈ B ∪ B₀
      · exact Or.inl h
      · have : x ∈ A ∪ A₀ := by
          by_contra h'
          exact h (by rw [← hpart.compl_eq]; exact mem_compl.2 h')
        rcases mem_union.1 this with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')) (hFB1 w (hBcl b hw)) (by linarith) (hFAcl w a)
  set U₁ := ⌊(ε' + β) * n⌋₊ with hU₁
  set ℓ := ⌊2 * ε₀ * n⌋₊ with hℓ
  set r46 := ⌊η * m / 4⌋₊ with hr46
  have hJG1 : ∀ s u w, psAdj (J46 s) u w → G.Adj u w := fun s u w h =>
    psAdj_rel (hJ _ _).1 (fun a b h => h.symm) h
  have hd : ∀ v ∈ A ∪ B, #(univ.filter fun s => ∃ w, psAdj (J46 s) v w) ≤ U₁ := by
    intro v hv
    refine Nat.le_floor ?_
    rcases mem_union.1 hv with hvA | hvB
    · have k := card_cover_le G J46 hJG1 hJ46d Bᶜ v (fun s w h => by
        refine mem_compl.2 fun hwB => ?_
        rcases (hJ46 s).2.edgesAB v w h hv (mem_union_right _ hwB) with
          ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hBnA w hwB (hAcl _ h2)
        · exact hBnA w hwB (hAcl _ h2)
        · exact hBnA v (hBcl _ h1) hvA
        · exact hBnA v (hBcl _ h1) hvA)
      have k2 : #((Bᶜ).filter (G.Adj v ·)) ≤ neighboursIn G (A ∪ A₀) v + #B₀ := by
        rw [neighboursIn_eq_card_filter_adj (G := G)]
        refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
        rw [mem_filter, mem_compl] at hw
        by_cases h : w ∈ A ∪ A₀
        · exact mem_union_left _ (mem_filter.2 ⟨h, hw.2⟩)
        · have : w ∈ B ∪ B₀ := by rw [← hpart.compl_eq]; exact mem_compl.2 h
          rcases mem_union.1 this with h' | h'
          · exact absurd h' hw.1
          · exact mem_union_right _ h'
      have k3 := hBF.intA v hvA
      have kR : (#(univ.filter fun s => ∃ w, psAdj (J46 s) v w) : ℝ) ≤
          neighboursIn G (A ∪ A₀) v + #B₀ := by exact_mod_cast k.trans k2
      linarith
    · have k := card_cover_le G J46 hJG1 hJ46d Aᶜ v (fun s w h => by
        refine mem_compl.2 fun hwA => ?_
        rcases (hJ46 s).2.edgesAB v w h hv (mem_union_left _ hwA) with
          ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
        · exact hBnA v hvB (hAcl _ h1)
        · exact hBnA v hvB (hAcl _ h1)
        · exact hBnA w (hBcl _ h2) hwA
        · exact hBnA w (hBcl _ h2) hwA)
      have k2 : #((Aᶜ).filter (G.Adj v ·)) ≤ neighboursIn G (B ∪ B₀) v + #A₀ := by
        rw [neighboursIn_eq_card_filter_adj (G := G)]
        refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
        rw [mem_filter, mem_compl] at hw
        by_cases h : w ∈ B ∪ B₀
        · exact mem_union_left _ (mem_filter.2 ⟨h, hw.2⟩)
        · have : w ∈ A ∪ A₀ := by
            by_contra h'
            exact h (by rw [← hpart.compl_eq]; exact mem_compl.2 h')
          rcases mem_union.1 this with h' | h'
          · exact absurd h' hw.1
          · exact mem_union_right _ h'
      have k3 := hBF.intB v hvB
      have kR : (#(univ.filter fun s => ∃ w, psAdj (J46 s) v w) : ℝ) ≤
          neighboursIn G (B ∪ B₀) v + #A₀ := by exact_mod_cast k.trans k2
      linarith
  have hℓs : ∀ s, #(univ.filter fun v => ∃ w, psAdj (J46 s) v w) ≤ ℓ := by
    intro s
    refine Nat.le_floor ?_
    have k1 := card_psAdj_verts_le (hJ46 s).1
    have k2 := (hJ46 s).2.small
    have k3 : (#(univ.filter fun v => ∃ w, psAdj (J46 s) v w) : ℝ) ≤
        2 * #(orientPairs (psGraph (J46 s)) univ) := by exact_mod_cast k1
    linarith
  -- numerical facts for Lemma 4.6.1
  have hγ0 : 0 ≤ 3 * β + ε' + ε₁ + 20 * K * ε₄ := by
    have : 0 ≤ (K : ℝ) * ε₄ := by positivity
    linarith
  have hγm : (3 * β + ε' + ε₁ + 20 * K * ε₄) * n / K ≤ η * m / 2 := by
    calc (3 * β + ε' + ε₁ + 20 * K * ε₄) * n / K
        = (3 * β + ε' + ε₁ + 20 * K * ε₄) * (n / K) := by ring
      _ ≤ (3 * β + ε' + ε₁ + 20 * K * ε₄) * (4 * m) := mul_le_mul_of_nonneg_left hnK hγ0
      _ ≤ η * m / 2 := by
        have := mul_le_mul_of_nonneg_right hγ hm0'; linarith
  have hδlo : (1 - μ) * m - η * m / 2 ≤ δ := by
    have := Nat.le_ceil (s - (3 * β + ε' + ε₁ + 20 * K * ε₄) * n / K)
    rw [← hδdef] at this
    rw [hμm]
    linarith
  have hΔhi : (Δ : ℝ) ≤ (1 - μ + η) * m := by
    have h₁ : 0 ≤ s + ε₁ * n / K := by positivity
    have h₂ : (Δ : ℝ) ≤ s + ε₁ * n / K := Nat.floor_le h₁
    have h₃ : ε₁ * n / K ≤ (3 * β + ε' + ε₁ + 20 * K * ε₄) * n / K := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hn0.le) hK0.le
      have : 0 ≤ (K : ℝ) * ε₄ := by positivity
      linarith
    have h₄ : 0 ≤ η * m := mul_nonneg hη0 hm0'
    rw [add_mul, hμm]
    linarith
  have hμηm : (μ + η) * m ≤ m / 16 := by
    have : μ + η ≤ 1 / 16 := by linarith
    have := mul_le_mul_of_nonneg_right this hm0'
    linarith
  have hr46hi : (r46 : ℝ) ≤ η * m / 4 :=
    Nat.floor_le (div_nonneg (mul_nonneg hη0 hm0') (by norm_num))
  have hr46lo : η * m / 4 - 1 < r46 := Nat.sub_one_lt_floor _
  have hηm : 32 ≤ η * m := by
    have a := mul_le_mul_of_nonneg_left hmlo hη0
    have b : 32 ≤ η * n / (4 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : η * (n / (4 * K)) = η * n / (4 * K) := by ring
    linarith
  have hr46lo' : η * m / 8 ≤ r46 := by linarith
  have hU₁hi : (U₁ : ℝ) ≤ (ε' + β) * n := Nat.floor_le (by positivity)
  have hℓhi : (ℓ : ℝ) ≤ 2 * ε₀ * n := Nat.floor_le (by positivity)
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hηm1 : η * m ≤ m / 2 := by have := mul_nonneg hμ0 hm0'; linarith
  have h2rδ : 2 * r46 ≤ δ := by
    have : (2 * r46 : ℝ) ≤ δ := by linarith [mul_nonneg hη0 hm0']
    exact_mod_cast this
  have hKcN : K * c = 2 * tK := by
    rw [htK, ← mul_assoc, Nat.two_mul_div_two_of_even hKe]
  have hKcR : (K : ℝ) * c = 2 * tK := by exact_mod_cast hKcN
  have hX : (K : ℝ) ^ 3 * tK ≤ m := by
    have a : (K : ℝ) * ((K : ℝ) ^ 3 * tK) ≤ K * m := by
      have e : (K : ℝ) * ((K : ℝ) ^ 3 * tK) = (K : ℝ) ^ 4 * tK := by ring
      rw [e]; linarith
    exact le_of_mul_le_mul_left a hK0
  have h12 : ((12 * K ^ 3 * c : ℕ) : ℝ) ≤ εg ^ 2 * p * m / 16 := by
    have e : ((12 * K ^ 3 * c : ℕ) : ℝ) = 24 * (K : ℝ) ^ 2 * tK := by
      push_cast
      rw [show (12 : ℝ) * (K : ℝ) ^ 3 * c = 12 * (K : ℝ) ^ 2 * (K * c) by ring, hKcR]; ring
    rw [e]
    have a : 384 * (K : ℝ) ^ 3 * tK ≤ εg ^ 2 * p * K * m := by
      have := mul_le_mul_of_nonneg_right hKp hm0'
      have e : 384 * (K : ℝ) ^ 3 * tK = 384 * ((K : ℝ) ^ 3 * tK) := by ring
      rw [e]; linarith
    have b : (K : ℝ) * (24 * (K : ℝ) ^ 2 * tK) ≤ K * (εg ^ 2 * p * m / 16) := by
      have e1 : (K : ℝ) * (24 * (K : ℝ) ^ 2 * tK) = 24 * (K : ℝ) ^ 3 * tK := by ring
      have e2 : (K : ℝ) * (εg ^ 2 * p * m / 16) = εg ^ 2 * p * K * m / 16 := by ring
      rw [e1, e2]; linarith
    exact le_of_mul_le_mul_left b hK0
  have hp2m : 1024 ≤ p ^ 2 * m := by
    have a := mul_le_mul_of_nonneg_left hmlo (sq_nonneg p)
    have b : 1024 ≤ p ^ 2 * n / (4 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : p ^ 2 * (n / (4 * K)) = p ^ 2 * n / (4 * K) := by ring
    linarith
  have hpm : 2 ≤ p * m := by
    have a := mul_le_mul_of_nonneg_right hp1 (mul_nonneg hp.le hm0')
    have e : p * (p * m) = p ^ 2 * m := by ring
    rw [e] at a; linarith
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmlo
  obtain ⟨T3, hT3, hT3d⟩ := hNd F2 c m r46 δ Δ ℓ U₁ μ η ρ ε₀ β A A₀ B B₀ Acl Bcl J46 hpart hcAB hP.part
    hP.unionA hP.unionB
    (by have : (Nd : ℝ) ≤ m := by
          have : (Nd : ℝ) ≤ n / (4 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        exact_mod_cast this) (fun a b u hu => (hclA a b u hu).1)
    (fun a b w hw => (hclB a b w hw).1) (fun a b u hu => (hclA a b u hu).2)
    (fun a b w hw => (hclB a b w hw).2) hJ46 hJ46d hd hℓs
    (by have : (m : ℝ) + 4 * r46 ≤ 2 * δ := by linarith
        exact_mod_cast this)
    (by have b : (ε' + β + 6 * ε₀) * n ≤ η * n / (32 * K) := by
          rw [le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right hU hn0.le
          linarith
        have c : η * n / (16 * K) ≤ η * m / 4 := by
          have := mul_le_mul_of_nonneg_left hmlo hη0
          have e : η * n / (16 * K) = η * (n / (4 * K)) / 4 := by ring
          linarith
        have d : 4 ≤ η * n / (32 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
        have e : η * n / (16 * K) = 2 * (η * n / (32 * K)) := by ring
        have : ((U₁ + 3 * ℓ : ℕ) : ℝ) < r46 := by push_cast; linarith
        exact_mod_cast this)
    (by have hQ : ((K / 2 * (K ^ 4 * c) : ℕ) : ℝ) ≤ n / 4 := by
          have e : K / 2 * (K ^ 4 * c) = K ^ 4 * tK := by rw [htK]; ring
          rw [e]; push_cast; linarith
        have := num_bal (r46 : ℝ) m ℓ ((K / 2 * (K ^ 4 * c) : ℕ) : ℝ) n K ε₀ η hn0 hK0 hε₀.le
          hℓ0 hℓhi (Nat.cast_nonneg _) hQ hmlo hr46lo' hb1 hb2
        exact_mod_cast this)
    h2rδ hμ0 hη0
    (by rw [Nat.cast_sub h2rδ]; push_cast; linarith) hΔhi (by linarith) h12
    (by have a : 8 * ε₀ * n * (64 * K) ≤ p * n := by
          have := mul_le_mul_of_nonneg_right he₀c hn0.le; linarith
        have b : 8 * ε₀ * n ≤ p * n / (64 * K) := by rw [le_div_iff₀ (by positivity)]; exact a
        have c : p * n / (64 * K) ≤ p * m / 16 := by
          have := mul_le_mul_of_nonneg_left hmlo hp.le
          have e : p * n / (64 * K) = p * (n / (4 * K)) / 16 := by ring
          linarith
        push_cast; linarith)
    (by have a : (2 * ((12 * K ^ 3 * c : ℕ) : ℝ) + 2) / m ≤ p / 8 + p := by
          rw [div_le_iff₀ hm0]
          have := mul_le_mul_of_nonneg_right hεg1 (mul_nonneg hp.le hm0')
          linarith
        linarith) hρ8
    (by have hρ0 : 0 ≤ ρ := by linarith
        have a1 : ρ * #A ≤ 2 * rs := by
          have k1 := mul_le_mul hρα (hAhi.trans (by linarith : n / 2 ≤ n)) hApos.le hθ.le
          linarith
        have a2 : (D : ℝ) + 2 * rs = (1 - μ) * m * K := by
          rw [hμm, hs, div_mul_cancel₀ _ hK0.ne']
        have a3 : (K : ℝ) * ((K : ℝ) ^ 4 * c) ≤ K * ((1 - μ - ρ) * m) := by
          have e : (K : ℝ) * ((K : ℝ) ^ 4 * c) = 2 * (K : ℝ) ^ 4 * tK := by
            rw [show (K : ℝ) * ((K : ℝ) ^ 4 * c) = (K : ℝ) ^ 4 * (K * c) by ring, hKcR]; ring
          have e' : (K : ℝ) * ((1 - μ - ρ) * m) = (1 - μ) * m * K - ρ * (K * m) := by ring
          rw [e, e', ← a2, ← hAmR]
          linarith
        have := le_of_mul_le_mul_left a3 hK0
        push_cast; exact this)
    (by rw [div_le_iff₀ (by positivity)]; linarith)
    (by have b := mul_le_mul_of_nonneg_right hℓc hn0.le
        have c := mul_le_mul_of_nonneg_left hmlo
          (show (0 : ℝ) ≤ (p ^ 3 * εg / 32768) ^ 3 by positivity)
        have d : 2 * ε₀ * n ≤ (p ^ 3 * εg / 32768) ^ 3 * (n / (4 * K)) / 2 := by
          rw [show (p ^ 3 * εg / 32768) ^ 3 * (n / (4 * K)) / 2 =
            (p ^ 3 * εg / 32768) ^ 3 * n / 2 / (4 * K) by ring, le_div_iff₀ (by positivity)]
          linarith
        linarith)
  -- the `D / 2` cycles
  have hcard : Fintype.card (Fin k ⊕
      (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c)) = D / 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have e : K / 2 * (K * (K * (K * K)) * c) = K ^ 4 * tK := by rw [htK]; ring
    omega
  let T : Fin k ⊕ (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c) → List V :=
    Sum.elim (fun i => T2 i) T3
  have hT : ∀ i, (T i).Nodup ∧ (∀ v, v ∈ T i) ∧ CycChain G.Adj (T i) := by
    rintro (i | s)
    · exact hT2 i i.2
    · exact ⟨(hT3 s).1, (hT3 s).2.1, cycChain_imp' (fun a b h => h.1) (hT3 s).2.2.1⟩
  have hTd : ∀ i j, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v := by
    rintro (i | s) (i' | s') hne u v h h'
    · exact hT2d i i.2 i' i'.2 (fun e => hne (congrArg Sum.inl (Fin.ext e))) u v h h'
    · exact ((hT3 s').2.2.1.cycAdj_le (fun a b h => h.symm) h').2 ⟨i, i.2, h⟩
    · exact ((hT3 s).2.2.1.cycAdj_le (fun a b h => h.symm) h).2 ⟨i', i'.2, h'⟩
    · exact hT3d s s' (fun e => hne (by rw [e])) u v h h'
  let eq := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => T (eq i), fun i => hT _, fun i j hij => hTd _ _ (eq.injective.ne hij), ?_⟩
  intro u v huv hnot
  have hnot' (i) : ¬ CycAdj (T i) u v := by
    have : ¬ CycAdj (T (eq (eq.symm i))) u v := hnot (eq.symm i)
    rwa [Equiv.apply_symm_apply] at this
  refine hleft u v huv (fun τ z h => ?_) (fun i hi => hnot' (.inl ⟨i, hi⟩))
  obtain ⟨⟨j, w⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨q, hq, hi⟩ := h
  have hmem := (hT3 (j, τ, w)).2.2.2 q hq
  have key {a b : V} (h : [a, b] <:+: q) : CycAdj (T3 (j, τ, w)) a b := by
    rcases hmem with h' | h'
    · exact cycAdj_of_pair_infix (h.trans h')
    · refine (cycAdj_of_pair_infix (u := b) (v := a) (List.IsInfix.trans ?_ h')).symm
      have := List.reverse_infix.mpr h
      simpa using this
  rcases hi with hi | hi
  · exact hnot' (.inr (j, τ, w)) (key hi)
  · exact hnot' (.inr (j, τ, w)) (key hi).symm

end CKLOT
