/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipTheorem138

/-!
# Localized balanced exceptional systems in a bi-framework (memoir §4.7, Steps 2–3)

`exists_loc_bes_family`: in a bi-framework with sufficiently small constants there are a `K`-partition
and, for every `4`-tuple of clusters, at least `n / (10 K⁴)` balanced exceptional systems localized
in these clusters, all of them edge-disjoint. This is Lemma 4.3.1 and Corollary 4.3.10 with the
constants of `theorem138`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

set_option linter.unusedSectionVars false

universe u

set_option maxHeartbeats 8000000 in
theorem bes_main (K : ℕ) (hK : 2 ≤ K) (hKe : Even K)
    (β ε' ε₁ ε₂ ε₃ ε₄ ε₀ : ℝ)
    (h4 : 0 < ε₄) (h4' : 400 * ε₄ ≤ 1)
    (h3 : 0 < ε₃) (h34 : 1000 * ε₃ ≤ ε₄) (h34' : 16 * (K : ℝ) ^ 2 * ε₃ ≤ ε₄)
    (h2 : 0 < ε₂) (h21 : ε₂ ≤ 1) (h23 : 9 * ε₂ ≤ 2 * ε₃ ^ 2)
    (h1 : 0 < ε₁) (h1' : 48000 * ε₁ ≤ 1) (h14 : 1000 * ε₁ ≤ ε₄)
    (hβ : 0 < β) (hε' : 0 ≤ ε') (hβ2 : 4 * (K : ℝ) ^ 2 * β ≤ ε₂ ^ 2)
    (hε'2 : 2048 * (K : ℝ) ^ 6 * ε' ≤ ε₂ ^ 2)
    (hβ1 : 8 * (K : ℝ) ^ 4 * β ≤ ε₁ ^ 2) (hβ1' : (K : ℝ) ^ 2 * β ≤ ε₁)
    (hε'1 : (K : ℝ) ^ 2 * ε' ≤ 5 * ε₁)
    (hβ4 : 400000 * K * β ≤ ε₄) (hβ4' : 6400 * (K : ℝ) ^ 6 * β < ε₄ ^ 2)
    (hnumc : 40 * β / ε₄ + 2 * ε' + 4 * β ≤ ε₄ / 100) (hQc : 80 * β / ε₄ + β ≤ 1 / 640)
    (h0β : 803 * β ≤ ε₀) (hβs : β ≤ 1 / 1400) (hε's : ε' ≤ 1 / 200) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (A A₀ B B₀ : Finset V),
      n₀ ≤ Fintype.card V → IsBiFramework G β ε' K D A A₀ B B₀ → Even D →
      (∀ v, D ≤ G.degree v) → (2 / 5 : ℝ) * Fintype.card V ≤ D → (D : ℝ) ≤ Fintype.card V →
      ∃ (Acl Bcl : Fin K → Finset V) (tK : ℕ)
        (J : Fin K × Fin K × Fin K × Fin K → Fin tK → Finset (List V)),
        IsKMPartition K (#A / K) β A₀ B₀ Acl Bcl ∧ clusterUnion Acl = A ∧ clusterUnion Bcl = B ∧
        (∀ τ z, IsPathSys G.Adj (J τ z) ∧
          IsBES A A₀ B B₀ Acl Bcl τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 ε₀ (J τ z)) ∧
        (∀ τ z τ' z', (τ, z) ≠ (τ', z') → ∀ u v, psAdj (J τ z) u v → ¬ psAdj (J τ' z') u v) ∧
        (Fintype.card V : ℝ) ≤ 10 * ((K : ℝ) ^ 4 * tK) := by
  obtain ⟨Nb, hNb⟩ := lemma_4_3_1.{u} K (by omega) ε₁ ε₂ h1 h2 h21
  obtain ⟨Nc, hNc⟩ := cor_4_3_10.{u} K (by omega) ε₁ ε₂ h1 h2
  set L : ℝ := 200 * (1 + (K : ℝ) ^ 5) / ε₄ + 2 / β + 4096 +
    8 * K / β + 800 * (K : ℝ) ^ 4 / ε₄ + (K : ℝ) ^ 4 / (ε₃ * ε₄) + 1600 * K / ε₄ with hL
  refine ⟨Nb + 4 * Nc + ⌈L⌉₊, ?_⟩
  intro V _ _ G _ D A A₀ B B₀ hnV hBF hDe hdegG1 hD25 hD1hi
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hnL : L ≤ n := (Nat.le_ceil L).trans (by
    have : ⌈L⌉₊ ≤ Fintype.card V := by omega
    exact Nat.cast_le.2 this)
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hε₀ : 0 < ε₀ := by linarith
  have q1 : 0 ≤ 200 * (1 + (K : ℝ) ^ 5) / ε₄ := by positivity
  have q2 : 0 ≤ 2 / β := by positivity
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
  have hNn : Nb + 4 * Nc ≤ Fintype.card V := by omega
  have hNnR : ((Nb + 4 * Nc : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hNn
  push_cast at hNnR
  have hNb0 : (0 : ℝ) ≤ Nb := Nat.cast_nonneg _
  have hNc0 : (0 : ℝ) ≤ Nc := Nat.cast_nonneg _
  have hNc' : 4 * (Nc : ℝ) ≤ n := by linarith
  have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hK42 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hβn := mul_le_mul_of_nonneg_right hβs hn0.le
  clear_value L
  clear q1 q2 q6 q7 q8 q9 hnL hL
  have hpart := hBF.part
  have hcs := hpart.card_sum
  have hsmall := hBF.small
  have hcAB := hBF.card_eq
  have hcsR : (#A : ℝ) + #A₀ + #B + #B₀ = n := by rw [hndef]; exact_mod_cast hcs
  have hcABR : (#A : ℝ) = #B := by exact_mod_cast hcAB
  have hA0 : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
  have hAhi : (#A : ℝ) ≤ n / 2 := by linarith
  have hD1lo : n / 200 ≤ (D : ℝ) := by linarith
  have hdegF1 : ∀ v, (2 / 5 : ℝ) * n ≤ G.degree v := fun v =>
    hD25.trans (Nat.cast_le.2 (hdegG1 v))
  have hFA1 := hBF.intA
  have hFB1 := hBF.intB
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
  refine ⟨Acl, Bcl, tK, J, hP.part, hP.unionA, hP.unionB, hJ, hJd, ?_⟩
  have h₁ : ε₄ * D ≤ 1 / 400 * D := mul_le_mul_of_nonneg_right (by linarith) hD1pos.le
  linarith

set_option maxHeartbeats 4000000 in
theorem exists_loc_bes_family (K : ℕ) (hK2 : 2 ≤ K) (hKe : Even K) (θ₀ : ℝ) (hθ₀ : 0 < θ₀) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 10000000000000 ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (A A₀ B B₀ : Finset V),
      n₀ ≤ Fintype.card V → IsBiFramework G β β K D A A₀ B B₀ → Even D →
      (∀ v, D ≤ G.degree v) → (2 / 5 : ℝ) * Fintype.card V ≤ D → (D : ℝ) ≤ Fintype.card V →
      ∃ (Acl Bcl : Fin K → Finset V) (tK : ℕ)
        (J : Fin K × Fin K × Fin K × Fin K → Fin tK → Finset (List V)),
        IsKMPartition K (#A / K) β A₀ B₀ Acl Bcl ∧ clusterUnion Acl = A ∧ clusterUnion Bcl = B ∧
        (∀ τ z, IsPathSys G.Adj (J τ z) ∧
          IsBES A A₀ B B₀ Acl Bcl τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 θ₀ (J τ z)) ∧
        (∀ τ z τ' z', (τ, z) ≠ (τ', z') → ∀ u v, psAdj (J τ z) u v → ¬ psAdj (J τ' z') u v) ∧
        (Fintype.card V : ℝ) ≤ 10 * ((K : ℝ) ^ 4 * tK) := by
  set α₀ := min θ₀ (1 / 8) with hα₀
  have hα₀0 : 0 < α₀ := lt_min hθ₀ (by norm_num)
  have hα₀8 : α₀ ≤ 1 / 8 := min_le_right _ _
  have hα₀α : α₀ ≤ θ₀ := min_le_left _ _
  set εg : ℝ := 1 / 10240 with hεg
  set p : ℝ := α₀ / 1000 with hp
  set ρ : ℝ := α₀ / 2 with hρ
  set η : ℝ := εg ^ 2 * α₀ / 16 with hη
  set θ : ℝ := (p ^ 3 * εg / 32768) ^ 3 with hθ
  set kq : ℝ := 1 / (1000 * (K : ℝ)) with hkq
  set k3 : ℝ := 1 / (16000 * (K : ℝ) ^ 2) with hk3
  set lam : ℝ := 1 / (1000000 * (K : ℝ) ^ 2) with hlam
  set kap : ℝ := 1 / (100000000 * (K : ℝ) ^ 6) with hkap
  set ε₄ : ℝ := η * kq with hε₄
  set ε₃ : ℝ := ε₄ * k3 with hε₃
  set ε₂ : ℝ := 2 * ε₃ ^ 2 / 9 with hε₂
  set ε₁ : ℝ := ε₄ / 1000 with hε₁
  set ε₀ : ℝ := η * θ * p * lam with hε₀
  set β : ℝ := ε₀ * ε₂ ^ 2 * ε₄ ^ 2 * kap with hβ
  -- basic facts
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hK0 : (0 : ℝ) < K := by linarith
  have hεg0 : 0 < εg := by norm_num [hεg]
  have hεg1 : εg ≤ 1 := by norm_num [hεg]
  have hεg2 : εg ^ 2 ≤ 1 / 100000000 := by norm_num [hεg]
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 / 8000 := by rw [hp]; linarith
  have hη0 : 0 < η := by positivity
  have hηa : η ≤ α₀ / 1000000000 := by
    rw [hη]
    have := mul_le_mul_of_nonneg_right hεg2 hα₀0.le
    linarith
  have hη1 : η ≤ 1 / 1000000000 := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    have b : p ^ 3 ≤ 1 := pow_le_one₀ hp0.le (by linarith)
    have c : p ^ 3 * εg ≤ 1 := mul_le_one₀ b hεg0.le hεg1
    have d : (0 : ℝ) ≤ p ^ 3 * εg := by positivity
    have a : p ^ 3 * εg / 32768 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    exact pow_le_one₀ (by positivity) a
  have hKkq : (K : ℝ) * kq = 1 / 1000 := by rw [hkq]; field_simp
  have hKk3 : (K : ℝ) ^ 2 * k3 = 1 / 16000 := by rw [hk3]; field_simp
  have hKlam : (K : ℝ) ^ 2 * lam = 1 / 1000000 := by rw [hlam]; field_simp
  have hKkap : (K : ℝ) ^ 6 * kap = 1 / 100000000 := by rw [hkap]; field_simp
  have hkq0 : 0 < kq := by positivity
  have hk30 : 0 < k3 := by positivity
  have hlam0 : 0 < lam := by positivity
  have hkap0 : 0 < kap := by positivity
  have hpow : ∀ a b : ℕ, a ≤ b → (K : ℝ) ^ a ≤ (K : ℝ) ^ b := fun a b h => pow_le_pow_right₀ hK1 h
  have hkq1 : kq ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_right hK1 hkq0.le; linarith
  have hk31 : k3 ≤ 1 / 16000 := by
    have := mul_le_mul_of_nonneg_right (hpow 0 2 (by norm_num)) hk30.le
    rw [pow_zero, one_mul] at this; linarith
  have hKlam1 : (K : ℝ) * lam ≤ 1 / 1000000 := by
    have := mul_le_mul_of_nonneg_right (hpow 1 2 (by norm_num)) hlam0.le
    rw [pow_one] at this; linarith
  have hlam1 : lam ≤ 1 / 1000000 := by
    have := mul_le_mul_of_nonneg_right (hpow 0 2 (by norm_num)) hlam0.le
    rw [pow_zero, one_mul] at this; linarith
  have hKkapj : ∀ j ≤ 6, (K : ℝ) ^ j * kap ≤ 1 / 100000000 := fun j hj => by
    have := mul_le_mul_of_nonneg_right (hpow j 6 hj) hkap0.le; linarith
  have hkap1 : kap ≤ 1 / 100000000 := by
    have := hKkapj 0 (by norm_num); rw [pow_zero, one_mul] at this; exact this
  have hε₄0 : 0 < ε₄ := by positivity
  have hε₄1 : ε₄ ≤ η / 1000 := by
    rw [hε₄]; have := mul_le_mul_of_nonneg_left hkq1 hη0.le; linarith
  have hε₄le : ε₄ ≤ 1 := by linarith
  have hε₃0 : 0 < ε₃ := by positivity
  have hε₃1 : ε₃ ≤ ε₄ := by
    rw [hε₃]; have := mul_le_mul_of_nonneg_left hk31 hε₄0.le; linarith
  have hε₂0 : 0 < ε₂ := by positivity
  have hε₂1 : ε₂ ≤ 1 := by
    have : ε₃ ^ 2 ≤ 1 := pow_le_one₀ hε₃0.le (show ε₃ ≤ 1 by linarith)
    rw [hε₂]; linarith
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₀0 : 0 < ε₀ := by positivity
  have hθp : θ * p ≤ 1 := mul_le_one₀ hθ1 hp0.le (by linarith)
  have hηθp : η * θ * p ≤ η := by
    rw [mul_assoc]; exact mul_le_of_le_one_right hη0.le hθp
  have hηθ : η * θ ≤ 1 := mul_le_one₀ (by linarith) hθ0.le hθ1
  have hηθp' : η * θ * p ≤ p := mul_le_of_le_one_left hp0.le hηθ
  have hηp : η * p ≤ 1 := mul_le_one₀ (by linarith) hp0.le (by linarith)
  have hηθp'' : η * θ * p ≤ θ := by
    rw [show η * θ * p = θ * (η * p) by ring]; exact mul_le_of_le_one_right hθ0.le hηp
  have hε₀1 : ε₀ ≤ η / 1000000 := by
    rw [hε₀]
    have := mul_le_mul hηθp hlam1 hlam0.le hη0.le
    linarith
  have hε₀p : ε₀ ≤ p := by
    rw [hε₀]
    have := mul_le_mul hηθp' (show lam ≤ 1 by linarith) hlam0.le hp0.le
    linarith
  have hε₀le : ε₀ ≤ 1 := by linarith
  have hε₂le' : ε₂ ^ 2 ≤ 1 := pow_le_one₀ hε₂0.le hε₂1
  have hε₄sq : ε₄ ^ 2 ≤ 1 := pow_le_one₀ hε₄0.le hε₄le
  have g02 : ε₀ * ε₂ ^ 2 ≤ 1 := mul_le_one₀ hε₀le (sq_nonneg _) hε₂le'
  have g04 : ε₀ * ε₄ ^ 2 ≤ 1 := mul_le_one₀ hε₀le (sq_nonneg _) hε₄sq
  have g024 : ε₀ * ε₂ ^ 2 * ε₄ ≤ 1 := mul_le_one₀ g02 hε₄0.le hε₄le
  have g24 : ε₂ ^ 2 * ε₄ ^ 2 ≤ 1 := mul_le_one₀ hε₂le' (sq_nonneg _) hε₄sq
  have hβ0 : 0 < β := by positivity
  have hβε₀ : β ≤ ε₀ / 100000000 := by
    have e : β = ε₀ * (ε₂ ^ 2 * ε₄ ^ 2 * kap) := by rw [hβ]; ring
    have a := mul_le_mul g24 hkap1 hkap0.le zero_le_one
    have b := mul_le_mul_of_nonneg_left a hε₀0.le
    rw [e]; linarith
  have hβ1 : β ≤ 1 / 100000000 := by
    have : ε₀ / 100000000 ≤ 1 / 100000000 := by linarith
    linarith
  -- the hypotheses of `approx_main`
  have hKε₄ : (K : ℝ) * ε₄ = η / 1000 := by
    rw [hε₄, show (K : ℝ) * (η * kq) = η * (K * kq) by ring, hKkq]; ring
  have hβ2 : 4 * (K : ℝ) ^ 2 * β ≤ ε₂ ^ 2 := by
    have e : 4 * (K : ℝ) ^ 2 * β = ε₂ ^ 2 * (4 * ((ε₀ * ε₄ ^ 2) * ((K : ℝ) ^ 2 * kap))) := by
      rw [hβ]; ring
    have f : 4 * ((ε₀ * ε₄ ^ 2) * ((K : ℝ) ^ 2 * kap)) ≤ 1 := by
      have := mul_le_mul g04 (hKkapj 2 (by norm_num)) (by positivity) zero_le_one
      linarith
    rw [e]; exact mul_le_of_le_one_right (sq_nonneg _) f
  have hε'2 : 2048 * (K : ℝ) ^ 6 * β ≤ ε₂ ^ 2 := by
    have e : 2048 * (K : ℝ) ^ 6 * β = ε₂ ^ 2 * (2048 * (ε₀ * ε₄ ^ 2) * ((K : ℝ) ^ 6 * kap)) := by
      rw [hβ]; ring
    have f : 2048 * (ε₀ * ε₄ ^ 2) * ((K : ℝ) ^ 6 * kap) ≤ 1 := by rw [hKkap]; linarith
    rw [e]; exact mul_le_of_le_one_right (sq_nonneg _) f
  have hβ1' : 8 * (K : ℝ) ^ 4 * β ≤ ε₁ ^ 2 := by
    have e : 8 * (K : ℝ) ^ 4 * β = ε₄ ^ 2 * (8 * ((ε₀ * ε₂ ^ 2) * ((K : ℝ) ^ 4 * kap))) := by
      rw [hβ]; ring
    have f : 8 * ((ε₀ * ε₂ ^ 2) * ((K : ℝ) ^ 4 * kap)) ≤ 1 / 1000000 := by
      have := mul_le_mul g02 (hKkapj 4 (by norm_num)) (by positivity) zero_le_one
      linarith
    rw [e, hε₁]
    calc ε₄ ^ 2 * (8 * ((ε₀ * ε₂ ^ 2) * ((K : ℝ) ^ 4 * kap))) ≤ ε₄ ^ 2 * (1 / 1000000) :=
          mul_le_mul_of_nonneg_left f (sq_nonneg _)
      _ = (ε₄ / 1000) ^ 2 := by ring
  have hβ1'' : (K : ℝ) ^ 2 * β ≤ ε₁ := by
    have e : (K : ℝ) ^ 2 * β = ε₄ * ((ε₀ * ε₂ ^ 2 * ε₄) * ((K : ℝ) ^ 2 * kap)) := by
      rw [hβ]; ring
    have f : (ε₀ * ε₂ ^ 2 * ε₄) * ((K : ℝ) ^ 2 * kap) ≤ 1 / 1000 := by
      have := mul_le_mul g024 (hKkapj 2 (by norm_num)) (by positivity) zero_le_one
      linarith
    rw [e, hε₁]
    calc ε₄ * ((ε₀ * ε₂ ^ 2 * ε₄) * ((K : ℝ) ^ 2 * kap)) ≤ ε₄ * (1 / 1000) :=
          mul_le_mul_of_nonneg_left f hε₄0.le
      _ = ε₄ / 1000 := by ring
  have hβ4 : 400000 * K * β ≤ ε₄ := by
    have e : 400000 * (K : ℝ) * β =
        ε₄ * (400000 * ((ε₀ * ε₂ ^ 2 * ε₄) * ((K : ℝ) ^ 1 * kap))) := by
      rw [hβ]; ring
    have f : 400000 * ((ε₀ * ε₂ ^ 2 * ε₄) * ((K : ℝ) ^ 1 * kap)) ≤ 1 := by
      have := mul_le_mul g024 (hKkapj 1 (by norm_num)) (by positivity) zero_le_one
      linarith
    rw [e]; exact mul_le_of_le_one_right hε₄0.le f
  have hβ4' : 6400 * (K : ℝ) ^ 6 * β < ε₄ ^ 2 := by
    have e : 6400 * (K : ℝ) ^ 6 * β = ε₄ ^ 2 * (6400 * (ε₀ * ε₂ ^ 2) * ((K : ℝ) ^ 6 * kap)) := by
      rw [hβ]; ring
    have f : 6400 * (ε₀ * ε₂ ^ 2) * ((K : ℝ) ^ 6 * kap) < 1 := by rw [hKkap]; linarith
    rw [e]; exact mul_lt_of_lt_one_right (by positivity) f
  have hβε₄ : β / ε₄ ≤ ε₄ / 100000000 := by
    rw [div_le_iff₀ hε₄0]
    have e : β = ε₄ ^ 2 * (ε₀ * ε₂ ^ 2 * kap) := by rw [hβ]; ring
    have g := mul_le_mul g02 hkap1 hkap0.le zero_le_one
    rw [e]
    calc ε₄ ^ 2 * (ε₀ * ε₂ ^ 2 * kap) ≤ ε₄ ^ 2 * (1 * (1 / 100000000)) :=
          mul_le_mul_of_nonneg_left g (sq_nonneg _)
      _ = ε₄ / 100000000 * ε₄ := by ring
  have hβle4 : β ≤ ε₄ / 100000000 := by
    have e : β = ε₄ * ((ε₀ * ε₂ ^ 2 * ε₄) * kap) := by rw [hβ]; ring
    have g := mul_le_mul g024 hkap1 hkap0.le zero_le_one
    rw [e]
    calc ε₄ * ((ε₀ * ε₂ ^ 2 * ε₄) * kap) ≤ ε₄ * (1 * (1 / 100000000)) :=
          mul_le_mul_of_nonneg_left g hε₄0.le
      _ = ε₄ / 100000000 := by ring
  have hnumc : 40 * β / ε₄ + 2 * β + 4 * β ≤ ε₄ / 100 := by
    have e : 40 * β / ε₄ = 40 * (β / ε₄) := by ring
    rw [e]; linarith
  have hQc : 80 * β / ε₄ + β ≤ 1 / 640 := by
    have e : 80 * β / ε₄ = 80 * (β / ε₄) := by ring
    rw [e]; linarith
  have h0β : 803 * β ≤ ε₀ := by linarith
  have hε₀K : (K : ℝ) * ε₀ ≤ η * θ * p / 1000000 := by
    have e : (K : ℝ) * ε₀ = η * θ * p * ((K : ℝ) * lam) := by rw [hε₀]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hKlam1 (show 0 ≤ η * θ * p by positivity)
    linarith
  have hε₀K2 : (K : ℝ) ^ 2 * ε₀ = η * θ * p / 1000000 := by
    rw [hε₀, show (K : ℝ) ^ 2 * (η * θ * p * lam) = η * θ * p * ((K : ℝ) ^ 2 * lam) by ring,
      hKlam]; ring
  obtain ⟨n₀, hn₀⟩ := bes_main.{u} K hK2 hKe β β ε₁ ε₂ ε₃ ε₄ ε₀ hε₄0 (by linarith) hε₃0
    (by rw [hε₃]
        have := mul_le_mul_of_nonneg_left hk31 hε₄0.le
        linarith)
    (by rw [hε₃, show 16 * (K : ℝ) ^ 2 * (ε₄ * k3) = 16 * ε₄ * ((K : ℝ) ^ 2 * k3) by ring, hKk3]
        linarith)
    hε₂0 hε₂1 (by rw [hε₂]; linarith) hε₁0 (by rw [hε₁]; linarith) (by rw [hε₁]; linarith)
    hβ0 hβ0.le hβ2 hε'2 hβ1' hβ1'' (by linarith) hβ4 hβ4' hnumc hQc h0β (by linarith) (by linarith)
  refine ⟨β, hβ0, by linarith, n₀, ?_⟩
  intro V _ _ G _ D A A₀ B B₀ hn hBF hDe hdeg hD hD'
  obtain ⟨Acl, Bcl, tK, J, r₁, r₂, r₃, r₄, r₅, r₆⟩ := hn₀ G D A A₀ B B₀ hn hBF hDe hdeg hD hD'
  refine ⟨Acl, Bcl, tK, J, r₁, r₂, r₃, fun τ z => ⟨(r₄ τ z).1, ?_⟩, r₅, r₆⟩
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := (r₄ τ z).2
  exact ⟨b₁, b₂, b₃, b₄, b₅, b₆.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩

end CKLOT
