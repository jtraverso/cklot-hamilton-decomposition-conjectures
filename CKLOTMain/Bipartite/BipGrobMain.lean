/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipGrobRob
public import CKLOTMain.Bipartite.BipProp471

@[expose] public section

/-!
# The robustly decomposable graph of a bi-scheme (memoir Corollary 4.5.4 and §4.7, Steps 2–4)

`exists_bip_grob` fixes the constants: for every bi-scheme with enough clusters and every choice of
balanced exceptional systems with the prescribed intervals and styles there is a robustly
decomposable graph `G^rob` containing them.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

attribute [-instance] Subtype.instDecidableEq

universe u

theorem IsGrob.mono {V I : Type*} [Fintype V] [DecidableEq V] {G₂ G₃ : V → V → Prop} {A B : Finset V}
    {N r : ℕ} {JJ : I → Finset (List V)} {Rob : SimpleGraph V} (h : IsGrob G₂ A B N r JJ Rob)
    (hG : ∀ u v, G₂ u v → G₃ u v) : IsGrob G₃ A B N r JJ Rob :=
  ⟨fun u v h' => (h.edges u v h').imp_left (hG u v), h.deg, h.degV, h.dec⟩

/-- The arithmetic of `exists_bip_grob`. -/
theorem grob_arith {K f m r₃ sC rca : ℕ} {x ω κ ρu : ℝ} (hK : 0 < K) (hf : 0 < f) (hfm : f ∣ m)
    (hρu : ρu ≤ 1 / 1024) (hm : 400 * K * f < m) (hx : 0 ≤ x) (hxω : x ≤ ω * m)
    (hω : ω ≤ 1 / (1600 * K * f)) (hκ : ω ≤ κ / 2) (hs : (rca : ℝ) + r₃ + sC ≤ ρu * m)
    (h₃ : 768 * (f * r₃) ≤ rca) :
    768 * r₃ ≤ m / f ∧ 768 * sC ≤ m ∧ 8 + 16 * x ≤ ((m / f : ℕ) : ℝ) ∧
      40 * (2 * ((K / f : ℕ) : ℝ) + 8) * (4 * x + 1) < 7 * ((m / f : ℕ) : ℝ) ∧
      40 * (2 * ((K / 7 : ℕ) : ℝ) + 8) * (4 * x + 1) < 7 * (m : ℝ) ∧ 2 * x ≤ κ * m ∧
      1024 * ((rca : ℝ) + r₃) ≤ m := by
  obtain ⟨s, rfl⟩ := hfm
  have hs' : f * s / f = s := Nat.mul_div_cancel_left _ hf
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hfr : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hsr : 400 * K < s := by
    by_contra h
    have := Nat.mul_le_mul_left f (not_lt.mp h)
    nlinarith
  have hsr' : 400 * (K : ℝ) + 1 ≤ s := by exact_mod_cast hsr
  have hmr : ((f * s : ℕ) : ℝ) = f * s := by push_cast; ring
  have hm0 : (0 : ℝ) ≤ (f * s : ℕ) := Nat.cast_nonneg _
  have hsC : (0 : ℝ) ≤ sC := Nat.cast_nonneg _
  have hr₃ : (0 : ℝ) ≤ r₃ := Nat.cast_nonneg _
  have hrc : (0 : ℝ) ≤ rca := Nat.cast_nonneg _
  have hρ : ρu * (f * s : ℕ) ≤ 1 / 1024 * (f * s : ℕ) := mul_le_mul_of_nonneg_right hρu hm0
  have hxK : 1600 * K * x ≤ s := by
    have h₁ : ω * (f * s : ℕ) ≤ 1 / (1600 * K * f) * (f * s : ℕ) := mul_le_mul_of_nonneg_right hω hm0
    have h₂ : 1 / (1600 * K * f) * ((f * s : ℕ) : ℝ) = s / (1600 * K) := by
      rw [hmr]
      field_simp
    rw [h₂] at h₁
    have h₃ := hxω.trans h₁
    rw [le_div_iff₀ (by positivity)] at h₃
    linarith
  have hprod (y : ℝ) (hy : y ≤ K) (hy0 : 0 ≤ y) : 40 * (2 * y + 8) * (4 * x + 1) < 7 * (s : ℝ) := by
    have h₁ : 40 * (2 * y + 8) ≤ 400 * (K : ℝ) := by linarith
    have h₂ : 40 * (2 * y + 8) * (4 * x + 1) ≤ 400 * K * (4 * x + 1) :=
      mul_le_mul_of_nonneg_right h₁ (by linarith)
    nlinarith
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h₁ : ((768 * (f * r₃) : ℕ) : ℝ) ≤ rca := by exact_mod_cast h₃
    have h₂ : ((768 * (f * r₃) : ℕ) : ℝ) ≤ (f * s : ℕ) := by linarith
    have h₄ : 768 * (f * r₃) ≤ f * s := by exact_mod_cast h₂
    refine Nat.le_of_mul_le_mul_left ?_ hf
    calc f * (768 * r₃) = 768 * (f * r₃) := by ring
      _ ≤ f * s := h₄
  · have h₁ : ((768 * sC : ℕ) : ℝ) ≤ (f * s : ℕ) := by
      push_cast at *
      linarith
    exact_mod_cast h₁
  · have h₁ : 16 * x ≤ 16 * (K * x) := by nlinarith
    linarith
  · exact hprod _ (by exact_mod_cast Nat.div_le_self _ _) (Nat.cast_nonneg _)
  · refine (hprod _ (by exact_mod_cast Nat.div_le_self _ _) (Nat.cast_nonneg _)).trans_le ?_
    rw [hmr]
    nlinarith
  · have := mul_le_mul_of_nonneg_right hκ hm0
    linarith
  · linarith

theorem exists_bip_grob (ρu : ℝ) (hρu : 0 < ρu) (hρu1 : ρu ≤ 1 / 1024) (userFloor : ℕ) :
    ∃ f : ℕ, userFloor ≤ f ∧ 0 < f ∧ 42 ∣ f ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (K : ℕ) [NeZero K], f ∣ K → f + 3 ≤ 2 * (K / f) → 15 ≤ K / 7 →
      ∃ ω ξ : ℝ, 0 < ω ∧ 0 < ξ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, 24 ∣ m → f ∣ m →
      ∃ r r₃ sC : ℕ, 0 < r ∧ r ≤ r₃ ∧ ξ * m ≤ r ∧ ((f * f * r₃ + 7 * sC : ℕ) : ℝ) ≤ 7 * (ρu * m) ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (G₂ Gu : SimpleGraph V) [DecidableRel G₂.Adj]
          {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
          {Asub Bsub : Fin K → Fin f → Finset V}
          {JF : Fin r₃ → Fin f → Fin f → Finset (List V)}
          {JC : Fin sC → Fin 7 → Fin 1 → Finset (List V)},
          IsBiScheme G₂ K f m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub → 0 ≤ ε₀ →
          ε₀ * Fintype.card V ≤ ω * m →
          BESFam Gu A₀ B₀ Acl Bcl Asub Bsub ε₀ r₃ f JF →
          BESFam Gu A₀ B₀ Acl Bcl (fun i (_ : Fin 1) => Acl i) (fun i _ => Bcl i) ε₀ sC 7 JC →
          (∀ i j, i ≠ j → ∀ u v, psAdj (allJ JF JC i) u v → ¬ psAdj (allJ JF JC j) u v) →
          ∃ Rob, IsGrob G₂.Adj (clusterUnion Acl) (clusterUnion Bcl) (f * f * r₃ + 7 * sC) r
            (allJ JF JC) Rob := by
  obtain ⟨f, hfl, hf0, hf42, εα, hεα, hεα1, hmain⟩ := bip_robust_alpha.{u} ρu hρu userFloor
  let δ := min (εα / 6) (1 / 32)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 32 := min_le_right _ _
  have hδ2 : 6 * δ ≤ εα := by
    have : δ ≤ εα / 6 := min_le_left _ _
    linarith
  have hε1 : (δ / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  obtain ⟨N₁, hN₁⟩ := prop_4_7_1.{u} ((δ / 2) ^ 2) (by positivity) hε1
  have hsq : 2 * Real.sqrt ((δ / 2) ^ 2) = δ := by
    rw [Real.sqrt_sq (by positivity)]
    ring
  refine ⟨f, hfl, hf0, hf42, (δ / 2) ^ 2, by positivity, hε1, ?_⟩
  intro K _ hfK hKf hK7
  have hK : 0 < K := NeZero.pos K
  have h7K : 7 ∣ K := (Nat.dvd_trans (by norm_num) hf42).trans hfK
  have hf6 : 6 ∣ f := Nat.dvd_trans (by norm_num) hf42
  have hfK' : f * (K / f) = K := Nat.mul_div_cancel' hfK
  have h7K' : 7 * (K / 7) = K := Nat.mul_div_cancel' h7K
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = 2 * (K / f) := ⟨2 * (K / f) - 1, by omega⟩
  have hk2 : f * (n + 1) = 2 * K := by
    rw [hn]
    calc f * (2 * (K / f)) = 2 * (f * (K / f)) := by ring
      _ = 2 * K := by rw [hfK']
  have hk : 7 * (2 * (K / 7)) = f * (n + 1) := by omega
  obtain ⟨κ, ξ, hκ, hξ, m₀, hm₀⟩ := hmain n (K / 7) (by omega) hK7 hk
  refine ⟨min (κ / 2) (1 / (1600 * K * f)), ξ, lt_min (by positivity) (by positivity), hξ,
    max m₀ (max (400 * K * f + 1) (f * N₁)), ?_⟩
  intro m hm h24 hfm
  have hm1 : m₀ ≤ m := (le_max_left _ _).trans hm
  have hm2 : 400 * K * f < m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm3 : f * N₁ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  obtain ⟨r, t, r₁, r₂, sC, hR, hmain'⟩ := hm₀ m hm1 h24 hfm
  have hsm := hR.small
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hr10 : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg _
  have hr20 : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg _
  have hrt0 : (0 : ℝ) ≤ (r : ℝ) * t := by positivity
  have hsC0 : (0 : ℝ) ≤ sC := Nat.cast_nonneg _
  have hN : f * f * (r * t) + 7 * sC = r₁ + r₂ + r + 6 * sC + r * t := by
    have h₁ := hR.coarse
    have h₂ : f * f * (r * t) = (f * f - 1) * (r * t) + r * t := by
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (Nat.mul_pos hf0 hf0 : 1 ≤ f * f)
      rw [hl, Nat.add_sub_cancel_left]
      ring
    omega
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · have h₁ := hR.styles
      rw [h, mul_zero] at h₁
      omega
    · exact h
  refine ⟨r, r * t, sC, hR.r_pos, Nat.le_mul_of_pos_right _ ht, hR.r_lower, ?_, ?_⟩
  · rw [hN]
    push_cast
    linarith
  intro V _ _ G₂ Gu _ ε₀ A₀ B₀ Acl Bcl Asub Bsub JF JC hS hε₀ hω hJF hJC hJJ
  obtain ⟨D, d₁, -, hD⟩ := hN₁ G₂ hS ((Nat.le_div_iff_mul_le hf0).mpr (by rwa [mul_comm]))
  rw [hsq] at hD
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := grob_arith (r₃ := r * t) (sC := sC) (rca := r₁ + r₂)
    (x := ε₀ * Fintype.card V) (κ := κ) hK hf0 hfm hρu1 hm2 (by positivity) hω (min_le_right _ _)
    (min_le_left _ _) (by push_cast; linarith) (hR.second.trans (by omega))
  obtain ⟨X⟩ := exists_dirRob (n := n + 1) (q := 2 * (K / 7)) (r := r) (rca := r₁ + r₂)
    (t₀ := κ * m) Gu hD hf0 hf6 h24 (by omega) hfK h7K hn rfl (by omega) (by omega) hk hδ.le hδ1
    hδ2 hεα1 hJF hJC a₁ a₂ (by linarith) (by
      rw [show 4 * ε₀ * (Fintype.card V : ℝ) = 4 * (ε₀ * Fintype.card V) by ring]; exact a₄) (by
      rw [show 4 * ε₀ * (Fintype.card V : ℝ) = 4 * (ε₀ * Fintype.card V) by ring]; exact a₅)
    a₆ a₇ (fun c Ce Ro hC Xf h₁ h₂ => hmain' _ c Ce Ro (by omega) (by omega) hC Xf h₁ h₂)
  obtain ⟨Rob, hRob⟩ := X.isGrob hD (by omega) hk2 (by omega) hJF hJC hJJ hR.coarse
  exact ⟨Rob, hRob.mono fun u v h => h.elim (d₁ u v) (fun h => (d₁ v u h).symm)⟩

end CKLOT
