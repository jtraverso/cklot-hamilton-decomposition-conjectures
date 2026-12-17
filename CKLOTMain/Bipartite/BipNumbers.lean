/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.ChenShanChordCompletionScales
public import OverfullWork.ChenShanParityCompletionScales

@[expose] public section

/-!
# Numerical parameters of the bipartite robust decomposition

`BipNum` collects the integer parameters and inequalities needed by `fixed_alpha_decomposition`
when the number of styles is `L = f` and the walk visits every cluster `6` times.
`exists_bip_numbers` chooses them in the order of the memoir's hierarchy (4.7.1): first the density
`ρ` of the chord absorber, then `f`, then the number of clusters `k = f (n + 1) = 14 q`, then `ξ`
(the density of the leftover) and `κ` (the density of the fictive edges), then the cluster size.
The choices are those of the Chen–Shan scale lemmas.
-/

namespace CKLOT

open OverfullWork.ChenShan OverfullWork.ChenShan.ExpandedCycleVisit

/-- The routing tolerance used for pairs of density `1/2` (lower density `1/4`). -/
noncomputable def aPar : ℝ := parityRoutingTolerance (1 / 4) / 256

theorem aPar_pos : 0 < aPar := by
  have := (parityRoutingTolerance_bounds (1 / 4) (by norm_num) (by norm_num)).1
  unfold aPar
  positivity

theorem aPar_le : aPar ≤ 1 / 1000 := by
  have := (parityRoutingTolerance_bounds (1 / 4) (by norm_num) (by norm_num)).2.1
  unfold aPar
  linarith

/-- The numerical data for cluster size `m`. -/
structure BipNum (P : ChordReserveParameters (1 / 4)) (g u n q N m : ℕ) (κ ξ : ℝ) where
  R : SpecialFactorRounds (g * u * (n + 1)) (g * u) (g * u * (g * u)) 6 g m P.ρ ξ
  t : ℕ
  b : ℕ
  count : ℕ
  t₀ : ℕ
  fict : κ * m - 1 ≤ t₀
  m_pos : 0 < m
  styles : (g * u) * t = g * u * (n + 1)
  fine : R.r₃ = R.r * t
  second : R.r₂ = R.r * (96 * (2 * 3) * g ^ 2 * (g * u * (n + 1)))
  batch : b * 10 = (g * u) * ((g * u) * (n + 1))
  pairs : b * 10 = count * 3 * g.choose 2
  count_pos : 0 < count
  core : 3 * count ≤ (g * u * (n + 1)) * m
  large : 24 * (g * u) ≤ 8 * g ^ 2 * m
  touch : m / (g * u) * (g * u) ≤ 2 * g ^ 2 * m
  cycle : R.r * (g * u * (n + 1)) * (g * u) ^ 2 ≤ m
  foot : (((8 * g ^ 2 * m) / (g * u) + 2 * ((2 * 3) * (13 * ((8 * g ^ 2 * m) / (g * u)))) : ℕ) : ℝ) ≤
    (P.ρ / 512) * (m : ℝ)
  min₁ : N ≤ m
  min₂ : N ≤ 4 * (m / 24)
  centre : |(R.r₁ : ℝ) / m - P.ρ| ≤ P.ρ / 512 - P.ηB
  margins : Nonempty (ChordReserveRoundMargins P m (m / 24) m R.r₁ R.r₂ R.r₃ R.r R.rDiamond 1)
  bigF : 2 * (2 * (t₀ + 2 * (R.r * t * (g * u * (g * u)) + R.rDiamond * 7)) +
    2 * (R.r * t * (g * u * (g * u)))) + 4 * (m / (g * u)) + t₀ < (n + 2) * (m / (g * u))
  bigC : 2 * (2 * (t₀ + 2 * (R.r * t * (g * u * (g * u)) + R.rDiamond * 7)) +
    2 * (R.r * t * (g * u * (g * u)) + R.rDiamond * 7)) + 4 * m + t₀ < (2 * q + 1) * m
  del₁ : ((R.r * t * (g * u * (g * u)) : ℕ) : ℝ) ≤ P.ε₀ ^ 2 / 4 * m
  del₂ : ((R.r * t * (g * u * (g * u)) : ℕ) : ℝ) ≤ P.εW ^ 2 / 4 * (4 * (m / 24) : ℕ)
  del₃ : ((R.r * t * (g * u * (g * u)) + R.rDiamond * 7 : ℕ) : ℝ) ≤ aPar ^ 2 / 4 * m
  loss : (((R.r₁ + R.r₂ + R.r₃ : ℕ)) : ℝ) ≤ aPar * ((m : ℝ) * (4 * aPar))
  pack : (R.rDiamond : ℝ) ≤ aPar * ((m : ℝ) * (10 * aPar))
  six : ((6 * R.rDiamond : ℕ) : ℝ) ≤ aPar * ((m : ℝ) * (22 * aPar))
  int : 3 ≤ aPar ^ 2 * (m : ℝ)
  small : (R.r₁ : ℝ) + R.r₂ + R.r₃ + R.r + R.rDiamond ≤ 8 * P.ρ * m

set_option maxHeartbeats 1600000 in
theorem exists_bip_numbers (ρu : ℝ) (hρu : 0 < ρu) (userFloor : ℕ) :
    ∃ P : ChordReserveParameters (1 / 4), P.ρ ≤ ρu ∧ P.ρ ≤ 1 ∧ P.ε₀ ≤ 1 ∧ P.εW ≤ 1 ∧
      ∃ g u : ℕ, 802 ≤ g ∧ 6 ∣ g ∧ 0 < u ∧ userFloor ≤ g * u ∧ 7 * g * (g - 1) ∣ g * u ∧
        4 * (2 * 3) * 390 * (8 * g ^ 2) ≤ g * u ∧ (16 : ℝ) ≤ (P.ρ / 128) ^ 2 * ((g * u : ℕ) : ℝ) ∧
        300 ≤ g * u * (g * u) ∧
        ∀ n q N : ℕ, g * u + 3 ≤ n + 1 → 2 ≤ q → ∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
          24 ∣ m → g * u ∣ m → Nonempty (BipNum P g u n q N m κ ξ) := by
  have ha := aPar_pos
  have ha₁ := aPar_le
  obtain ⟨P, -, hρ, -, hη, M, hM⟩ := exists_chord_reserve_round_margins (1 / 4)
    (min ρu (aPar ^ 2 / 1000)) 1 1 24 1 (by norm_num) (by norm_num) (lt_min hρu (by positivity))
    one_pos one_pos (by norm_num) one_pos
  have hρp := P.rho_pos
  have hρu' := hρ.trans (min_le_left _ _)
  have hρa := hρ.trans (min_le_right _ _)
  have haa : aPar ^ 2 ≤ 1 / 1000 := by nlinarith
  have hεW : P.εW ≤ 1 := by linarith [P.walk_density]
  obtain ⟨g, hg, hg6⟩ : ∃ g : ℕ, 802 ≤ g ∧ 6 ∣ g := ⟨804, by norm_num, by norm_num⟩
  obtain ⟨f, floor, hf₁, hf₂, hf₃, hf₄, hf₅, hf₆, hdim⟩ :=
    exists_uniform_chord_completion_scales P.ρ hρp g 6 0 userFloor hg
  obtain ⟨u, rfl⟩ : g ∣ f := ((Dvd.intro_left 7 rfl).mul_right (g - 1)).trans hf₃
  have hu : 0 < u := Nat.pos_of_mul_pos_left hf₂ |> fun h => by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0] at hf₂
      simp at hf₂
    · exact h0
  refine ⟨P, hρu', by linarith, P.walk_input_error.trans hεW, hεW, g, u, hg, hg6, hu, hf₁, hf₃, by
    simpa using hf₄, hf₅, hf₆, ?_⟩
  intro n q N hn hq
  let f := g * u
  let k := f * (n + 1)
  have hf0 : 0 < f := hf₂
  have hk0 : 0 < k := Nat.mul_pos hf0 (by omega)
  have hε₀ := P.initial_pos
  have hεW0 := P.walk_sample_pos
  let θ : ℝ := min (min (P.ε₀ ^ 2 / 8) (P.εW ^ 2 / 48)) (aPar ^ 2 / 100)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθ₁ : θ ≤ P.ε₀ ^ 2 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hθ₂ : θ ≤ P.εW ^ 2 / 48 := (min_le_left _ _).trans (min_le_right _ _)
  have hθ₃ : θ ≤ aPar ^ 2 / 100 := min_le_right _ _
  obtain ⟨ξM, hξM, hmar⟩ := hM k f 6 g hk0 hf0
  have hkf : (0 : ℝ) < (k * f : ℕ) := by exact_mod_cast Nat.mul_pos hk0 hf0
  obtain ⟨ξ, hξ, hξle, Nr, hR⟩ := exists_special_factor_rounds k f (f * f) 6 g hk0 hf0
    (Nat.mul_pos hf0 hf0) P.ρ (min ξM (θ / (k * f : ℕ))) hρp (lt_min hξM (by positivity))
  refine ⟨1 / 100, ξ, by norm_num, hξ, max (max (max Nr M) (max floor (6 * N)))
    (max (max ⌈1 / P.ρ⌉₊ ⌈3 / aPar ^ 2⌉₊) (max ⌈1024 / P.ρ⌉₊ 1)), ?_⟩
  intro m hm h24 hfm
  simp only [ge_iff_le, max_le_iff] at hm
  obtain ⟨⟨⟨hm₁, hm₂⟩, hm₃, hm₄⟩, ⟨hm₅, hm₆⟩, hm₇, hm₈⟩ := hm
  obtain ⟨R⟩ := hR k hk0 le_rfl m hm₁
  obtain ⟨mS, hmS⟩ := hfm
  obtain ⟨a, rfl⟩ := h24
  have hdiv : 24 * a / 24 = a := by omega
  have hmf : 24 * a / f = mS := by
    rw [hmS]
    exact Nat.mul_div_cancel_left _ hf0
  have hk2 : f ^ 2 ≤ k := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (by change g * u ≤ _; omega)
  obtain ⟨D⟩ := hdim k (24 * a) mS R.r R.r₃ hk2 ⟨_, rfl⟩ hm₃ hmS R.fine_eq R.square_budget
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := parity_reserve_budget_of_chord_rounds R (Nat.mul_pos hf0 hf0) ha hρp
    (by linarith [sq_nonneg aPar]) (max_le hm₅ hm₆)
  have hmr : (0 : ℝ) < ((24 * a : ℕ) : ℝ) := by exact_mod_cast hm₈
  set mr : ℝ := ((24 * a : ℕ) : ℝ) with hmrdef
  -- the number of fine systems
  have hA : R.r * D.t * (f * f) = R.r * (k * f) := by
    have := D.styles
    calc R.r * D.t * (f * f) = R.r * ((f * D.t) * f) := by ring
      _ = _ := by rw [this]
  have hAr : ((R.r * D.t * (f * f) : ℕ) : ℝ) ≤ 2 * θ * mr := by
    rw [hA, Nat.cast_mul]
    have h₁ : ξ * (k * f : ℕ) ≤ θ := (le_div_iff₀ hkf).mp (hξle.trans (min_le_right _ _))
    have h₂ := mul_le_mul_of_nonneg_right R.r_upper hkf.le
    have h₃ := mul_le_mul_of_nonneg_right h₁ hmr.le
    have h₄ : 2 * ξ * ((24 * a : ℕ) : ℝ) * ((k * f : ℕ) : ℝ) = 2 * (ξ * ((k * f : ℕ) : ℝ) * mr) := by
      rw [hmrdef]
      ring
    rw [h₄] at h₂
    linarith
  have h1ρ : 1 ≤ P.ρ * mr := by
    have h := (Nat.le_ceil (1 / P.ρ)).trans (show ((⌈1 / P.ρ⌉₊ : ℕ) : ℝ) ≤ mr from Nat.cast_le.mpr hm₅)
    rw [div_le_iff₀ hρp] at h
    linarith
  have hr₁ : (R.r₁ : ℝ) ≤ 2 * P.ρ * mr := by
    have := R.r₁_upper
    linarith
  have hsl : 100 * ((R.r₂ : ℝ) + R.r + (f * f : ℕ) * R.r₃) ≤ R.r₁ := by exact_mod_cast R.slack
  have hff : (1 : ℝ) ≤ (f * f : ℕ) := by exact_mod_cast Nat.mul_pos hf0 hf0
  have hr₃ : (R.r₃ : ℝ) ≤ (f * f : ℕ) * R.r₃ := le_mul_of_one_le_left (Nat.cast_nonneg _) hff
  have hrd : (R.rDiamond : ℝ) ≤ (R.r₁ : ℝ) + R.r₂ + R.r := by
    have h : R.rDiamond ≤ R.r₁ + R.r₂ + R.r := by have := R.coarse_eq; omega
    exact_mod_cast h
  have hn₂ : (0 : ℝ) ≤ R.r₂ := Nat.cast_nonneg _
  have hn₃ : (0 : ℝ) ≤ R.r₃ := Nat.cast_nonneg _
  have hn₄ : (0 : ℝ) ≤ R.r := Nat.cast_nonneg _
  have hrdm : (R.rDiamond : ℝ) ≤ 3 * P.ρ * mr := by nlinarith
  have hρm : P.ρ * mr ≤ aPar ^ 2 / 1000 * mr := mul_le_mul_of_nonneg_right hρa hmr.le
  have ham : aPar ^ 2 * mr ≤ 1 / 1000 * mr := mul_le_mul_of_nonneg_right haa hmr.le
  have hθm : θ * mr ≤ aPar ^ 2 / 100 * mr := mul_le_mul_of_nonneg_right hθ₃ hmr.le
  let t₀ := ⌊(1 / 100 : ℝ) * mr⌋₊
  have ht₀ : (t₀ : ℝ) ≤ 1 / 100 * mr := Nat.floor_le (by positivity)
  have ht₀' : (1 / 100 : ℝ) * mr - 1 ≤ t₀ := (Nat.sub_one_lt_floor _).le
  set A := R.r * D.t * (f * f) with hAdef
  have hbig : ((5 * t₀ + 12 * A + 84 * R.rDiamond : ℕ) : ℝ) < mr := by
    push_cast
    nlinarith
  have hbig' : 5 * t₀ + 12 * A + 84 * R.rDiamond < 24 * a := Nat.cast_lt.mp hbig
  have hm4 : ((4 * a : ℕ) : ℝ) = mr / 6 := by
    rw [hmrdef]
    push_cast
    ring
  refine ⟨⟨R, D.t, D.batches, D.count, t₀, ht₀', hm₈, D.styles, D.fine_rounds, ?_, D.batch_size,
    D.pair_count, D.count_pos, D.core_large, D.scale_large, ?_, ?_, ?_, ?_, ?_,
    (chord_completion_centre_of_rounds P hη R hm₇).2, ?_, ?_, ?_, ?_, ?_, ?_, hp₁, hp₂, hp₃, hp₄, ?_⟩⟩
  · rw [R.second_eq]
    ring
  · change 24 * a / f * f ≤ _
    rw [hmf]
    exact D.style_small
  · exact D.cycle_budget
  · exact D.footprint
  · omega
  · omega
  · exact hmar k (f * f) (24 * a) (24 * a / 24) (24 * a) le_rfl (Nat.mul_pos hf0 hf0) hm₂
      (by omega) (by omega) ξ (hξle.trans (min_le_left _ _)) R
  · change 2 * (2 * (t₀ + 2 * (A + R.rDiamond * 7)) + 2 * A) + 4 * (24 * a / f) + t₀ <
      (n + 2) * (24 * a / f)
    rw [hmf]
    have h₁ : (f + 4) * mS ≤ (n + 2) * mS := Nat.mul_le_mul_right _ (by change g * u + 4 ≤ _; omega)
    have h₂ : (f + 4) * mS = 24 * a + 4 * mS := by rw [hmS]; ring
    omega
  · change 2 * (2 * (t₀ + 2 * (A + R.rDiamond * 7)) + 2 * (A + R.rDiamond * 7)) + 4 * (24 * a) + t₀ <
      (2 * q + 1) * (24 * a)
    have h₁ : 5 * (24 * a) ≤ (2 * q + 1) * (24 * a) := Nat.mul_le_mul_right _ (by omega)
    omega
  · change ((A : ℕ) : ℝ) ≤ P.ε₀ ^ 2 / 4 * mr
    have := mul_le_mul_of_nonneg_right hθ₁ hmr.le
    linarith
  · change ((A : ℕ) : ℝ) ≤ P.εW ^ 2 / 4 * ((4 * (24 * a / 24) : ℕ) : ℝ)
    rw [hdiv, hm4]
    have := mul_le_mul_of_nonneg_right hθ₂ hmr.le
    linarith
  · change ((A + R.rDiamond * 7 : ℕ) : ℝ) ≤ aPar ^ 2 / 4 * mr
    push_cast
    nlinarith [mul_pos (pow_pos ha 2) hmr]
  · change _ ≤ 8 * P.ρ * mr
    nlinarith

end CKLOT
