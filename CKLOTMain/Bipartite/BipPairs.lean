/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.KuhnOsthusExceptionalPairStability

@[expose] public section

/-!
# Two elementary facts on superregular pairs

* `superregular_recentre`: change of the reference density.
* `superregular_sub`: a sub-pair of a superregular pair with the right degrees is superregular.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical

variable {V : Type*} [Fintype V] {D : Digraph V} {A B : Finset V}

theorem recentre_bound {x d ρ η ε b : ℝ} (hb : 0 ≤ b) (h : |x - d * b| ≤ η * b)
    (hδ : |d - ρ| ≤ ε - η) : |x - ρ * b| ≤ ε * b := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  obtain ⟨h₃, h₄⟩ := abs_le.mp hδ
  have h₅ := mul_le_mul_of_nonneg_right h₃ hb
  have h₆ := mul_le_mul_of_nonneg_right h₄ hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem superregular_recentre {η ε d ρ : ℝ} (h : IsSuperregularPair D η d A B)
    (hε : 0 ≤ ε - η) (hδ : |d - ρ| ≤ ε - η) : IsSuperregularPair D ε ρ A B := by
  obtain ⟨hReg, hDen, hOut, hIn⟩ := h
  have hη : η ≤ ε := by linarith
  refine ⟨fun X hX Y hY h₁ h₂ => ?_, ?_, fun x hx => ?_, fun y hy => ?_⟩
  · exact (hReg X hX Y hY ((mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)).trans h₁)
      ((mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)).trans h₂)).trans_le hη
  · have := recentre_bound (b := 1) (by norm_num) (by simpa using hDen) hδ
    simpa using this
  · exact recentre_bound (Nat.cast_nonneg _) (hOut x hx) hδ
  · exact recentre_bound (Nat.cast_nonneg _) (hIn y hy) hδ

/-- A sub-pair `X ⊆ A`, `Y ⊆ B` covering at least the fraction `ε / ε'` on each side and with the
right degrees is superregular. -/
theorem superregular_sub {ε ε' d : ℝ} (h : IsSuperregularPair D ε d A B) {X Y : Finset V}
    (hX : X ⊆ A) (hY : Y ⊆ B) (hcX : (#A : ℝ) * ε ≤ #X * ε') (hcY : (#B : ℝ) * ε ≤ #Y * ε')
    (hε' : ε' ≤ 1) (h2 : 2 * ε ≤ ε')
    (hout : ∀ x ∈ X, |profileCount Y (outProfile D x) - d * #Y| ≤ ε' * #Y)
    (hin : ∀ y ∈ Y, |profileCount X (inProfile D y) - d * #X| ≤ ε' * #X) :
    IsSuperregularPair D ε' d X Y := by
  have hle (Q : Finset V) : (#Q : ℝ) * ε' ≤ #Q := by
    have := mul_le_mul_of_nonneg_left hε' (Nat.cast_nonneg (α := ℝ) #Q)
    simpa using this
  refine ⟨uniform_on_subcells D h.1 hX hY (hcX.trans (hle X)) (hcY.trans (hle Y)) hcX hcY h2, ?_,
    hout, hin⟩
  have h₁ := h.1 X hX Y hY (hcX.trans (hle X)) (hcY.trans (hle Y))
  have h₃ := h.2.1
  obtain ⟨a1, a2⟩ := abs_lt.mp h₁
  obtain ⟨b1, b2⟩ := abs_le.mp h₃
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Degrees into a disjoint union of cells. -/
theorem profile_biUnion {I : Type*} (s : Finset I) (Y : I → Finset V)
    (hY : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Y i) (Y j)) (Q : Finset V) {ε d : ℝ}
    (h : ∀ i ∈ s, |profileCount (Y i) Q - d * #(Y i)| ≤ ε * #(Y i)) :
    |profileCount (s.biUnion Y) Q - d * #(s.biUnion Y)| ≤ ε * #(s.biUnion Y) := by
  have h₁ : profileCount (s.biUnion Y) Q = ∑ i ∈ s, profileCount (Y i) Q := by
    unfold profileCount
    rw [biUnion_inter, card_biUnion (fun i hi j hj hij =>
      (hY i hi j hj hij).mono inter_subset_left inter_subset_left)]
    push_cast
    rfl
  have h₂ : (#(s.biUnion Y) : ℝ) = ∑ i ∈ s, (#(Y i) : ℝ) := by
    rw [card_biUnion hY]
    push_cast
    rfl
  rw [h₁, h₂, mul_sum, mul_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

end CKLOT
