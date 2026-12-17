/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipApproxStep
public import CKLOTMain.Bipartite.BipCycDecomp

/-!
# The approximate decomposition after deleting the robustly decomposable graph (§4.7, Step 5)

`approx_weak`: the graph `G₄ = G₁ - G^rob` has degree `D + 2r` on `A ∪ B` and `D` on the exceptional
set. We redistribute the exceptional vertices (maximum cut), remove a few Hamilton cycles by
Lemma 4.2.11 to get a bi-framework, and apply `approx_step`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- `D / 2` edge-disjoint Hamilton cycles of `G` containing all edges that do not join `A` to `B`. -/
def HasApprox (G : SimpleGraph V) (D : ℕ) (A B : Finset V) : Prop :=
  ∃ T : Fin (D / 2) → List V,
    (∀ i, (T i).Nodup ∧ (∀ v, v ∈ T i) ∧ CycChain G.Adj (T i)) ∧
    (∀ i j, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v) ∧
    ∀ u v, G.Adj u v → (∀ i, ¬ CycAdj (T i) u v) → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

theorem HasApprox.symm {G : SimpleGraph V} {D : ℕ} {A B : Finset V} (h : HasApprox G D A B) :
    HasApprox G D B A := by
  obtain ⟨T, h₁, h₂, h₃⟩ := h
  exact ⟨T, h₁, h₂, fun u v h h' => (h₃ u v h h').symm⟩

/-- Removing edge-disjoint Hamilton cycles first. -/
theorem HasApprox.of_delCyc {G : SimpleGraph V} {D r : ℕ} {A B : Finset V} {T : ℕ → List V}
    (h : HasApprox (delCyc G T r) (D - 2 * r) A B) (hr : 2 * r ≤ D)
    (hT : ∀ i < r, (T i).Nodup ∧ (∀ v, v ∈ T i) ∧ CycChain G.Adj (T i))
    (hd : ∀ i < r, ∀ j < r, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v) :
    HasApprox G D A B := by
  obtain ⟨T', h₁, h₂, h₃⟩ := h
  have hcard : Fintype.card (Fin r ⊕ Fin ((D - 2 * r) / 2)) = D / 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let S : Fin r ⊕ Fin ((D - 2 * r) / 2) → List V := Sum.elim (fun i => T i) T'
  have hS : ∀ i, (S i).Nodup ∧ (∀ v, v ∈ S i) ∧ CycChain G.Adj (S i) := by
    rintro (i | i)
    · exact hT i i.2
    · exact ⟨(h₁ i).1, (h₁ i).2.1, cycChain_imp' (fun a b h => h.1) (h₁ i).2.2⟩
  have hno (i : Fin r) (j) (u v) (h : CycAdj (T i) u v) (h' : CycAdj (T' j) u v) : False :=
    ((h₁ j).2.2.cycAdj_le (fun a b h => h.symm) h').2 ⟨i, i.2, h⟩
  have hSd : ∀ i j, i ≠ j → ∀ u v, CycAdj (S i) u v → ¬ CycAdj (S j) u v := by
    rintro (i | i) (j | j) hij u v h h'
    · exact hd i i.2 j j.2 (fun h => hij (congrArg Sum.inl (Fin.ext h))) u v h h'
    · exact hno i j u v h h'
    · exact hno j i u v h' h
    · exact h₂ i j (fun h => hij (congrArg Sum.inr h)) u v h h'
  refine ⟨fun i => S (e i), fun i => hS _, fun i j hij => hSd _ _ (e.injective.ne hij), ?_⟩
  intro u v huv hnot
  have hnot' (i) : ¬ CycAdj (S i) u v := by
    have : ¬ CycAdj (S (e (e.symm i))) u v := hnot (e.symm i)
    rwa [Equiv.apply_symm_apply] at this
  exact h₃ u v ⟨huv, fun ⟨j, hj, h⟩ => hnot' (.inl ⟨j, hj⟩) h⟩ (fun i => hnot' (.inr i))

theorem neighboursIn_add_compl (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) :
    neighboursIn G X v + neighboursIn G Xᶜ v = G.degree v := by
  unfold neighboursIn
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_filter_add_card_filter_not (s := G.neighborFinset v) (p := fun y => y ∈ X)]
  simp only [mem_compl]

/-- The weak framework of a partition whose exceptional vertices prefer the other side. -/
theorem weakFramework_of_cut {G : SimpleGraph V} [DecidableRel G.Adj] {K D rs : ℕ} {β : ℝ}
    {A A₀ B B₀ : Finset V} (hβ : 0 ≤ β) (hpart : IsPart4 A A₀ B B₀) (hAB : #A = #B) (hK : K ∣ #A)
    (hsmall : 4 * ((#A₀ + #B₀ : ℕ) : ℝ) ≤ β * Fintype.card V)
    (hA : ∀ v ∈ A, 4 * (neighboursIn G A v : ℝ) ≤ β * Fintype.card V)
    (hB : ∀ v ∈ B, 4 * (neighboursIn G B v : ℝ) ≤ β * Fintype.card V)
    (hdeg : ∀ v ∈ A ∪ B, G.degree v = D + 2 * rs) (hdeg0 : ∀ v ∈ A₀ ∪ B₀, G.degree v = D)
    (hD : β * Fintype.card V ≤ D)
    (h₁ : ∀ v ∈ A₀, neighboursIn G (A ∪ A₀) v ≤ neighboursIn G (B ∪ B₀) v)
    (h₂ : ∀ v ∈ B₀, neighboursIn G (B ∪ B₀) v ≤ neighboursIn G (A ∪ A₀) v) :
    IsWeakFramework G G β β K D A A₀ B B₀ := by
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hsum := hpart.card_sum
  have hsumR : (#A : ℝ) + #A₀ + #B + #B₀ = n := by rw [hndef]; exact_mod_cast hsum
  have hA0 : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
  have hAn : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  have hBn : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
  push_cast at hsmall
  have hβn : 0 ≤ β * n := mul_nonneg hβ hn0
  have inA (v) (hv : v ∈ A) : 2 * (neighboursIn G (A ∪ A₀) v : ℝ) ≤ β * n := by
    have h : (neighboursIn G (A ∪ A₀) v : ℝ) ≤ neighboursIn G A v + #A₀ := by
      exact_mod_cast neighboursIn_union_le_card G A A₀ v
    linarith [hA v hv]
  have inB (v) (hv : v ∈ B) : 2 * (neighboursIn G (B ∪ B₀) v : ℝ) ≤ β * n := by
    have h : (neighboursIn G (B ∪ B₀) v : ℝ) ≤ neighboursIn G B v + #B₀ := by
      exact_mod_cast neighboursIn_union_le_card G B B₀ v
    linarith [hB v hv]
  have epairs (X X₀ : Finset V) (hXd : Disjoint X X₀) (hXn : (#X : ℝ) ≤ n)
      (hX₀ : 4 * (#X₀ : ℝ) ≤ β * n)
      (hin : ∀ v ∈ X, 2 * (neighboursIn G (X ∪ X₀) v : ℝ) ≤ β * n) :
      (#(pairs G (X ∪ X₀) (X ∪ X₀)) : ℝ) ≤ 2 * β * n ^ 2 := by
    rw [card_pairs, sum_union hXd]
    push_cast
    have s₁ : ∑ v ∈ X, (neighboursIn G (X ∪ X₀) v : ℝ) ≤ #X * (β * n / 2) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun v hv => by linarith [hin v hv]
    have s₂ : ∑ v ∈ X₀, (neighboursIn G (X ∪ X₀) v : ℝ) ≤ #X₀ * n := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun v _ => ?_
      rw [hndef]
      exact_mod_cast (DenseHamDecomp.neighboursIn_le_card G (X ∪ X₀) v).trans (card_le_univ _)
    have s₃ : #X * (β * n / 2) ≤ n * (β * n / 2) := mul_le_mul_of_nonneg_right hXn (by linarith)
    have s₄ : #X₀ * n ≤ β * n / 4 * n := mul_le_mul_of_nonneg_right (by linarith) hn0
    have s₅ : 0 ≤ β * n ^ 2 := by positivity
    nlinarith
  have hdegD (v : V) : D ≤ G.degree v := by
    by_cases h : v ∈ A ∪ B
    · rw [hdeg v h]
      omega
    · refine (hdeg0 v ?_).ge
      by_cases h' : v ∈ A ∪ A₀
      · rcases mem_union.1 h' with h' | h'
        · exact absurd (mem_union_left _ h') h
        · exact mem_union_left _ h'
      · have : v ∈ B ∪ B₀ := by rw [← hpart.compl_eq]; exact mem_compl.2 h'
        rcases mem_union.1 this with h' | h'
        · exact absurd (mem_union_right _ h') h
        · exact mem_union_right _ h'
  have half (X Y : Finset V) (hXY : Xᶜ = Y) (v : V) (h : neighboursIn G X v ≤ neighboursIn G Y v) :
      2 * neighboursIn G X v ≤ G.degree v := by
    have := neighboursIn_add_compl G X v
    rw [hXY] at this
    omega
  have halfIn (X : Finset V) (v : V) (h : 2 * (neighboursIn G X v : ℝ) ≤ β * n) :
      2 * neighboursIn G X v ≤ G.degree v := by
    have : ((2 * neighboursIn G X v : ℕ) : ℝ) ≤ D := by
      push_cast
      linarith
    exact (Nat.cast_le.1 this).trans (hdegD v)
  have hc : (B ∪ B₀)ᶜ = A ∪ A₀ := by rw [← hpart.compl_eq, compl_compl]
  refine ⟨⟨hpart, le_rfl, isBalanced_of_degrees hpart hAB hdeg0 hdeg,
    epairs A A₀ hpart.1 (by linarith) (by linarith) inA,
    epairs B B₀ hpart.2.1 (by linarith) (by linarith) inB, hAB, hK, ?_, fun v hv => ?_,
    fun v hv => ?_⟩, fun v hv => ?_, fun v hv => ?_⟩
  · push_cast
    linarith
  · have : (0 : ℝ) ≤ neighboursIn G (A ∪ A₀) v := Nat.cast_nonneg _
    linarith [inA v hv]
  · have : (0 : ℝ) ≤ neighboursIn G (B ∪ B₀) v := Nat.cast_nonneg _
    linarith [inB v hv]
  · rcases mem_union.1 hv with hv | hv
    · exact halfIn _ v (inA v hv)
    · exact half _ _ hpart.compl_eq v (h₁ v hv)
  · rcases mem_union.1 hv with hv | hv
    · exact halfIn _ v (inB v hv)
    · exact half _ _ hc v (h₂ v hv)

/-- **Memoir §4.7, Steps 5–7.** -/
theorem approx_weak (θ : ℝ) (hθ : 0 < θ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 10000000000000 ∧ ∃ n₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D rs : ℕ) (A A₀ B B₀ : Finset V), n₀ ≤ Fintype.card V → IsPart4 A A₀ B B₀ → #A = #B →
      K ∣ #A → Even D → ((#A₀ + #B₀ : ℕ) : ℝ) ≤ β * Fintype.card V →
      (∀ v ∈ A, (neighboursIn G A v : ℝ) ≤ β * Fintype.card V) →
      (∀ v ∈ B, (neighboursIn G B v : ℝ) ≤ β * Fintype.card V) →
      (∀ v ∈ A ∪ B, G.degree v = D + 2 * rs) → (∀ v ∈ A₀ ∪ B₀, G.degree v = D) →
      (21 / 50 : ℝ) * Fintype.card V ≤ D → D + 2 * rs ≤ #A →
      (1 - 1 / 20000000000) * (#A : ℝ) ≤ (D + 2 * rs : ℕ) → θ * Fintype.card V ≤ 2 * rs →
      HasApprox G D A B := by
  obtain ⟨K, hK, β, hβ, hβ1, N₁, hN₁⟩ := approx_step.{u} θ hθ
  obtain ⟨N₂, hN₂⟩ := lemma_4_2_11.{u} (1 / 8) (by norm_num) (by norm_num)
  refine ⟨K, hK, β / 4, by positivity, by linarith, max N₁ (max (4 * N₂) 3), ?_⟩
  intro V _ _ G _ D rs A A₀ B B₀ hn hpart hAB hKA hDe hsmall hA hB hdeg hdeg0 hD hDA hDμ hrs
  have hn₁ : N₁ ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn₂ : 4 * N₂ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : 3 ≤ Fintype.card V := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnpos : (0 : ℝ) < Fintype.card V := by
    have : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn₃
    linarith
  have hn₂R : 4 * (N₂ : ℝ) ≤ Fintype.card V := by exact_mod_cast hn₂
  have hβn : β * Fintype.card V ≤ 1 / 10000000000000 * Fintype.card V :=
    mul_le_mul_of_nonneg_right hβ1 hnpos.le
  -- one orientation of the two sides
  have main (A A₀ B B₀ : Finset V) (hW : IsWeakFramework G G β β K D A A₀ B B₀) (hBA : #B₀ ≤ #A₀)
      (hdeg : ∀ v ∈ A ∪ B, G.degree v = D + 2 * rs) (hdeg0 : ∀ v ∈ A₀ ∪ B₀, G.degree v = D)
      (hDA : D + 2 * rs ≤ #A) (hDμ : (1 - 1 / 20000000000) * (#A : ℝ) ≤ (D + 2 * rs : ℕ)) :
      HasApprox G D A B := by
    have hsum := hW.part.card_sum
    have hsumR : (#A : ℝ) + #A₀ + #B + #B₀ = Fintype.card V := by exact_mod_cast hsum
    have hABR : (#A : ℝ) = #B := by exact_mod_cast hW.card_eq
    have hs := hW.small
    push_cast at hs hDμ
    have hA0 : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
    have hB0 : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
    have hAlo : (Fintype.card V : ℝ) / 4 ≤ #A := by linarith
    have hdegD (v : V) : D ≤ G.degree v := by
      by_cases h : v ∈ A ∪ B
      · rw [hdeg v h]
        omega
      · refine (hdeg0 v ?_).ge
        by_cases h' : v ∈ A ∪ A₀
        · rcases mem_union.1 h' with h' | h'
          · exact absurd (mem_union_left _ h') h
          · exact mem_union_left _ h'
        · have : v ∈ B ∪ B₀ := by rw [← hW.part.compl_eq]; exact mem_compl.2 h'
          rcases mem_union.1 this with h' | h'
          · exact absurd (mem_union_right _ h') h
          · exact mem_union_right _ h'
    obtain ⟨r, hr, hrD, T, hBF, hT, hTd, -, -⟩ := hN₂ G G β β K D A A₀ B B₀ hW hBA
      (by have : (N₂ : ℝ) ≤ #A := by linarith
          exact_mod_cast this)
      (by have : ((14 * (#A₀ + #B₀) : ℕ) : ℝ) ≤ D := by push_cast; linarith
          exact_mod_cast this)
      (by linarith) (by linarith) (by push_cast; linarith)
      (fun v => by
        have : (D : ℝ) ≤ G.degree v := Nat.cast_le.2 (hdegD v)
        linarith)
    have hdel := degree_delCyc_eq G hT hTd hn₃
    have hcast : ((D - 2 * r : ℕ) : ℝ) = D - 2 * r := by
      rw [Nat.cast_sub hrD]
      push_cast
      ring
    refine HasApprox.of_delCyc (T := T) (r := r) ?_ hrD hT hTd
    exact hN₁ (delCyc G T r) (D - 2 * r) rs A A₀ B B₀ hn₁ hBF
      ((Nat.even_sub hrD).2 ⟨fun _ => even_two_mul r, fun _ => hDe⟩)
      (fun v hv => by have h := hdel v; have h' := hdeg v hv; omega)
      (fun v hv => by have h := hdel v; have h' := hdeg0 v hv; omega)
      (by rw [hcast]; linarith) (by omega)
      (by rw [Nat.cast_add, hcast]; push_cast; linarith) hrs
  -- the maximum cut
  obtain ⟨X, hX₁, -, hX₂, hX₃⟩ := exists_switched G (A ∪ A₀) (A₀ ∪ B₀)
  have hAnot (v) (hv : v ∈ A) : v ∉ A₀ ∪ B₀ := by
    intro h
    rcases mem_union.1 h with h | h
    · exact disjoint_left.1 hpart.1 hv h
    · have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.compl_eq]; exact mem_union_right _ h
      exact (mem_compl.1 this) (mem_union_left _ hv)
  have hBnot (v) (hv : v ∈ B) : v ∉ A₀ ∪ B₀ := by
    intro h
    rcases mem_union.1 h with h | h
    · have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.compl_eq]; exact mem_union_left _ hv
      exact (mem_compl.1 this) (mem_union_right _ h)
    · exact disjoint_left.1 hpart.2.1 hv h
  have hBX (v) (hv : v ∈ B) : v ∉ A ∪ A₀ := by
    have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.compl_eq]; exact mem_union_left _ hv
    exact mem_compl.1 this
  have hXA : A ∪ X ∩ (A₀ ∪ B₀) = X := by
    ext v
    rw [mem_union, mem_inter]
    constructor
    · rintro (h | h)
      · exact (hX₁ v (hAnot v h)).2 (mem_union_left _ h)
      · exact h.1
    · intro h
      by_cases h' : v ∈ A₀ ∪ B₀
      · exact Or.inr ⟨h, h'⟩
      · rcases mem_union.1 ((hX₁ v h').1 h) with h'' | h''
        · exact Or.inl h''
        · exact absurd (mem_union_left _ h'') h'
  have hXB : B ∪ (A₀ ∪ B₀) \ X = Xᶜ := by
    ext v
    rw [mem_union, mem_sdiff, mem_compl]
    constructor
    · rintro (h | h)
      · exact fun hX => hBX v h ((hX₁ v (hBnot v h)).1 hX)
      · exact h.2
    · intro h
      by_cases h' : v ∈ A₀ ∪ B₀
      · exact Or.inr ⟨h', h⟩
      · have h₁ : v ∉ A ∪ A₀ := fun h₂ => h ((hX₁ v h').2 h₂)
        have h₂ : v ∈ B ∪ B₀ := by rw [← hpart.compl_eq]; exact mem_compl.2 h₁
        rcases mem_union.1 h₂ with h₂ | h₂
        · exact Or.inl h₂
        · exact absurd (mem_union_right _ h₂) h'
  have hpart' : IsPart4 A (X ∩ (A₀ ∪ B₀)) B ((A₀ ∪ B₀) \ X) := by
    refine ⟨disjoint_left.2 fun v h h' => hAnot v h (mem_inter.1 h').2,
      disjoint_left.2 fun v h h' => hBnot v h (mem_sdiff.1 h').1, ?_⟩
    rw [hXA, hXB]
  have hcard0 : #(X ∩ (A₀ ∪ B₀)) + #((A₀ ∪ B₀) \ X) ≤ #A₀ + #B₀ := by
    rw [inter_comm, card_inter_add_card_sdiff]
    exact card_union_le _ _
  have hcard0R : ((#(X ∩ (A₀ ∪ B₀)) + #((A₀ ∪ B₀) \ X) : ℕ) : ℝ) ≤ (#A₀ + #B₀ : ℕ) :=
    Nat.cast_le.2 hcard0
  have hdeg0' : ∀ v ∈ X ∩ (A₀ ∪ B₀) ∪ (A₀ ∪ B₀) \ X, G.degree v = D := by
    intro v hv
    refine hdeg0 v ?_
    rcases mem_union.1 hv with h | h
    · exact (mem_inter.1 h).2
    · exact (mem_sdiff.1 h).1
  have h₁ : ∀ v ∈ X ∩ (A₀ ∪ B₀), neighboursIn G (A ∪ X ∩ (A₀ ∪ B₀)) v ≤
      neighboursIn G (B ∪ (A₀ ∪ B₀) \ X) v := by
    intro v hv
    rw [hXA, hXB]
    exact hX₂ v (mem_inter.1 hv).2 (mem_inter.1 hv).1
  have h₂ : ∀ v ∈ (A₀ ∪ B₀) \ X, neighboursIn G (B ∪ (A₀ ∪ B₀) \ X) v ≤
      neighboursIn G (A ∪ X ∩ (A₀ ∪ B₀)) v := by
    intro v hv
    rw [hXA, hXB]
    exact hX₃ v (mem_sdiff.1 hv).1 (mem_sdiff.1 hv).2
  have hA' : ∀ v ∈ A, 4 * (neighboursIn G A v : ℝ) ≤ β * Fintype.card V := fun v hv => by
    linarith [hA v hv]
  have hB' : ∀ v ∈ B, 4 * (neighboursIn G B v : ℝ) ≤ β * Fintype.card V := fun v hv => by
    linarith [hB v hv]
  rcases le_total #((A₀ ∪ B₀) \ X) #(X ∩ (A₀ ∪ B₀)) with h | h
  · exact main A _ B _ (weakFramework_of_cut hβ.le hpart' hAB hKA (by linarith) hA' hB' hdeg hdeg0'
      (by linarith) h₁ h₂) h hdeg hdeg0' hDA hDμ
  · have hpart'' : IsPart4 B ((A₀ ∪ B₀) \ X) A (X ∩ (A₀ ∪ B₀)) :=
      ⟨hpart'.2.1, hpart'.1, by rw [hXA, hXB, compl_compl]⟩
    have hdeg' : ∀ v ∈ B ∪ A, G.degree v = D + 2 * rs := fun v hv =>
      hdeg v (by rwa [union_comm] at hv)
    have hdeg0'' : ∀ v ∈ (A₀ ∪ B₀) \ X ∪ X ∩ (A₀ ∪ B₀), G.degree v = D := fun v hv =>
      hdeg0' v (by rwa [union_comm] at hv)
    refine (main B _ A _ (weakFramework_of_cut hβ.le hpart'' hAB.symm (hAB ▸ hKA) ?_ hB' hA' hdeg'
      hdeg0'' (by linarith) h₂ h₁) h hdeg' hdeg0'' (hAB ▸ hDA) (hAB ▸ hDμ)).symm
    rw [add_comm #((A₀ ∪ B₀) \ X)]
    linarith

end CKLOT
