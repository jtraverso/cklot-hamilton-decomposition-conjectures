/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipStatement135
public import CKLOTMain.Bipartite.BipTheorem135Aux

@[expose] public section

/-!
# Theorem 1.3.5

`theorem135 : Theorem135`: every `D`-regular `εex`-bipartite graph on `n ≥ n₀` vertices with `D` even
and `D ≥ (1/2 - εex) n` has a Hamilton decomposition (memoir §4.7).

`core135` treats a regular graph that is part of a bi-framework: localized exceptional systems
(`exists_loc_bes_family`), the robustly decomposable graph (`exists_bip_grob`), the approximate
decomposition of the rest (`approx_weak`), and the robust decomposition of the leftover.
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore OverfullWork.DirectedRobustExpansion
open scoped Classical

attribute [-instance] Subtype.instDecidableEq

universe u

/-- `k` edge-disjoint Hamilton cycles of `G`. -/
def HamFam {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ T : Fin k → List V, (∀ i, (T i).Nodup ∧ ∀ v, v ∈ T i) ∧
    (∀ i u v, CycAdj (T i) u v → G.Adj u v) ∧
    ∀ i j, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v

/-- Edge-disjoint graphs give disjoint families. -/
theorem HamFam.add {V : Type*} {G G₁ G₂ : SimpleGraph V} {k₁ k₂ k : ℕ} (h₁ : HamFam G₁ k₁)
    (h₂ : HamFam G₂ k₂) (hk : k₁ + k₂ = k) (hG₁ : G₁ ≤ G) (hG₂ : G₂ ≤ G)
    (hd : ∀ u v, G₁.Adj u v → ¬ G₂.Adj u v) : HamFam G k := by
  obtain ⟨T₁, a₁, a₂, a₃⟩ := h₁
  obtain ⟨T₂, b₁, b₂, b₃⟩ := h₂
  have hcard : Fintype.card (Fin k₁ ⊕ Fin k₂) = k := by
    simpa using hk
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let T : Fin k₁ ⊕ Fin k₂ → List V := Sum.elim T₁ T₂
  have t₁ : ∀ i, (T i).Nodup ∧ ∀ v, v ∈ T i := by
    rintro (i | i)
    · exact a₁ i
    · exact b₁ i
  have t₂ : ∀ i u v, CycAdj (T i) u v → G.Adj u v := by
    rintro (i | i) u v h
    · exact hG₁ (a₂ i u v h)
    · exact hG₂ (b₂ i u v h)
  have t₃ : ∀ i j, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v := by
    rintro (i | i) (j | j) hij u v h h'
    · exact a₃ i j (fun h => hij (congrArg Sum.inl h)) u v h h'
    · exact hd u v (a₂ i u v h) (b₂ j u v h')
    · exact hd u v (a₂ j u v h') (b₂ i u v h)
    · exact b₃ i j (fun h => hij (congrArg Sum.inr h)) u v h h'
  exact ⟨fun i => T (e i), fun i => t₁ _, fun i => t₂ _, fun i j hij => t₃ _ _ (e.injective.ne hij)⟩

/-- Steps 5–8: the decomposition of `G` once `G^rob` is known. -/
theorem hamFam_of_grob {V : Type u} [Fintype V] [DecidableEq V] {G Rob : SimpleGraph V}
    [DecidableRel G.Adj] {I : Type*} {G₂ : V → V → Prop} {JJ : I → Finset (List V)} {A B : Finset V}
    {D N r : ℕ} (h3 : 3 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree D) (hDe : Even D)
    (hN : 2 * N ≤ D) (hR : IsGrob G₂ A B N r JJ Rob) (hle : Rob ≤ G)
    (ha : HasApprox (G \ Rob) (D - 2 * N) A B) : HamFam G (D / 2) := by
  obtain ⟨k, hk⟩ : ∃ k, k = (D - 2 * N) / 2 := ⟨_, rfl⟩
  unfold HasApprox at ha
  rw [← hk] at ha
  obtain ⟨T, t₁, t₂, t₃⟩ := ha
  set G₄ := G \ Rob with hG₄
  have hk2 : 2 * k + 2 * N = D := by
    obtain ⟨l, hl⟩ := hDe
    omega
  have hdeg₄ (v : V) : G₄.degree v + Rob.degree v = D := by
    have h := degree_sdiff_of_le hle v
    rw [hreg v] at h
    convert h
  let T' : ℕ → List V := fun j => if h : j < k then T ⟨j, h⟩ else []
  have hT' (j : ℕ) (h : j < k) : T' j = T ⟨j, h⟩ := dif_pos h
  let H := delCyc G₄ T' k
  have hH (u v : V) : H.Adj u v ↔ G₄.Adj u v ∧ ∀ i, ¬ CycAdj (T i) u v := by
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, fun i hi => h' ⟨i, i.2, by rw [hT' i i.2]; exact hi⟩⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, fun ⟨j, hj, hc⟩ => h' ⟨j, hj⟩ (by rw [hT' j hj] at hc; exact hc)⟩
  have hHdeg := degree_delCyc_eq G₄ (T := T') (r := k)
    (fun j hj => by rw [hT' j hj]; exact t₁ _)
    (fun i hi j hj hij u v => by
      rw [hT' i hi, hT' j hj]
      exact t₂ _ _ (fun h => hij (congrArg Fin.val h)) u v) h3
  have hHr (v : V) (hv : v ∈ A ∪ B) : H.degree v = 2 * r := by
    have h₁ : H.degree v + 2 * k = G₄.degree v := by convert hHdeg v
    have h₂ := hdeg₄ v
    have h₃ := hR.deg v hv
    omega
  obtain ⟨C, c₁, c₂, c₃⟩ := hR.dec H (fun u v h => t₃ u v ((hH u v).1 h).1 ((hH u v).1 h).2) hHr
    (fun u v h => ((hH u v).1 h).1.2)
  have fam₁ : HamFam (G₄ \ H) k := by
    refine ⟨T, fun i => ⟨(t₁ i).1, (t₁ i).2.1⟩, fun i u v h => ⟨?_, fun h' => ?_⟩, t₂⟩
    · exact (t₁ i).2.2.cycAdj_le (fun a b h => h.symm) h
    · exact ((hH u v).1 h').2 i h
  have fam₂ : HamFam (H ⊔ Rob) N := ⟨C, c₁, c₂, c₃⟩
  refine fam₁.add fam₂ (by omega) (fun u v h => h.1.1) (fun u v h => ?_) (fun u v h h' => ?_)
  · rcases h with h | h
    · exact ((hH u v).1 h).1.1
    · exact hle h
  · rcases h' with h' | h'
    · exact h.2 h'
    · exact h.1.2 h'

set_option maxHeartbeats 1600000 in
theorem core135 : ∃ Kst : ℕ, 0 < Kst ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 10000000000000 ∧ ∃ n₀ : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
      (A A₀ B B₀ : Finset V), n₀ ≤ Fintype.card V → IsBiFramework G β β Kst D A A₀ B B₀ → Even D →
      G.IsRegularOfDegree D → (1 / 2 - 3 * β) * (Fintype.card V : ℝ) ≤ D → HamFam G (D / 2) := by
  obtain ⟨f, -, hf0, hf42, ε, hε, hε1, hgrob⟩ := exists_bip_grob.{u} (1 / 10000000000000) (by norm_num)
    (by norm_num) 0
  have hf : 42 ≤ f := Nat.le_of_dvd hf0 hf42
  let K := f ^ 9
  have hK0 : 0 < K := pow_pos hf0 9
  haveI : NeZero K := ⟨hK0.ne'⟩
  have hfK : f ∣ K := dvd_pow_self f (by norm_num)
  have hKf : K / f = f ^ 8 := by
    change f ^ 9 / f = _
    rw [pow_succ, Nat.mul_div_cancel _ hf0]
  have hf8 : f * f ≤ f ^ 8 := by
    calc f * f = f ^ 2 := by ring
      _ ≤ f ^ 8 := Nat.pow_le_pow_right hf0 (by norm_num)
  have hf9 : f * f ≤ K := by
    calc f * f = f ^ 2 := by ring
      _ ≤ f ^ 9 := Nat.pow_le_pow_right hf0 (by norm_num)
  have hff : 1764 ≤ f * f := Nat.mul_le_mul hf hf
  have h7K : 7 ∣ K := (Nat.dvd_trans (by norm_num) hf42).trans hfK
  obtain ⟨ω, ξ, hω, hξ, m₀, hm₀⟩ := hgrob K hfK (by rw [hKf]; nlinarith) (by omega)
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK0
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf0
  obtain ⟨K₂, hK₂, β₂, hβ₂, -, n₂, hn₂⟩ := approx_weak.{u} (ξ / (2 * K)) (by positivity)
  have hKfe : Even (K * f) := by
    obtain ⟨l, hl⟩ := hf42
    exact ⟨K * (21 * l), by rw [hl]; ring⟩
  obtain ⟨β₁, hβ₁, hβ₁', n₁, hn₁⟩ := exists_loc_bes_family.{u} (K * f)
    (by nlinarith) hKfe (ω / (4 * K)) (by positivity)
  let β := min (min β₁ β₂) (min (ε / (20 * K * f)) (min (ξ / (4 * K)) (ω / (4 * K))))
  have hβ : 0 < β := lt_min (lt_min hβ₁ hβ₂) (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  have b₁ : β ≤ β₁ := (min_le_left _ _).trans (min_le_left _ _)
  have b₂ : β ≤ β₂ := (min_le_left _ _).trans (min_le_right _ _)
  have b₃ : β ≤ ε / (20 * K * f) := (min_le_right _ _).trans (min_le_left _ _)
  have b₄ : β ≤ ξ / (4 * K) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have b₅ : β ≤ ω / (4 * K) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hβ13 : β ≤ 1 / 10000000000000 := b₁.trans hβ₁'
  refine ⟨24 * f * K * K₂, by positivity, β, hβ, hβ13,
    max (max n₁ n₂) (max 3 (4 * K * m₀)), ?_⟩
  intro V _ _ G _ D A A₀ B B₀ hn hBF hDe hreg hD
  have hn1 : n₁ ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 : n₂ ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 : 3 ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn4 : 4 * K * m₀ ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn0 : 0 < n := by
    have : (3 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn3
    linarith
  have hβn : β * n ≤ 1 / 10000000000000 * n := mul_le_mul_of_nonneg_right hβ13 hn0.le
  have hβn0 : 0 < β * n := mul_pos hβ hn0
  have hpart := hBF.part
  have hsum := hpart.card_sum
  have hAB := hBF.card_eq
  have hsumR : (#A : ℝ) + #A₀ + #B + #B₀ = n := by rw [hndef]; exact_mod_cast hsum
  have hABR : (#A : ℝ) = #B := by exact_mod_cast hAB
  have hsmall := hBF.small
  have hsmallR : (#A₀ : ℝ) + #B₀ ≤ β * n := by
    push_cast at hsmall
    exact hsmall
  have hA0 : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
  have hAhi : (#A : ℝ) ≤ n / 2 := by linarith
  have hAlo : n / 4 ≤ (#A : ℝ) := by linarith
  -- degrees to the other side
  have hcA : (B ∪ B₀)ᶜ = A ∪ A₀ := by rw [← hpart.compl_eq, compl_compl]
  have other (X X₀ Y Y₀ : Finset V) (hX : (X ∪ X₀)ᶜ = Y ∪ Y₀) (v : V)
      (hv : (neighboursIn G (X ∪ X₀) v : ℝ) ≤ β * n) :
      (D : ℝ) ≤ β * n + neighboursIn G Y v + #Y₀ := by
    have h₁ := neighboursIn_add_compl G (X ∪ X₀) v
    rw [hX, hreg v] at h₁
    have h₂ := neighboursIn_union_le_card G Y Y₀ v
    have h₁R : (neighboursIn G (X ∪ X₀) v : ℝ) + neighboursIn G (Y ∪ Y₀) v = D := by
      exact_mod_cast h₁
    have h₂R : (neighboursIn G (Y ∪ Y₀) v : ℝ) ≤ neighboursIn G Y v + #Y₀ := by exact_mod_cast h₂
    linarith
  have hAne : 0 < #A := by
    have : (0 : ℝ) < #A := by linarith
    exact_mod_cast this
  have hDhi : (D : ℝ) ≤ #A + 2 * (β * n) := by
    obtain ⟨v, hv⟩ := card_pos.1 hAne
    have h₁ := other A A₀ B B₀ hpart.compl_eq v (hBF.intA v hv)
    have h₂ : (neighboursIn G B v : ℝ) ≤ #B := Nat.cast_le.2 (DenseHamDecomp.neighboursIn_le_card G B v)
    linarith
  -- the cluster size
  obtain ⟨a, ha⟩ := hBF.dvd
  let m := 24 * f * (K₂ * a)
  have hAm : #A = K * m := by
    rw [ha]
    ring
  have hmdiv : #A / K = m := by rw [hAm, Nat.mul_div_cancel_left _ hK0]
  have h24 : 24 ∣ m := ⟨f * (K₂ * a), by ring⟩
  have hfm : f ∣ m := ⟨24 * (K₂ * a), by ring⟩
  have hAmR : (#A : ℝ) = K * m := by exact_mod_cast hAm
  have hmlo : n ≤ 4 * K * m := by linarith
  have hm : m₀ ≤ m := by
    have h : ((4 * K * m₀ : ℕ) : ℝ) ≤ ((4 * K * m : ℕ) : ℝ) := by
      refine (Nat.cast_le.2 hn4).trans ?_
      push_cast
      exact hmlo
    exact Nat.le_of_mul_le_mul_left (Nat.cast_le.1 h) (by positivity)
  obtain ⟨r, r₃, sC, hr0, hrr, hrlo, hNhi, hmain⟩ := hm₀ m hm h24 hfm
  set N := f * f * r₃ + 7 * sC with hNdef
  have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have hm0R : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmA : (m : ℝ) ≤ #A := by
    rw [hAmR]
    exact le_mul_of_one_le_left hm0R hK1R
  -- the localized systems
  have hBF₁ : IsBiFramework G β₁ β₁ (K * f) D A A₀ B B₀ :=
    hBF.mono b₁ b₁ ⟨24 * K₂, by ring⟩
  obtain ⟨A', B', tK, J, j₁, j₂, j₃, j₄, j₅, j₆⟩ := hn₁ G D A A₀ B B₀ hn1 hBF₁ hDe
    (fun v => (hreg v).ge) (by linarith) (by linarith)
  have hmf : #A / (K * f) = m / f := by rw [← Nat.div_div_eq_div_mul, hmdiv]
  rw [hmf] at j₁
  obtain ⟨hKLM, u₁, u₂⟩ := klm_of_partition j₁ hfm
  rw [j₂] at u₁
  rw [j₃] at u₂
  set Asub : Fin K → Fin f → Finset V := fun i h => A' (finProdFinEquiv (i, h)) with hAsub
  set Bsub : Fin K → Fin f → Finset V := fun i h => B' (finProdFinEquiv (i, h)) with hBsub
  set Acl : Fin K → Finset V := fun i => univ.biUnion fun h => Asub i h with hAcl
  set Bcl : Fin K → Finset V := fun i => univ.biUnion fun h => Bsub i h with hBcl
  have hsel (x : ℕ) (hx : x ≤ N) : (x : ℝ) * f ^ 9 ≤ n / 1000 := by
    have h₁ : (x : ℝ) ≤ 7 * (1 / 10000000000000 * m) := (Nat.cast_le.2 hx).trans hNhi
    have h₂ : (x : ℝ) * K ≤ 7 * (1 / 10000000000000 * m) * K := mul_le_mul_of_nonneg_right h₁ hKR.le
    have h₃ : ((K : ℕ) : ℝ) = (f : ℝ) ^ 9 := by
      change ((f ^ 9 : ℕ) : ℝ) = _
      push_cast
      rfl
    rw [← h₃]
    have h₄ : 7 * (1 / 10000000000000 * (m : ℝ)) * K = 7 / 10000000000000 * #A := by
      rw [hAmR]
      ring
    rw [h₄] at h₂
    linarith
  have hr₃N : r₃ ≤ N := by
    have : r₃ ≤ f * f * r₃ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨JF, JC, f₁, f₂, f₃⟩ := exists_selection (Gu := G) (A₀ := A₀) (B₀ := B₀) (Acl := Acl)
    (Bcl := Bcl) (Asub := Asub) (Bsub := Bsub) (ε₀ := ω / (4 * K)) hfK h7K (by omega)
    (select_arith hf j₆ (hsel r₃ hr₃N)).1 (select_arith hf j₆ (hsel sC (by omega))).2
    (A' := A') (B' := B') (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i h v hv => mem_biUnion.2 ⟨h, mem_univ _, hv⟩)
    (fun i h v hv => mem_biUnion.2 ⟨h, mem_univ _, hv⟩) J
    (fun τ z => by rw [u₁, u₂]; exact j₄ τ z) j₅
  -- the bi-scheme
  have hKLM' : IsKLMPartition K f m (ω / (4 * K)) A₀ B₀ Acl Bcl Asub Bsub := by
    have hp := hKLM.part
    exact ⟨⟨hp.card_A, hp.card_B, hp.disj_A, hp.disj_B, hp.disj_AB, hp.disj_A_exc, hp.disj_B_exc,
      hp.disj_exc, hp.cover, (card_union_le _ _ |> Nat.cast_le.2 |>.trans hsmall).trans
        (mul_le_mul_of_nonneg_right b₅ hn0.le)⟩, hKLM.dvd, hKLM.cardA, hKLM.cardB, hKLM.subA,
      hKLM.subB, hKLM.disjA, hKLM.disjB⟩
  have hx : 5 * (β * n) * f ≤ ε * m := by
    have h₁ := mul_le_mul_of_nonneg_right b₃ hn0.le
    have h₂ : ε / (20 * K * f) * n = ε * n / (20 * K) / f := by
      field_simp
    rw [h₂, le_div_iff₀ hfR] at h₁
    have h₃ : ε * n / (20 * K) ≤ ε * m / 5 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hmlo hε.le
      linarith
    linarith
  have hSch : IsBiScheme (bipG G A B) K f m (ω / (4 * K)) ε A₀ B₀ Acl Bcl Asub Bsub := by
    have h := isBiScheme_bipG (G := G) (ε := ε) (x := 5 * (β * n)) hKLM' hf0
      (by
        rw [u₁, u₂]
        intro v hv
        have := other B B₀ A A₀ hcA v (hBF.intB v hv)
        linarith)
      (by
        rw [u₁, u₂]
        intro v hv
        have := other A A₀ B B₀ hpart.compl_eq v (hBF.intA v hv)
        linarith) hx
    rw [u₁, u₂] at h
    exact h
  have hωm : ω / (4 * K) * Fintype.card V ≤ ω * m := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hmlo hω.le
    linarith
  obtain ⟨Rob, hRob⟩ := hmain (bipG G A B) G hSch (by positivity) hωm f₁ f₂ f₃
  rw [u₁, u₂] at hRob
  have hRle : Rob ≤ G := by
    intro u v h
    rcases hRob.edges u v h with h | ⟨i, h⟩
    · exact h.1
    · rcases i with i | i
      · exact psAdj_rel (f₁.sys i.1 i.2.2 i.2.1) (fun a b h => h.symm) h
      · exact psAdj_rel (f₂.sys i.1 i.2.2 i.2.1) (fun a b h => h.symm) h
  -- sizes
  have hNR : (N : ℝ) ≤ 7 / 10000000000000 * n := by
    have h₁ : 7 * (1 / 10000000000000 * (m : ℝ)) ≤ 7 / 10000000000000 * n := by linarith
    exact hNhi.trans h₁
  have hN2 : 2 * N ≤ D := by
    have : ((2 * N : ℕ) : ℝ) ≤ D := by
      push_cast
      linarith
    exact_mod_cast this
  have hNr : 4 * r ≤ N := by
    have : 4 * r₃ ≤ f * f * r₃ := Nat.mul_le_mul_right _ (by omega)
    omega
  have hNrR : 4 * (r : ℝ) ≤ N := by exact_mod_cast hNr
  have hξr : ξ * n ≤ 4 * K * r := by
    have h₁ := mul_le_mul_of_nonneg_left hmlo hξ.le
    have h₂ := mul_le_mul_of_nonneg_left hrlo (show (0 : ℝ) ≤ 4 * K by positivity)
    linarith
  have hβr : β * n ≤ r := by
    have h₁ := mul_le_mul_of_nonneg_right b₄ hn0.le
    rw [div_mul_eq_mul_div] at h₁
    refine h₁.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcast : ((D - 2 * N : ℕ) : ℝ) = D - 2 * N := by
    rw [Nat.cast_sub hN2]
    push_cast
    ring
  have hdeg₄ (v : V) : (G \ Rob).degree v + Rob.degree v = D := by
    have h := degree_sdiff_of_le hRle v
    rw [hreg v] at h
    convert h
  have hin (X Y : Finset V) (hXY : X ⊆ Y) (v : V) (h : (neighboursIn G Y v : ℝ) ≤ β * n) :
      (neighboursIn (G \ Rob) X v : ℝ) ≤ β₂ * n := by
    have h₁ : neighboursIn (G \ Rob) X v ≤ neighboursIn G X v :=
      neighboursIn_mono_graph sdiff_le X v
    have h₂ : neighboursIn G X v ≤ neighboursIn G Y v := neighboursIn_mono G hXY v
    exact ((Nat.cast_le.2 (h₁.trans h₂)).trans h).trans (mul_le_mul_of_nonneg_right b₂ hn0.le)
  have happ : HasApprox (G \ Rob) (D - 2 * N) A B := by
    refine hn₂ (G \ Rob) (D - 2 * N) r A A₀ B B₀ hn2 hpart hAB
      ⟨24 * f * K * a, by rw [ha]; ring⟩ ?_ (hsmall.trans (mul_le_mul_of_nonneg_right b₂ hn0.le))
      (fun v hv => hin A _ subset_union_left v (hBF.intA v hv))
      (fun v hv => hin B _ subset_union_left v (hBF.intB v hv)) (fun v hv => ?_) (fun v hv => ?_)
      ?_ ?_ ?_ ?_
    · exact (Nat.even_sub hN2).2 ⟨fun _ => even_two_mul N, fun _ => hDe⟩
    · have h₁ := hdeg₄ v
      have h₂ := hRob.deg v hv
      omega
    · have h₁ := hdeg₄ v
      have h₂ := hRob.degV v (fun h => by
        have hA₀' : v ∈ A₀ → v ∉ B := fun h₁ h₂ => by
          have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.compl_eq]; exact mem_union_left _ h₂
          exact (mem_compl.1 this) (mem_union_right _ h₁)
        have hB₀' : v ∈ B₀ → v ∉ A := fun h₁ h₂ => by
          have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.compl_eq]; exact mem_union_right _ h₁
          exact (mem_compl.1 this) (mem_union_left _ h₂)
        rcases mem_union.1 h with h | h <;> rcases mem_union.1 hv with hv | hv
        · exact disjoint_left.1 hpart.1 h hv
        · exact hB₀' hv h
        · exact hA₀' hv h
        · exact disjoint_left.1 hpart.2.1 h hv)
      omega
    · rw [hcast]
      linarith
    · have : ((D - 2 * N + 2 * r : ℕ) : ℝ) ≤ #A := by
        rw [Nat.cast_add, hcast]
        push_cast
        linarith
      exact_mod_cast this
    · rw [Nat.cast_add, hcast]
      push_cast
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
  exact hamFam_of_grob hn3 hreg hDe hN2 hRob hRle happ

/-- **Theorem 1.3.5.** -/
theorem theorem135_spec : Theorem135.{u} := by
  obtain ⟨Kst, hKst, β, hβ, hβ1, n₁, hn₁⟩ := core135.{u}
  obtain ⟨Na, hNa⟩ := cor_4_2_12.{u} (1 / 8) (by norm_num) (by norm_num)
  let t := β / 32
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 / 1000000 := by
    change β / 32 ≤ _
    linarith
  have htt : t ^ 2 ≤ t / 1000000 := by
    have := mul_le_mul_of_nonneg_left ht1 ht.le
    rw [pow_two]
    linarith
  have htβ : t = β / 32 := rfl
  refine ⟨t ^ 2, by positivity, max n₁ (max (4 * Na + 3) ⌈4 * (Kst : ℝ) / β⌉₊), ?_⟩
  intro V _ _ G _ D hn hDe hD hreg hbip
  have h₁ : n₁ ≤ Fintype.card V := (le_max_left _ _).trans hn
  have h₂ : 4 * Na + 3 ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h₃ : 4 * (Kst : ℝ) / β ≤ Fintype.card V :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  rw [div_le_iff₀ hβ] at h₃
  have h3 : 3 ≤ Fintype.card V := by omega
  have h₂R : 4 * (Na : ℝ) + 3 ≤ Fintype.card V := by exact_mod_cast h₂
  have hNa0 : (0 : ℝ) ≤ Na := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  have e₁ : t ^ 2 * Fintype.card V ≤ t / 1000000 * Fintype.card V :=
    mul_le_mul_of_nonneg_right htt hn0.le
  have e₂ : t * Fintype.card V ≤ 1 / 1000000 * Fintype.card V := mul_le_mul_of_nonneg_right ht1 hn0.le
  have e₃ : β * Fintype.card V ≤ 1 / 10000000000000 * Fintype.card V :=
    mul_le_mul_of_nonneg_right hβ1 hn0.le
  have e₄ : t * Fintype.card V = β * Fintype.card V / 32 := by
    rw [htβ]
    ring
  have e₅ : 0 < β * Fintype.card V := mul_pos hβ hn0
  obtain ⟨A, A₀, B, B₀, r, hr, hrD, T, hBF, -, -, hT, hTd, -, -⟩ := hNa G G (t ^ 2) t β β Kst D hKst
    ht (by positivity) le_rfl (by rw [htβ]; linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hbip le_rfl hreg (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
    (fun v => by rw [hreg v]; linarith)
  have hdel := degree_delCyc_eq G hT hTd h3
  have hregG₁ : (delCyc G T r).IsRegularOfDegree (D - 2 * r) := fun v => by
    have h := hdel v
    rw [hreg v] at h
    omega
  have fam₂ := hn₁ (delCyc G T r) (D - 2 * r) A A₀ B B₀ h₁ hBF
    ((Nat.even_sub hrD).2 ⟨fun _ => even_two_mul r, fun _ => hDe⟩) hregG₁ (by
      rw [Nat.cast_sub hrD]
      push_cast
      linarith)
  have fam₁ : HamFam (G \ delCyc G T r) r := by
    refine ⟨fun i => T i, fun i => ⟨(hT i i.2).1, (hT i i.2).2.1⟩, fun i u v h => ⟨?_, fun h' => ?_⟩,
      fun i j hij => hTd i i.2 j j.2 (fun h => hij (Fin.ext h))⟩
    · exact (hT i i.2).2.2.cycAdj_le (fun a b h => h.symm) h
    · exact h'.2 ⟨i, i.2, h⟩
  obtain ⟨T', t₁, t₂, t₃⟩ := fam₁.add (k := D / 2) fam₂ (by omega) sdiff_le (delCyc_le G T r)
    (fun u v h h' => h.2 h')
  exact hamiltonDecomposition_of_cycles h3 (by
    have h : 2 * (D / 2) = D := Nat.two_mul_div_two_of_even hDe
    rw [h]
    exact hreg) t₁ t₂ t₃

/-- **Theorem 1.3.5** (the statement of `Theorem135`, written out). -/
theorem theorem135 : ∃ εex : ℝ, 0 < εex ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), n₀ ≤ Fintype.card V → Even D →
    (1 / 2 - εex) * (Fintype.card V : ℝ) ≤ D → G.IsRegularOfDegree D → IsEpsBipartite G εex →
    Nonempty (OverfullWork.DirectedRobustExpansion.HamiltonDecomposition G (D / 2)) :=
  theorem135_spec

end CKLOT
