/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseHamDecomp.Main
public import CKLOTTwoCliques.TwoCliques.P4dSteps
public import CKLOTBipartite.BipBalanced

/-!
# Auxiliary facts for the assembly of Theorem 1.1.3 (memoir §1.3.1)

* `hamMatch_of_hamDecomp`, `hamMatch_of_hamDecomp_matching`: a Hamilton decomposition of `G`
  (resp. of `G − M` for a perfect matching `M`), in the format of PALOMAR-2026-11-22-000032, gives
  `HamMatchDecomp G k 0` (resp. `HamMatchDecomp G k 1`).
* `isRealRobust_sdiff_matching`: removing a perfect matching from a robust `(ν, τ)`-expander
  leaves a robust `(ν/2, τ)`-expander when `νn ≥ 2`.
* `isEpsBipartite_of_closeBip`: a regular graph `ε`-close to `K_{n/2,n/2}` is `2ε`-bipartite
  when `n ≥ 1/ε` (memoir §1.3.1; via `2e(A) − 2e(B) = (|A| − |B|) D`).
* `exists_minCut`, `le_minCut`: a minimum cut exists, and it is at least `D` when `D ≥ ⌊n/2⌋`
  (Proposition 2.2.1(ii)).
* `two_clique_degree`: `D ≥ ⌊n/2⌋` and `nD` even imply `D ≥ n − 2⌊n/4⌋ − 1` ((1.3.1)).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore OverfullWork.DirectedRobustExpansion
open scoped Classical

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem degree_eq_card_filter (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    H.degree u = #(univ.filter (H.Adj u)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w; simp

/-- A spanning cycle of a `2`-regular graph, as a cyclic list whose `CycAdj` is the adjacency. -/
theorem cycle_of_factor (H : SimpleGraph V) (hdeg : ∀ v, H.degree v = 2)
    (hsp : HasSpanningCycle H.Adj) (h3 : 3 ≤ Fintype.card V) :
    ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T) ∧ 3 ≤ T.length ∧ ∀ u v, H.Adj u v ↔ CycAdj T u v := by
  obtain ⟨T, x, hnd, hall, hx, hch⟩ := hsp
  have hlen : T.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext v; simp [hall v]
  have hc : CycChain H.Adj T := by
    unfold CycChain
    cases T with
    | nil => simp at hx
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx
      simpa using hch
  refine ⟨T, hnd, hall, hlen ▸ h3, fun u v => ?_⟩
  exact rel_iff_cycAdj_of_deg (fun a b h => h.symm) hnd hc (hlen ▸ h3)
    (fun w _ => by rw [← degree_eq_card_filter, hdeg w]) (hall u)

/-- A Hamilton decomposition gives a decomposition into Hamilton cycles (no perfect matching). -/
theorem hamMatch_of_hamDecomp {G : SimpleGraph V} {k : ℕ} (P : HamiltonDecomposition G k)
    (h3 : 3 ≤ Fintype.card V) : HamMatchDecomp G k 0 := by
  have hc := fun i => cycle_of_factor (P.factor i) (P.degrees i) (P.spanning i) h3
  choose T hnd hall hlen hiff using hc
  refine ⟨T, fun t => t.elim0, fun s => ⟨hnd s, hall s, hlen s⟩, fun t => t.elim0,
    fun u v => ?_, fun s s' u v hss h h' => ?_, fun t => t.elim0, fun s t => t.elim0⟩
  · constructor
    · intro h
      obtain ⟨i, hi, -⟩ := P.partition u v h
      exact Or.inl ⟨i, (hiff i u v).1 hi⟩
    · rintro (⟨s, h⟩ | ⟨t, -⟩)
      · exact P.factor_le s ((hiff s u v).2 h)
      · exact t.elim0
  · have hs := (hiff s u v).2 h
    have hs' := (hiff s' u v).2 h'
    obtain ⟨i, -, huniq⟩ := P.partition u v (P.factor_le s hs)
    exact hss ((huniq s hs).trans (huniq s' hs').symm)

/-- A Hamilton decomposition of `G − M` for a perfect matching `M` gives a decomposition of `G`
into Hamilton cycles and one perfect matching. -/
theorem hamMatch_of_hamDecomp_matching {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) {k : ℕ} (P : HamiltonDecomposition (G \ M.spanningCoe) k)
    (h3 : 3 ≤ Fintype.card V) : HamMatchDecomp G k 1 := by
  have hc := fun i => cycle_of_factor (P.factor i) (P.degrees i) (P.spanning i) h3
  choose T hnd hall hlen hiff using hc
  have hm : ∀ v, ∃! w, M.Adj v w := fun v => hM.1 (hM.2 v)
  choose m hmA hmU using hm
  have hmm : ∀ v, m (m v) = v := fun v => (hmU (m v) v (hmA v).symm).symm
  have hcyc_not : ∀ s u v, CycAdj (T s) u v → ¬ M.Adj u v := by
    intro s u v h hM'
    have := P.factor_le s ((hiff s u v).2 h)
    exact ((SimpleGraph.sdiff_adj _ _ _ _).1 this).2 hM'
  refine ⟨T, fun _ => m, fun s => ⟨hnd s, hall s, hlen s⟩,
    fun _ v => ⟨hmm v, fun h => (M.adj_sub (hmA v)).ne h.symm⟩, fun u v => ?_,
    fun s s' u v hss h h' => ?_, fun t t' v htt => absurd (Subsingleton.elim t t') htt,
    fun s _ v h => hcyc_not s v (m v) h (hmA v)⟩
  · constructor
    · intro h
      by_cases hMuv : M.Adj u v
      · exact Or.inr ⟨0, (hmU u v hMuv).symm⟩
      · have h' : (G \ M.spanningCoe).Adj u v := by
          rw [SimpleGraph.sdiff_adj]; exact ⟨h, hMuv⟩
        obtain ⟨i, hi, -⟩ := P.partition u v h'
        exact Or.inl ⟨i, (hiff i u v).1 hi⟩
    · rintro (⟨s, h⟩ | ⟨t, rfl⟩)
      · exact ((SimpleGraph.sdiff_adj _ _ _ _).1 (P.factor_le s ((hiff s u (v)).2 h))).1
      · exact M.adj_sub (hmA u)
  · have hs := (hiff s u v).2 h
    have hs' := (hiff s' u v).2 h'
    obtain ⟨i, -, huniq⟩ := P.partition u v (P.factor_le s hs)
    exact hss ((huniq s hs).trans (huniq s' hs').symm)

/-- Removing a perfect matching from a robust expander. -/
theorem isRealRobust_sdiff_matching (G : SimpleGraph V) [DecidableRel G.Adj] {M : G.Subgraph}
    (hM : M.IsPerfectMatching) {ν τ : ℝ} (hν : 0 ≤ ν) (hνn : 2 ≤ ν * Fintype.card V)
    (hR : OverfullWork.RobustExpansion.IsRealRobust G ν τ) :
    OverfullWork.RobustExpansion.IsRealRobust (G \ M.spanningCoe) (ν / 2) τ := by
  intro S hlo hhi
  have h := hR S hlo hhi
  have hsub : OverfullWork.RobustExpansion.realNeighbourhood G ν S ⊆
      OverfullWork.RobustExpansion.realNeighbourhood (G \ M.spanningCoe) (ν / 2) S := by
    intro v hv
    simp only [OverfullWork.RobustExpansion.realNeighbourhood, mem_filter, mem_univ,
      true_and] at hv ⊢
    have hloss : neighboursIn G S v ≤ neighboursIn (G \ M.spanningCoe) S v + 1 := by
      obtain ⟨w, hw, huniq⟩ := hM.1 (hM.2 v)
      unfold neighboursIn
      calc #((G.neighborFinset v).filter fun y => y ∈ S)
          ≤ #(insert w (((G \ M.spanningCoe).neighborFinset v).filter fun y => y ∈ S)) := by
            refine card_le_card fun y hy => ?_
            simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_insert] at hy ⊢
            by_cases hyw : y = w
            · exact Or.inl hyw
            · refine Or.inr ⟨?_, hy.2⟩
              rw [SimpleGraph.sdiff_adj]
              refine ⟨hy.1, fun hMy => hyw (huniq y ?_)⟩
              simpa using hMy
        _ ≤ _ := card_insert_le _ _
    have : (neighboursIn G S v : ℝ) ≤ neighboursIn (G \ M.spanningCoe) S v + 1 := by
      exact_mod_cast hloss
    linarith
  have h2 := card_le_card hsub
  have h3 : (#(OverfullWork.RobustExpansion.realNeighbourhood G ν S) : ℝ) ≤
      #(OverfullWork.RobustExpansion.realNeighbourhood (G \ M.spanningCoe) (ν / 2) S) := by
    exact_mod_cast h2
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  nlinarith

/-- A regular graph `ε`-close to `K_{n/2,n/2}` is `2ε`-bipartite once `εn ≥ 1`. -/
theorem isEpsBipartite_of_closeBip (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hreg : ∀ v, G.degree v = D) {ε : ℝ} (hε1 : 1 ≤ ε * Fintype.card V)
    (hD : (D : ℝ) ≤ Fintype.card V) (h : IsCloseBip G ε) : IsEpsBipartite G (2 * ε) := by
  obtain ⟨A, hA, hAA⟩ := h
  refine ⟨A, hA, ?_, ?_⟩
  · have : 0 ≤ ε * (Fintype.card V : ℝ) ^ 2 := by nlinarith
    linarith
  · have key := pairs_self_sub_compl G A
    rw [sum_congr rfl fun v _ => (show (G.degree v : ℤ) = D by rw [hreg v]),
      sum_congr rfl fun v _ => (show (G.degree v : ℤ) = D by rw [hreg v])] at key
    simp only [sum_const, nsmul_eq_mul] at key
    have hcard : #A + #Aᶜ = Fintype.card V := card_add_card_compl A
    have hle : #Aᶜ ≤ #A + 1 := by omega
    have key' : (#(pairs G Aᶜ Aᶜ) : ℤ) ≤ #(pairs G A A) + D := by
      have : ((#Aᶜ : ℤ) - #A) * D ≤ D := by
        have : (#Aᶜ : ℤ) - #A ≤ 1 := by omega
        nlinarith
      linarith
    have key'' : (#(pairs G Aᶜ Aᶜ) : ℝ) ≤ #(pairs G A A) + D := by exact_mod_cast key'
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have : (D : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by nlinarith
    linarith

/-- A minimum cut exists when there are at least two vertices. -/
theorem exists_minCut (G : SimpleGraph V) [DecidableRel G.Adj] (h2 : 2 ≤ Fintype.card V) :
    ∃ F, IsMinCut G F := by
  obtain ⟨a, b, hab⟩ : ∃ a b : V, a ≠ b := by
    by_contra h
    push_neg at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 h
    omega
  set C := (univ : Finset (Finset V)).filter fun S => S.Nonempty ∧ Sᶜ.Nonempty
  have hC : ({a} : Finset V) ∈ C := by
    simp only [C, mem_filter, mem_univ, true_and]
    exact ⟨singleton_nonempty a, ⟨b, by simpa [eq_comm] using hab⟩⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image C (fun S => #(pairs G S Sᶜ)) ⟨_, hC⟩
  simp only [C, mem_filter, mem_univ, true_and] at hS
  refine ⟨#(pairs G S Sᶜ), ⟨S, hS.1, hS.2, rfl⟩, fun T hT hTc => hmin T ?_⟩
  simp only [C, mem_filter, mem_univ, true_and]
  exact ⟨hT, hTc⟩

/-- **Proposition 2.2.1(ii)** for `D ≥ ⌊n/2⌋`: every cut has at least `D` edges. -/
theorem le_minCut (G : SimpleGraph V) [DecidableRel G.Adj] {D F : ℕ} (hreg : ∀ v, G.degree v = D)
    (hD : Fintype.card V / 2 ≤ D) (hD' : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D)
    (hF : IsMinCut G F) : D ≤ F := by
  obtain ⟨S, hS, hSc, rfl⟩ := hF.1
  rcases le_card_pairs_compl G (fun v => (hreg v).ge) hD' S hS hSc with h | ⟨-, h, -⟩
  · exact h
  · omega

/-- (1.3.1): `D ≥ ⌊n/2⌋` with `nD` even gives `D ≥ n − 2⌊n/4⌋ − 1`. -/
theorem two_clique_degree {n D : ℕ} (hD : n / 2 ≤ D) (hev : Even (n * D)) :
    n - 2 * (n / 4) - 1 ≤ D := by
  rcases Nat.even_mul.1 hev with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega

end CKLOT
