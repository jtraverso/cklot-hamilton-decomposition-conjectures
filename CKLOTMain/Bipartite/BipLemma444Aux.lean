/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipLemma443
public import CKLOTBipartite.BipLemma461Aux
public import CKLOTTwoCliques.RobustDecomp.BridgeSuperregular

/-!
# Tools for Lemma 4.4.4

* `lemma_4_4_3'`: Lemma 4.4.3 with the labelling of the BES produced by `exists_jLabel_of_bes`.
* `IsBiSchemeDirW.of_deletion` (used here) and `IsBiSchemeDir.of_deletion`:
  deleting at most `Δ` arcs at every vertex (in each direction) keeps a bi-scheme, with `ε`
  replaced by `ε'` (Proposition 1.4.1 via the two-cliques package's `IsSuperregularPair.of_deletion`; for the full
  bi-scheme also a direct count for (BSch4')).
* `IsBEPS.mono`: a BEPS for a subdigraph is a BEPS for the digraph.
* `realPairs`: the non-fictive consecutive pairs of a path system; in a path system every vertex
  is the tail (resp. head) of at most one of them.
* `iterate_tasks`: the greedy iteration (choose the objects one by one, each avoiding the pairs used
  before), with a degree budget.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {K L : ℕ} [NeZero K]

section Part

variable {m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
  {Asub Bsub : Fin K → Fin L → Finset V}

theorem isPart4_of_klm (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) :
    IsPart4 (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro v hv h0
    obtain ⟨i, hi⟩ := mem_clusterUnion.1 hv
    exact disjoint_left.1 (hP.part.disj_A_exc i) hi (mem_union_left _ h0)
  · rw [disjoint_left]
    intro v hv h0
    obtain ⟨i, hi⟩ := mem_clusterUnion.1 hv
    exact disjoint_left.1 (hP.part.disj_B_exc i) hi (mem_union_right _ h0)
  · ext v
    simp only [mem_compl, mem_union]
    constructor
    · intro hv
      rcases hP.part.cover v with h0 | h0 | ⟨i, hi | hi⟩
      · exact absurd (Or.inr h0) hv
      · exact Or.inr h0
      · exact absurd (Or.inl (mem_clusterUnion.2 ⟨i, hi⟩)) hv
      · exact Or.inl (mem_clusterUnion.2 ⟨i, hi⟩)
    · rintro (hB | hB) (hA | hA)
      · exact disjoint_left.1 (disjoint_clusterUnion_AB hP) hA hB
      · obtain ⟨i, hi⟩ := mem_clusterUnion.1 hB
        exact disjoint_left.1 (hP.part.disj_B_exc i) hi (mem_union_left _ hA)
      · obtain ⟨i, hi⟩ := mem_clusterUnion.1 hA
        exact disjoint_left.1 (hP.part.disj_A_exc i) hi (mem_union_right _ hB)
      · exact disjoint_left.1 hP.part.disj_exc hA hB

theorem card_clusterUnion_eq (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) :
    #(clusterUnion Acl) = #(clusterUnion Bcl) := by
  unfold clusterUnion
  rw [card_biUnion (fun i _ i' _ hii' => hP.part.disj_A hii'),
    card_biUnion (fun i _ i' _ hii' => hP.part.disj_B hii')]
  simp [hP.part.card_A, hP.part.card_B]

end Part

/-- **Lemma 4.4.3**, with the labelling of `J` chosen by `exists_jLabel_of_bes`. -/
theorem lemma_4_4_3' {G : Digraph V} {m : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin L → Finset V}
    (hSch : IsBiSchemeDirW G K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub)
    {h : Fin L} {s len : ℕ} (hlen : 1 ≤ len) (hlenK : len < K)
    {i₁ i₂ i₃ i₄ : Fin K} {J : Finset (List V)} (Gu : SimpleGraph V)
    (hJ : IsBES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ Acl Bcl i₁ i₂ i₃ i₄ ε₀ J)
    (hJP : IsPathSys Gu.Adj J)
    (hstyle : ∀ p ∈ J, ∀ v ∈ p, v ∈ A₀ ∪ B₀ ∪ Asub i₁ h ∪ Asub i₂ h ∪ Bsub i₃ h ∪ Bsub i₄ h)
    (hint : ∀ i ∈ [i₁, i₂, i₃, i₄], ∃ t, 1 ≤ t ∧ t < len ∧ i = cyc K (s + t))
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6)
    (hN1 : (2 * len + 8 : ℝ) * (4 * ε₀ * Fintype.card V + 1) < (1 - ε) * m / (5 * L))
    (hN2 : ε * ((m : ℝ) / L) + 2 + 4 * ε₀ * Fintype.card V ≤ (1 / 2 - ε) * ((m : ℝ) / L)) :
    ∃ Lab U S Ps, IsBEPS G.Adj A₀ B₀ Acl Bcl Asub Bsub ε₀ h s len (m / L) J Lab U S Ps := by
  have hP := hSch.part
  have hAcl : ∀ i, Acl i ⊆ clusterUnion Acl := fun i v hv => mem_clusterUnion.2 ⟨i, hv⟩
  have hBcl : ∀ i, Bcl i ⊆ clusterUnion Bcl := fun i v hv => mem_clusterUnion.2 ⟨i, hv⟩
  obtain ⟨Lab, hLab⟩ := exists_jLabel_of_bes (isPart4_of_klm hP) (card_clusterUnion_eq hP) hJP hJ
    hAcl hBcl
  obtain ⟨U, S, Ps, hB⟩ := lemma_4_4_3 hSch hlen hlenK hJ hJP hstyle hint hLab hε0 hε hN1 hN2
  exact ⟨Lab, U, S, Ps, hB⟩

/-- Deleting the arcs of `D`. -/
def delD (G : Digraph V) (D : Finset (V × V)) : Digraph V :=
  { Adj := fun u v => G.Adj u v ∧ (u, v) ∉ D }

theorem isSparseDeletion_delD (G : Digraph V) {D : Finset (V × V)} {Δ : ℕ}
    (hout : ∀ u, #(D.filter fun e => e.1 = u) ≤ Δ) (hin : ∀ v, #(D.filter fun e => e.2 = v) ≤ Δ) :
    IsSparseDeletion G (delD G D) Δ := by
  refine ⟨fun u v h => h.1, fun v => ?_, fun u => ?_⟩
  · refine le_trans ?_ (hin v)
    refine card_le_card_of_injOn (fun u => (u, v)) ?_ (fun a _ b _ h => by simpa using h)
    intro u hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, delD, not_and, not_not] at hu
    simp only [coe_filter, Set.mem_setOf_eq]
    exact ⟨hu.2 hu.1, trivial⟩
  · refine le_trans ?_ (hout u)
    refine card_le_card_of_injOn (fun v => (u, v)) ?_ (fun a _ b _ h => by simpa using h)
    intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, delD, not_and, not_not] at hv
    simp only [coe_filter, Set.mem_setOf_eq]
    exact ⟨hv.2 hv.1, trivial⟩

theorem card_common_le_of_deletion {G G' : Digraph V} {Δ : ℕ} (hD : IsSparseDeletion G G' Δ)
    (X : Finset V) (x y : V) :
    #(X.filter fun z => G.Adj x z ∧ G.Adj z y) ≤
      #(X.filter fun z => G'.Adj x z ∧ G'.Adj z y) + 2 * Δ := by
  have hsub : X.filter (fun z => G.Adj x z ∧ G.Adj z y) ⊆
      X.filter (fun z => G'.Adj x z ∧ G'.Adj z y) ∪
        ((univ.filter fun z => G.Adj x z ∧ ¬ G'.Adj x z) ∪
          (univ.filter fun z => G.Adj z y ∧ ¬ G'.Adj z y)) := by
    intro z hz
    rw [mem_filter] at hz
    by_cases h1 : G'.Adj x z
    · by_cases h2 : G'.Adj z y
      · exact mem_union_left _ (mem_filter.2 ⟨hz.1, h1, h2⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hz.2.2, h2⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hz.2.1, h1⟩))
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 := card_union_le (univ.filter fun z => G.Adj x z ∧ ¬ G'.Adj x z)
    (univ.filter fun z => G.Adj z y ∧ ¬ G'.Adj z y)
  have h2 := hD.outDel x
  have h3 := hD.inDel y
  omega

/-- A bi-scheme survives a sparse deletion (Proposition 1.4.1 and a direct count). -/
theorem IsBiSchemeDir.of_deletion {G G' : Digraph V} {m : ℕ} {ε₀ ε ε' : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin L → Finset V} {Δ : ℕ}
    (hSch : IsBiSchemeDir G K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub) (hD : IsSparseDeletion G G' Δ)
    (hε : ε ≤ ε') (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hm : 0 < m / L)
    (hc : 2 * (Δ : ℝ) ≤ (ε' - ε) * ε' * ((m / L : ℕ) : ℝ))
    (hcom : (1 - ε') * m / (5 * L) + 2 * Δ ≤ (1 - ε) * m / (5 * L)) :
    IsBiSchemeDir G' K L m ε₀ ε' A₀ B₀ Acl Bcl Asub Bsub := by
  have hP := hSch.part
  have hmL : m / L ≤ m := Nat.div_le_self _ _
  have hc' : 2 * (Δ : ℝ) ≤ (ε' - ε) * ε' * m := by
    have : ((m / L : ℕ) : ℝ) ≤ m := by exact_mod_cast hmL
    have h0 : 0 ≤ (ε' - ε) * ε' := mul_nonneg (by linarith) hε'0.le
    nlinarith
  have hsubA : ∀ i h, 0 < #(Asub i h) := fun i h => by rw [hP.cardA]; exact hm
  have hsubB : ∀ i h, 0 < #(Bsub i h) := fun i h => by rw [hP.cardB]; exact hm
  have hclA : ∀ i, 0 < #(Acl i) := fun i => by rw [hP.part.card_A]; omega
  have hclB : ∀ i, 0 < #(Bcl i) := fun i => by rw [hP.part.card_B]; omega
  refine ⟨hP, fun u v h1 h2 => hSch.oriented u v (hD.le u v h1) (hD.le v u h2),
    fun u v h => hSch.bip u v (hD.le u v h), fun i i' h h' => ?_, fun i j => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hSch.srSub i i' h h'
    refine ⟨IsSuperregularPair.of_deletion hD h1 (hsubA i h) (hsubB i' h') hε hε'0 hε'1 ?_ ?_,
      IsSuperregularPair.of_deletion hD h2 (hsubB i' h') (hsubA i h) hε hε'0 hε'1 ?_ ?_⟩ <;>
      simpa [hP.cardA, hP.cardB] using hc
  · obtain ⟨h1, h2⟩ := hSch.srCl i j
    refine ⟨IsSuperregularPair.of_deletion hD h1 (hclA i) (hclB j) hε hε'0 hε'1 ?_ ?_,
      IsSuperregularPair.of_deletion hD h2 (hclB j) (hclA i) hε hε'0 hε'1 ?_ ?_⟩ <;>
      simpa [hP.part.card_A, hP.part.card_B] using hc'
  · intro x hx y hy hxy i h
    have h1 := hSch.commonA x hx y hy hxy i h
    have h2 : (#((Bsub i h).filter fun z => G.Adj x z ∧ G.Adj z y) : ℝ) ≤
        #((Bsub i h).filter fun z => G'.Adj x z ∧ G'.Adj z y) + 2 * Δ := by
      exact_mod_cast card_common_le_of_deletion hD _ x y
    linarith
  · intro x hx y hy hxy i h
    have h1 := hSch.commonB x hx y hy hxy i h
    have h2 : (#((Asub i h).filter fun z => G.Adj x z ∧ G.Adj z y) : ℝ) ≤
        #((Asub i h).filter fun z => G'.Adj x z ∧ G'.Adj z y) + 2 * Δ := by
      exact_mod_cast card_common_le_of_deletion hD _ x y
    linarith

/-- A bi-scheme without (BSch4') survives a sparse deletion (Proposition 1.4.1); no count of
common neighbourhoods is needed. -/
theorem IsBiSchemeDirW.of_deletion {G G' : Digraph V} {m : ℕ} {ε₀ ε ε' : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin L → Finset V} {Δ : ℕ}
    (hSch : IsBiSchemeDirW G K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub) (hD : IsSparseDeletion G G' Δ)
    (hε : ε ≤ ε') (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hm : 0 < m / L)
    (hc : 2 * (Δ : ℝ) ≤ (ε' - ε) * ε' * ((m / L : ℕ) : ℝ)) :
    IsBiSchemeDirW G' K L m ε₀ ε' A₀ B₀ Acl Bcl Asub Bsub := by
  have hP := hSch.part
  have hmL : m / L ≤ m := Nat.div_le_self _ _
  have hc' : 2 * (Δ : ℝ) ≤ (ε' - ε) * ε' * m := by
    have : ((m / L : ℕ) : ℝ) ≤ m := by exact_mod_cast hmL
    have h0 : 0 ≤ (ε' - ε) * ε' := mul_nonneg (by linarith) hε'0.le
    nlinarith
  have hsubA : ∀ i h, 0 < #(Asub i h) := fun i h => by rw [hP.cardA]; exact hm
  have hsubB : ∀ i h, 0 < #(Bsub i h) := fun i h => by rw [hP.cardB]; exact hm
  have hclA : ∀ i, 0 < #(Acl i) := fun i => by rw [hP.part.card_A]; omega
  have hclB : ∀ i, 0 < #(Bcl i) := fun i => by rw [hP.part.card_B]; omega
  refine ⟨hP, fun u v h1 h2 => hSch.oriented u v (hD.le u v h1) (hD.le v u h2),
    fun u v h => hSch.bip u v (hD.le u v h), fun i i' h h' => ?_, fun i j => ?_⟩
  · obtain ⟨h1, h2⟩ := hSch.srSub i i' h h'
    refine ⟨IsSuperregularPair.of_deletion hD h1 (hsubA i h) (hsubB i' h') hε hε'0 hε'1 ?_ ?_,
      IsSuperregularPair.of_deletion hD h2 (hsubB i' h') (hsubA i h) hε hε'0 hε'1 ?_ ?_⟩ <;>
      simpa [hP.cardA, hP.cardB] using hc
  · obtain ⟨h1, h2⟩ := hSch.srCl i j
    refine ⟨IsSuperregularPair.of_deletion hD h1 (hclA i) (hclB j) hε hε'0 hε'1 ?_ ?_,
      IsSuperregularPair.of_deletion hD h2 (hclB j) (hclA i) hε hε'0 hε'1 ?_ ?_⟩ <;>
      simpa [hP.part.card_A, hP.part.card_B] using hc'

theorem IsPathSys.imp_rel {R R' : V → V → Prop} {P : Finset (List V)} (h : IsPathSys R P)
    (hR : ∀ u v, R u v → R' u v) : IsPathSys R' P :=
  ⟨h.len, h.nodup, h.disj, fun p hp => (h.chain p hp).imp fun a b h => hR a b h⟩

/-- A BEPS for a subdigraph is a BEPS for the digraph. -/
theorem IsBEPS.mono {G G' : V → V → Prop} (hGG : ∀ u v, G' u v → G u v) {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin L → Finset V} {ε₀ : ℝ} {h : Fin L}
    {s len N : ℕ} {J : Finset (List V)} {Lab : List (JSkel V)} {U : List V} {S : List (Seg V)}
    {Ps : Finset (List V)} (hB : IsBEPS G' A₀ B₀ Acl Bcl Asub Bsub ε₀ h s len N J Lab U S Ps) :
    IsBEPS G A₀ B₀ Acl Bcl Asub Bsub ε₀ h s len N J Lab U S Ps where
  bes := hB.bes
  label := hB.label
  hS := hB.hS
  notMem := hB.notMem
  sps := { hB.sps with
    sys := hB.sps.sys.imp_rel fun u v h => h.imp_left (hGG u v) }
  chainU := hB.chainU.imp fun a b h => hGG a b h
  chainS := fun t ht => (hB.chainS t ht).imp fun a b h => hGG a b h
  chainB := hB.chainB.imp fun a b h => hGG _ _ h
  others := fun p hp => (hB.others p hp).imp fun a b h => hGG a b h
  avoid := hB.avoid

/-! ### Consecutive pairs -/

/-- The consecutive pairs of a list. -/
def pairsL (p : List V) : List (V × V) := p.zip p.tail

theorem pairsL_cons_cons (a b : V) (l : List V) :
    pairsL (a :: b :: l) = (a, b) :: pairsL (b :: l) := rfl

theorem mem_of_mem_pairsL : ∀ {p : List V} {e : V × V}, e ∈ pairsL p → e.1 ∈ p ∧ e.2 ∈ p.tail
  | [], e, h => by simp [pairsL] at h
  | [a], e, h => by simp [pairsL] at h
  | a :: b :: l, e, h => by
    rw [pairsL_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := mem_of_mem_pairsL h
      exact ⟨List.mem_cons_of_mem _ this.1, by simpa using List.mem_cons_of_mem _ this.2⟩

theorem rel_of_mem_pairsL {R : V → V → Prop} :
    ∀ {p : List V}, p.IsChain R → ∀ {e : V × V}, e ∈ pairsL p → R e.1 e.2
  | [], _, e, h => by simp [pairsL] at h
  | [a], _, e, h => by simp [pairsL] at h
  | a :: b :: l, hc, e, h => by
    rw [pairsL_cons_cons, List.mem_cons] at h
    rw [List.isChain_cons_cons] at hc
    rcases h with rfl | h
    · exact hc.1
    · exact rel_of_mem_pairsL hc.2 h

theorem pairsL_fst_unique : ∀ {p : List V}, p.Nodup → ∀ {e e' : V × V}, e ∈ pairsL p →
    e' ∈ pairsL p → e.1 = e'.1 → e = e'
  | [], _, e, e', h, _, _ => by simp [pairsL] at h
  | [a], _, e, e', h, _, _ => by simp [pairsL] at h
  | a :: b :: l, hnd, e, e', h, h', heq => by
    rw [pairsL_cons_cons, List.mem_cons] at h h'
    have hnd' := (List.nodup_cons.1 hnd)
    rcases h with rfl | h <;> rcases h' with rfl | h'
    · rfl
    · have h3 := (mem_of_mem_pairsL h').1
      rw [show e'.1 = a from heq.symm] at h3
      exact absurd h3 hnd'.1
    · have h3 := (mem_of_mem_pairsL h).1
      rw [show e.1 = a from heq] at h3
      exact absurd h3 hnd'.1
    · exact pairsL_fst_unique hnd'.2 h h' heq

theorem pairsL_snd_unique : ∀ {p : List V}, p.Nodup → ∀ {e e' : V × V}, e ∈ pairsL p →
    e' ∈ pairsL p → e.2 = e'.2 → e = e'
  | [], _, e, e', h, _, _ => by simp [pairsL] at h
  | [a], _, e, e', h, _, _ => by simp [pairsL] at h
  | a :: b :: l, hnd, e, e', h, h', heq => by
    rw [pairsL_cons_cons, List.mem_cons] at h h'
    have hnd' := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2)
    rcases h with rfl | h <;> rcases h' with rfl | h'
    · rfl
    · have := (mem_of_mem_pairsL h').2
      simp only [List.tail_cons] at this
      rw [show e'.2 = b from heq.symm] at this
      exact absurd this hnd'.1
    · have := (mem_of_mem_pairsL h).2
      simp only [List.tail_cons] at this
      rw [show e.2 = b from heq] at this
      exact absurd this hnd'.1
    · exact pairsL_snd_unique (List.nodup_cons.1 hnd).2 h h' heq

/-- The non-fictive consecutive pairs of a path system. -/
def realPairs (P : Finset (List V)) (F : Finset (V × V)) : Finset (V × V) :=
  (P.biUnion fun p => (pairsL p).toFinset).filter fun e => e ∉ F

theorem mem_realPairs {P : Finset (List V)} {F : Finset (V × V)} {e : V × V} :
    e ∈ realPairs P F ↔ (∃ p ∈ P, e ∈ pairsL p) ∧ e ∉ F := by
  simp [realPairs]

theorem realPairs_adj {R : V → V → Prop} {P : Finset (List V)} {F : Finset (V × V)}
    (hP : IsPathSys (fun u v => R u v ∨ (u, v) ∈ F) P) {e : V × V} (he : e ∈ realPairs P F) :
    R e.1 e.2 := by
  obtain ⟨⟨p, hp, hep⟩, hF⟩ := mem_realPairs.1 he
  rcases rel_of_mem_pairsL (hP.chain p hp) hep with h | h
  · exact h
  · exact absurd h hF

theorem realPairs_out_le {R : V → V → Prop} {P : Finset (List V)} {F : Finset (V × V)}
    (hP : IsPathSys R P) (W : Finset V) (hW : ∀ v, (∃ p ∈ P, v ∈ p) → v ∈ W) (u : V) :
    #((realPairs P F).filter fun e => e.1 = u) ≤ if u ∈ W then 1 else 0 := by
  by_cases hu : u ∈ W
  · rw [if_pos hu, card_le_one]
    intro e he e' he'
    rw [mem_filter, mem_realPairs] at he he'
    obtain ⟨⟨⟨p, hp, hep⟩, -⟩, rfl⟩ := he
    obtain ⟨⟨⟨p', hp', hep'⟩, -⟩, heq⟩ := he'
    have hpp : p = p' := by
      by_contra hne
      exact hP.disj p hp p' hp' hne _ (mem_of_mem_pairsL hep).1 (heq ▸ (mem_of_mem_pairsL hep').1)
    subst hpp
    exact pairsL_fst_unique (hP.nodup p hp) hep hep' heq.symm
  · rw [if_neg hu, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro e he heu
    obtain ⟨⟨p, hp, hep⟩, -⟩ := mem_realPairs.1 he
    exact hu (hW u ⟨p, hp, heu ▸ (mem_of_mem_pairsL hep).1⟩)

theorem realPairs_in_le {R : V → V → Prop} {P : Finset (List V)} {F : Finset (V × V)}
    (hP : IsPathSys R P) (W : Finset V) (hW : ∀ v, (∃ p ∈ P, v ∈ p) → v ∈ W) (u : V) :
    #((realPairs P F).filter fun e => e.2 = u) ≤ if u ∈ W then 1 else 0 := by
  by_cases hu : u ∈ W
  · rw [if_pos hu, card_le_one]
    intro e he e' he'
    rw [mem_filter, mem_realPairs] at he he'
    obtain ⟨⟨⟨p, hp, hep⟩, -⟩, rfl⟩ := he
    obtain ⟨⟨⟨p', hp', hep'⟩, -⟩, heq⟩ := he'
    have h1 : e.2 ∈ p := List.mem_of_mem_tail (mem_of_mem_pairsL hep).2
    have h2 : e'.2 ∈ p' := List.mem_of_mem_tail (mem_of_mem_pairsL hep').2
    have hpp : p = p' := by
      by_contra hne
      exact hP.disj p hp p' hp' hne _ h1 (heq ▸ h2)
    subst hpp
    exact pairsL_snd_unique (hP.nodup p hp) hep hep' heq.symm
  · rw [if_neg hu, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro e he heu
    obtain ⟨⟨p, hp, hep⟩, -⟩ := mem_realPairs.1 he
    exact hu (hW u ⟨p, hp, heu ▸ List.mem_of_mem_tail (mem_of_mem_pairsL hep).2⟩)

/-! ### The greedy iteration -/

theorem length_filter_cons_ite {τ : Type*} (W : τ → Finset V) (u : V) (k : τ) (ts : List τ) :
    ((k :: ts).filter fun k => u ∈ W k).length =
      (if u ∈ W k then 1 else 0) + (ts.filter fun k => u ∈ W k).length := by
  by_cases hu : u ∈ W k
  · simp [List.filter_cons, hu]; omega
  · simp [List.filter_cons, hu]

theorem iterate_tasks {τ β : Type*} [DecidableEq τ] [Inhabited β] (W : τ → Finset V)
    (Good : τ → β → Prop) (E : β → Finset (V × V)) (Δ : ℕ)
    (hbuild : ∀ D : Finset (V × V), (∀ u, #(D.filter fun e => e.1 = u) ≤ Δ) →
      (∀ v, #(D.filter fun e => e.2 = v) ≤ Δ) → ∀ k, ∃ X, Good k X ∧ Disjoint (E X) D ∧
        (∀ u, #((E X).filter fun e => e.1 = u) ≤ if u ∈ W k then 1 else 0) ∧
        (∀ v, #((E X).filter fun e => e.2 = v) ≤ if v ∈ W k then 1 else 0)) :
    ∀ (ts : List τ), ts.Nodup → ∀ D : Finset (V × V),
      (∀ u, #(D.filter fun e => e.1 = u) + (ts.filter fun k => u ∈ W k).length ≤ Δ) →
      (∀ v, #(D.filter fun e => e.2 = v) + (ts.filter fun k => v ∈ W k).length ≤ Δ) →
      ∃ F : τ → β, (∀ k ∈ ts, Good k (F k)) ∧ (∀ k ∈ ts, Disjoint (E (F k)) D) ∧
        ∀ k ∈ ts, ∀ k' ∈ ts, k ≠ k' → Disjoint (E (F k)) (E (F k'))
  | [], _, D, _, _ => ⟨fun _ => default, by simp, by simp, by simp⟩
  | k :: ts, hnd, D, hout, hin => by
    obtain ⟨X, hX1, hX2, hX3, hX4⟩ := hbuild D (fun u => by have := hout u; omega)
      (fun v => by have := hin v; omega) k
    have hk : k ∉ ts := (List.nodup_cons.1 hnd).1
    obtain ⟨F, hF1, hF2, hF3⟩ := iterate_tasks W Good E Δ hbuild ts (List.nodup_cons.1 hnd).2
      (D ∪ E X)
      (fun u => by
        have h1 := hout u
        have h2 := hX3 u
        rw [length_filter_cons_ite] at h1
        rw [filter_union]
        have := card_union_le (D.filter fun e => e.1 = u) ((E X).filter fun e => e.1 = u)
        omega)
      (fun v => by
        have h1 := hin v
        have h2 := hX4 v
        rw [length_filter_cons_ite] at h1
        rw [filter_union]
        have := card_union_le (D.filter fun e => e.2 = v) ((E X).filter fun e => e.2 = v)
        omega)
    have hupd : ∀ k' ∈ ts, Function.update F k X k' = F k' := fun k' hk' =>
      Function.update_of_ne (fun h => hk (by rw [← h]; exact hk')) _ _
    refine ⟨Function.update F k X, ?_, ?_, ?_⟩
    · intro k' hk'
      rcases List.mem_cons.1 hk' with rfl | hk'
      · rw [Function.update_self]; exact hX1
      · rw [hupd k' hk']; exact hF1 k' hk'
    · intro k' hk'
      rcases List.mem_cons.1 hk' with rfl | hk'
      · rw [Function.update_self]; exact hX2
      · rw [hupd k' hk']; exact (hF2 k' hk').mono_right subset_union_left
    · intro a ha b hb hab
      by_cases hak : a = k
      · subst hak
        have hb' : b ∈ ts := (List.mem_cons.1 hb).resolve_left (Ne.symm hab)
        rw [Function.update_self, hupd b hb']
        exact ((hF2 b hb').mono_right subset_union_right).symm
      · have ha' : a ∈ ts := (List.mem_cons.1 ha).resolve_left hak
        by_cases hbk : b = k
        · subst hbk
          rw [Function.update_self, hupd a ha']
          exact (hF2 a ha').mono_right subset_union_right
        · have hb' : b ∈ ts := (List.mem_cons.1 hb).resolve_left hbk
          rw [hupd a ha', hupd b hb']
          exact hF3 a ha' b hb' hab

end CKLOT
