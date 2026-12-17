/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipLemma443
public import CKLOTTwoCliques.RobustDecomp.PairDensity
public import CKLOTTwoCliques.RobustDecomp.OrientPairs

/-!
# Proposition 4.7.1: orienting a bi-scheme

**Proposition 4.7.1** (`prop_4_7_1`). For `0 < ε ≤ 1/4` there is `N` such that every
`(K, L, m, ε₀, ε)`-bi-scheme `(G, P, P')` (`IsBiScheme`, (BSch1)–(BSch3)) with `m/L ≥ N` has an
orientation `D` such that `(D, P, P')` satisfies (BSch1')–(BSch3') with `2√ε`
(`IsBiSchemeDirW`): all pairs of an `A`-subcluster and a `B`-subcluster, and all pairs of an
`A`-cluster and a `B`-cluster, are `2√ε`-superregular of density `1/2` in both directions.

(BSch4') (large common neighbourhoods) is not needed anywhere
(Lemmas 4.4.3 and 4.4.4 take `IsBiSchemeDirW`), so it is not produced here: this is a change of the
memoir's *proof*. The memoir obtains (BSch4') from a random orientation; it does not
follow from (BSch3).

Proof (deterministic, instead of the memoir's random orientation): the two-cliques package's
`exists_cluster_pair_orientation` applied to the family of all `2KL` subclusters gives an
orientation balanced on every pair of subsets of two subclusters (error `η (2m/L)²`) and at every
vertex (error `η · 2m/L`), `η = (2√ε)³/16`; `superregular_of_balanced` turns this into
superregularity of every `A`–`B` subcluster pair (only those pairs are almost complete by (BSch3)).
For a cluster pair the errors of the `L²` subcluster pairs add up (`η (2m/L)² L² = 4η m²`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork OverfullWork.PrunedCore OverfullWork.DirectedRobustExpansion
  OverfullWork.DirectedRegularPairs
open scoped Classical

set_option linter.unusedSectionVars false

universe u

section Split

variable {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι]

theorem eq_biUnion_inter {X : Finset V} {P : ι → Finset V} (hX : X ⊆ univ.biUnion P) :
    X = univ.biUnion fun h => X ∩ P h := by
  ext v
  simp only [mem_biUnion, mem_univ, true_and, mem_inter]
  constructor
  · intro hv
    obtain ⟨h, -, hh⟩ := mem_biUnion.1 (hX hv)
    exact ⟨h, hv, hh⟩
  · rintro ⟨h, hv, -⟩
    exact hv

theorem card_filter_split_inter {X : Finset V} {P : ι → Finset V} (hX : X ⊆ univ.biUnion P)
    (hP : Pairwise fun h h' => Disjoint (P h) (P h')) (p : V → Prop) [DecidablePred p] :
    #(X.filter p) = ∑ h, #((X ∩ P h).filter p) := by
  conv_lhs => rw [eq_biUnion_inter hX]
  rw [filter_biUnion, card_biUnion]
  intro h _ h' _ hh'
  exact disjoint_filter_filter ((hP hh').mono inter_subset_right inter_subset_right)

theorem card_filter_biUnion_eq {P : ι → Finset V}
    (hP : Pairwise fun h h' => Disjoint (P h) (P h')) (p : V → Prop) [DecidablePred p] :
    #((univ.biUnion P).filter p) = ∑ h, #((P h).filter p) := by
  rw [filter_biUnion, card_biUnion]
  intro h _ h' _ hh'
  exact disjoint_filter_filter (hP hh')

theorem sum_split {β : Type*} [AddCommMonoid β] {Y : Finset V} {Q : ι → Finset V}
    (hY : Y ⊆ univ.biUnion Q) (hQ : Pairwise fun h h' => Disjoint (Q h) (Q h')) (g : V → β) :
    ∑ y ∈ Y, g y = ∑ h, ∑ y ∈ Y ∩ Q h, g y := by
  conv_lhs => rw [eq_biUnion_inter hY]
  rw [sum_biUnion]
  intro h _ h' _ hh'
  exact (hQ hh').mono inter_subset_right inter_subset_right

theorem abs_two_sum_sub_lt {a b : ι → ℝ} {c : ℝ} [Nonempty ι] (h : ∀ i, |2 * a i - b i| < c) :
    |2 * ∑ i, a i - ∑ i, b i| < Fintype.card ι * c := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  calc ∑ i, |2 * a i - b i| < ∑ _i : ι, c := sum_lt_sum_of_nonempty univ_nonempty fun i _ => h i
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end Split

section Counts

variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]

theorem neighboursIn_split (G : SimpleGraph V) {X : Finset V} {P : ι → Finset V}
    (hX : X ⊆ univ.biUnion P) (hP : Pairwise fun h h' => Disjoint (P h) (P h')) (y : V) :
    neighboursIn G X y = ∑ h, neighboursIn G (X ∩ P h) y := by
  simp only [RobustExpansion.neighboursIn_eq_filter_card]
  exact card_filter_split_inter hX hP _

theorem neighboursIn_biUnion (G : SimpleGraph V) {P : ι → Finset V}
    (hP : Pairwise fun h h' => Disjoint (P h) (P h')) (y : V) :
    neighboursIn G (univ.biUnion P) y = ∑ h, neighboursIn G (P h) y := by
  simp only [RobustExpansion.neighboursIn_eq_filter_card]
  exact card_filter_biUnion_eq hP _

theorem inNeighbours_split (D : Digraph V) {X : Finset V} {P : ι → Finset V}
    (hX : X ⊆ univ.biUnion P) (hP : Pairwise fun h h' => Disjoint (P h) (P h')) (y : V) :
    inNeighbours D X y = ∑ h, inNeighbours D (X ∩ P h) y := by
  unfold inNeighbours
  exact card_filter_split_inter hX hP _

theorem inNeighbours_biUnion (D : Digraph V) {P : ι → Finset V}
    (hP : Pairwise fun h h' => Disjoint (P h) (P h')) (y : V) :
    inNeighbours D (univ.biUnion P) y = ∑ h, inNeighbours D (P h) y := by
  unfold inNeighbours
  exact card_filter_biUnion_eq hP _

theorem incidences_split (D : Digraph V) {X Y : Finset V} {P Q : ι → Finset V}
    (hX : X ⊆ univ.biUnion P) (hP : Pairwise fun h h' => Disjoint (P h) (P h'))
    (hY : Y ⊆ univ.biUnion Q) (hQ : Pairwise fun h h' => Disjoint (Q h) (Q h')) :
    incidences D X Y = ∑ h', ∑ h, incidences D (X ∩ P h) (Y ∩ Q h') := by
  unfold incidences
  rw [sum_split hY hQ]
  refine sum_congr rfl fun h' _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => inNeighbours_split D hX hP y

theorem gIncidences_split (G : SimpleGraph V) {X Y : Finset V} {P Q : ι → Finset V}
    (hX : X ⊆ univ.biUnion P) (hP : Pairwise fun h h' => Disjoint (P h) (P h'))
    (hY : Y ⊆ univ.biUnion Q) (hQ : Pairwise fun h h' => Disjoint (Q h) (Q h')) :
    EdgeSigningWeights.incidences G X Y =
      ∑ h', ∑ h, EdgeSigningWeights.incidences G (X ∩ P h) (Y ∩ Q h') := by
  unfold EdgeSigningWeights.incidences
  rw [sum_split hY hQ]
  refine sum_congr rfl fun h' _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => neighboursIn_split G hX hP y

theorem gIncidences_singleton (G : SimpleGraph V) (T : Finset V) (x : V) :
    EdgeSigningWeights.incidences G T {x} = neighboursIn G T x := by
  unfold EdgeSigningWeights.incidences
  rw [sum_singleton]

theorem dIncidences_singleton (D : Digraph V) (S : Finset V) (y : V) :
    incidences D S {y} = inNeighbours D S y := by
  unfold incidences
  rw [sum_singleton]

theorem incidences_singleton_biUnion (D : Digraph V) (x : V) {Q : ι → Finset V}
    (hQ : Pairwise fun h h' => Disjoint (Q h) (Q h')) :
    incidences D {x} (univ.biUnion Q) = ∑ h, incidences D {x} (Q h) := by
  unfold incidences
  rw [sum_biUnion]
  intro h _ h' _ hh'
  exact hQ hh'

end Counts

variable {V : Type*} [Fintype V]

/-- A pair `(⋃ P, ⋃ Q)` of unions of `L` blocks of a balanced orientation (the output of
`exists_cluster_pair_orientation` with `η = ε'³/16`), every vertex of `⋃ Q` almost complete to
every `P h` and vice versa, is `ε'`-superregular of density `1/2`. -/
theorem superregular_union_of_balanced {D : Digraph V} {G : SimpleGraph V} {n L Mc : ℕ}
    {C : Fin n → Finset V} {ε ε' : ℝ}
    (hL : 0 < L) (hMc : 0 < Mc) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hε0 : 0 ≤ ε)
    (hμ : ε ≤ ε' ^ 2 / 4)
    (hU : ∀ k k', k ≠ k' → (#(C k ∪ C k') : ℝ) = 2 * Mc)
    (hIn : ∀ i j, i ≠ j → ∀ v ∈ C j,
      |2 * (incidences D (C i) {v} : ℝ) - (EdgeSigningWeights.incidences G (C i) {v} : ℝ)| <
        ε' ^ 3 / 16 * (#(C i ∪ C j) : ℝ))
    (hOut : ∀ i j, i ≠ j → ∀ v ∈ C i,
      |2 * (incidences D {v} (C j) : ℝ) - (EdgeSigningWeights.incidences G (C j) {v} : ℝ)| <
        ε' ^ 3 / 16 * (#(C i ∪ C j) : ℝ))
    (hCut : ∀ i j, i ≠ j → ∀ S ⊆ C i, ∀ T ⊆ C j,
      |2 * (incidences D S T : ℝ) - (EdgeSigningWeights.incidences G S T : ℝ)| <
        ε' ^ 3 / 16 * (#(C i ∪ C j) : ℝ) ^ 2)
    {P Q : Fin L → Finset V} (hPd : Pairwise fun h h' => Disjoint (P h) (P h'))
    (hQd : Pairwise fun h h' => Disjoint (Q h) (Q h'))
    (kP kQ : Fin L → Fin n) (hkP : ∀ h, C (kP h) = P h) (hkQ : ∀ h, C (kQ h) = Q h)
    (hcP : ∀ h, #(P h) = Mc) (hcQ : ∀ h, #(Q h) = Mc) (hne : ∀ h h', kP h ≠ kQ h')
    (hdP : ∀ y ∈ univ.biUnion Q, ∀ h, (1 - ε) * Mc ≤ (neighboursIn G (P h) y : ℝ))
    (hdQ : ∀ x ∈ univ.biUnion P, ∀ h, (1 - ε) * Mc ≤ (neighboursIn G (Q h) x : ℝ)) :
    IsSuperregularPair D ε' (1 / 2) (univ.biUnion P) (univ.biUnion Q) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hcard : ∀ {R : Fin L → Finset V}, (Pairwise fun h h' => Disjoint (R h) (R h')) →
      (∀ h, #(R h) = Mc) → #(univ.biUnion R) = L * Mc := by
    intro R hR hc
    rw [card_biUnion (fun h _ h' _ hh' => hR hh')]
    simp [hc]
  have hPc := hcard hPd hcP
  have hQc := hcard hQd hcQ
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hMR : (0 : ℝ) < Mc := by exact_mod_cast hMc
  have hfin : (Fintype.card (Fin L) : ℝ) = L := by rw [Fintype.card_fin]
  -- degrees into the unions
  have hdeg : ∀ {R : Fin L → Finset V}, (Pairwise fun h h' => Disjoint (R h) (R h')) →
      ∀ x, (∀ h, (1 - ε) * Mc ≤ (neighboursIn G (R h) x : ℝ)) →
      (1 - ε) * ((L * Mc : ℕ) : ℝ) ≤ (neighboursIn G (univ.biUnion R) x : ℝ) := by
    intro R hR x hx
    rw [neighboursIn_biUnion G hR]
    have h1 : ∑ _h : Fin L, (1 - ε) * (Mc : ℝ) ≤ ∑ h, (neighboursIn G (R h) x : ℝ) :=
      sum_le_sum fun h _ => hx h
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast
    linarith
  have hη' : ε' ^ 3 / 16 * (2 * (Mc : ℝ)) * L ≤ ε' ^ 3 / 4 * ((L * Mc : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ ε' ^ 3 * Mc * L := by positivity
    nlinarith
  apply superregular_of_balanced (by positivity) hPc hQc hε'0 hε'1 hε0 hμ (by positivity) le_rfl
  · intro X hX Y hY
    exact incidences_lower_of_missing G hPc hX fun y hy => hdeg hPd y (hdP y (hY hy))
  · intro X _ Y _
    exact incidences_upper G X Y
  · intro X hX Y hY
    rw [incidences_split D hX hPd hY hQd, gIncidences_split G hX hPd hY hQd]
    push_cast
    have hin : ∀ h', |2 * ∑ h, (incidences D (X ∩ P h) (Y ∩ Q h') : ℝ) -
        ∑ h, (EdgeSigningWeights.incidences G (X ∩ P h) (Y ∩ Q h') : ℝ)| <
        Fintype.card (Fin L) * (ε' ^ 3 / 16 * (2 * (Mc : ℝ)) ^ 2) := by
      intro h'
      refine abs_two_sum_sub_lt fun h => ?_
      have := hCut (kP h) (kQ h') (hne h h') (X ∩ P h) (by rw [hkP]; exact inter_subset_right)
        (Y ∩ Q h') (by rw [hkQ]; exact inter_subset_right)
      rwa [hU _ _ (hne h h')] at this
    refine (abs_two_sum_sub_lt hin).trans_le (le_of_eq ?_)
    rw [hfin]
    ring
  · intro x hx
    rw [gIncidences_singleton]
    refine ⟨hdeg hQd x (hdQ x hx), ?_⟩
    rw [← hQc]
    exact_mod_cast neighboursIn_le_card G _ x
  · intro y hy
    rw [gIncidences_singleton]
    refine ⟨hdeg hPd y (hdP y hy), ?_⟩
    rw [← hPc]
    exact_mod_cast neighboursIn_le_card G _ y
  · intro x hx
    obtain ⟨h₀, -, hxh⟩ := mem_biUnion.1 hx
    rw [incidences_singleton_biUnion D x hQd, gIncidences_singleton, neighboursIn_biUnion G hQd]
    push_cast
    have hterm : ∀ h', |2 * (incidences D {x} (Q h') : ℝ) - (neighboursIn G (Q h') x : ℝ)| <
        ε' ^ 3 / 16 * (2 * (Mc : ℝ)) := by
      intro h'
      have := hOut (kP h₀) (kQ h') (hne h₀ h') x (by rw [hkP]; exact hxh)
      rw [hU _ _ (hne h₀ h'), hkQ, gIncidences_singleton] at this
      exact this
    refine (abs_two_sum_sub_lt hterm).trans_le ?_
    rw [hfin]
    push_cast at hη' ⊢
    linarith
  · intro y hy
    obtain ⟨h₀, -, hyh⟩ := mem_biUnion.1 hy
    rw [dIncidences_singleton, gIncidences_singleton, inNeighbours_biUnion D hPd,
      neighboursIn_biUnion G hPd]
    push_cast
    have hterm : ∀ h, |2 * (inNeighbours D (P h) y : ℝ) - (neighboursIn G (P h) y : ℝ)| <
        ε' ^ 3 / 16 * (2 * (Mc : ℝ)) := by
      intro h
      have := hIn (kP h) (kQ h₀) (hne h h₀) y (by rw [hkQ]; exact hyh)
      rw [hU _ _ (hne h h₀), hkP, gIncidences_singleton, dIncidences_singleton] at this
      exact this
    refine (abs_two_sum_sub_lt hterm).trans_le ?_
    rw [hfin]
    push_cast at hη' ⊢
    linarith

/-- A cluster is the union of its subclusters. -/
theorem acl_eq_biUnion {K L m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {Asub Bsub : Fin K → Fin L → Finset V}
    (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (i : Fin K) :
    Acl i = univ.biUnion (Asub i) := by
  symm
  refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · obtain ⟨h, -, hh⟩ := mem_biUnion.1 hv
    exact hP.subA i h hh
  · rw [card_biUnion (fun h _ h' _ hh' => hP.disjA i hh'), hP.part.card_A]
    simp only [hP.cardA, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact (Nat.mul_div_cancel' hP.dvd).ge

theorem bcl_eq_biUnion {K L m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {Asub Bsub : Fin K → Fin L → Finset V}
    (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (i : Fin K) :
    Bcl i = univ.biUnion (Bsub i) := by
  symm
  refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · obtain ⟨h, -, hh⟩ := mem_biUnion.1 hv
    exact hP.subB i h hh
  · rw [card_biUnion (fun h _ h' _ hh' => hP.disjB i hh'), hP.part.card_B]
    simp only [hP.cardB, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact (Nat.mul_div_cancel' hP.dvd).ge

/-- **Proposition 4.7.1** (classical decidability of `G.Adj`; see `prop_4_7_1`). -/
theorem prop_4_7_1_cl (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      {K L m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
      {Asub Bsub : Fin K → Fin L → Finset V},
      IsBiScheme G K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub → N ≤ m / L →
      ∃ D : Digraph V, (∀ u v, D.Adj u v → G.Adj u v) ∧
        (∀ i i' h h', ∀ u ∈ Asub i h, ∀ v ∈ Bsub i' h', G.Adj u v → D.Adj u v ∨ D.Adj v u) ∧
        IsBiSchemeDirW D K L m ε₀ (2 * Real.sqrt ε) A₀ B₀ Acl Bcl Asub Bsub := by
  have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
  have hspos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  have hε'0 : 0 < 2 * Real.sqrt ε := by positivity
  have hε'1 : 2 * Real.sqrt ε ≤ 1 := by nlinarith
  have hμ : ε ≤ (2 * Real.sqrt ε) ^ 2 / 4 := by rw [mul_pow, hsq]; linarith
  obtain ⟨N₀, hN₀⟩ := exists_cluster_pair_orientation.{u} ((2 * Real.sqrt ε) ^ 3 / 16)
    (by positivity)
  refine ⟨N₀ + 1, ?_⟩
  intro V _ G K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub hS hN
  have hP := hS.part
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0; simp at hN
    · exact h0
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hMcR : ((m / L : ℕ) : ℝ) = (m : ℝ) / L := Nat.cast_div hP.dvd hLR
  have hMc0 : 0 < m / L := by omega
  -- the family of subclusters
  obtain ⟨sub, hsubA, hsubB⟩ : ∃ sub : Bool × Fin K × Fin L → Finset V,
      (∀ i h, sub (true, i, h) = Asub i h) ∧ (∀ i h, sub (false, i, h) = Bsub i h) :=
    ⟨fun x => if x.1 then Asub x.2.1 x.2.2 else Bsub x.2.1 x.2.2, fun _ _ => rfl,
      fun _ _ => rfl⟩
  have hsubcard : ∀ x, #(sub x) = m / L := by
    rintro ⟨b, i, h⟩
    cases b
    · rw [hsubB]; exact hP.cardB i h
    · rw [hsubA]; exact hP.cardA i h
  have hsubdis : ∀ x y, x ≠ y → Disjoint (sub x) (sub y) := by
    rintro ⟨b, i, h⟩ ⟨b', i', h'⟩ hxy
    cases b <;> cases b'
    · rw [hsubB, hsubB]
      by_cases hii : i = i'
      · subst hii
        exact hP.disjB i fun hh => hxy (by rw [hh])
      · exact (hP.part.disj_B hii).mono (hP.subB _ _) (hP.subB _ _)
    · rw [hsubB, hsubA]
      exact ((hP.part.disj_AB _ _).symm).mono (hP.subB _ _) (hP.subA _ _)
    · rw [hsubA, hsubB]
      exact (hP.part.disj_AB _ _).mono (hP.subA _ _) (hP.subB _ _)
    · rw [hsubA, hsubA]
      by_cases hii : i = i'
      · subst hii
        exact hP.disjA i fun hh => hxy (by rw [hh])
      · exact (hP.part.disj_A hii).mono (hP.subA _ _) (hP.subA _ _)
  let e := Fintype.equivFin (Bool × Fin K × Fin L)
  let C : Fin (Fintype.card (Bool × Fin K × Fin L)) → Finset V := fun k => sub (e.symm k)
  have hCe : ∀ x, C (e x) = sub x := fun x => by
    show sub (e.symm (e x)) = sub x
    rw [Equiv.symm_apply_apply]
  have hDis : ∀ k k', k ≠ k' → Disjoint (C k) (C k') := fun k k' hk =>
    hsubdis _ _ fun h => hk (e.symm.injective h)
  have hU : ∀ k k', k ≠ k' → #(C k ∪ C k') = 2 * (m / L) := fun k k' hk => by
    rw [card_union_of_disjoint (hDis k k' hk)]
    show #(sub (e.symm k)) + #(sub (e.symm k')) = _
    rw [hsubcard, hsubcard]; ring
  have hUR : ∀ k k', k ≠ k' → (#(C k ∪ C k') : ℝ) = 2 * ((m / L : ℕ) : ℝ) := fun k k' hk => by
    rw [hU k k' hk]; push_cast; ring
  obtain ⟨D, hArc, hAnti, hTot, hIn, hOut, hCut⟩ :=
    hN₀ G C hDis (fun k k' hk => by rw [hU k k' hk]; omega)
  -- degrees from (BSch3)
  have hdA : ∀ v ∈ clusterUnion Bcl, ∀ i h,
      (1 - ε) * ((m / L : ℕ) : ℝ) ≤ (neighboursIn G (Asub i h) v : ℝ) := by
    intro v hv i h
    rw [RobustExpansion.neighboursIn_eq_filter_card, hMcR, ← mul_div_assoc]
    exact hS.degA v hv i h
  have hdB : ∀ v ∈ clusterUnion Acl, ∀ i h,
      (1 - ε) * ((m / L : ℕ) : ℝ) ≤ (neighboursIn G (Bsub i h) v : ℝ) := by
    intro v hv i h
    rw [RobustExpansion.neighboursIn_eq_filter_card, hMcR, ← mul_div_assoc]
    exact hS.degB v hv i h
  have hmemA : ∀ {v i h}, v ∈ Asub i h → v ∈ clusterUnion Acl := fun hv =>
    mem_clusterUnion.2 ⟨_, hP.subA _ _ hv⟩
  have hmemB : ∀ {v i h}, v ∈ Bsub i h → v ∈ clusterUnion Bcl := fun hv =>
    mem_clusterUnion.2 ⟨_, hP.subB _ _ hv⟩
  have hneAB : ∀ i h i' h', e (true, i, h) ≠ e (false, i', h') := fun i h i' h' hh => by
    have := e.injective hh
    simp at this
  -- one family, two block decompositions: superregularity of unions of `L` blocks (`L = 1` for
  -- a single subcluster pair)
  have hpair : ∀ {L' : ℕ} (P Q : Fin L' → Finset V) (kP kQ : Fin L' → Fin (Fintype.card (Bool × Fin K × Fin L))),
      0 < L' → (∀ h, C (kP h) = P h) → (∀ h, C (kQ h) = Q h) → (∀ h h', kP h ≠ kQ h') →
      (Pairwise fun h h' => Disjoint (P h) (P h')) →
      (Pairwise fun h h' => Disjoint (Q h) (Q h')) →
      (∀ y ∈ univ.biUnion Q, ∀ h, (1 - ε) * ((m / L : ℕ) : ℝ) ≤ (neighboursIn G (P h) y : ℝ)) →
      (∀ x ∈ univ.biUnion P, ∀ h, (1 - ε) * ((m / L : ℕ) : ℝ) ≤ (neighboursIn G (Q h) x : ℝ)) →
      IsSuperregularPair D (2 * Real.sqrt ε) (1 / 2) (univ.biUnion P) (univ.biUnion Q) := by
    intro L' P Q kP kQ hL' hkP hkQ hne hPd hQd hdP hdQ
    refine superregular_union_of_balanced hL' hMc0 hε'0 hε'1 hε0.le hμ hUR hIn hOut hCut hPd
      hQd kP kQ hkP hkQ (fun h => ?_) (fun h => ?_) hne hdP hdQ
    · rw [← hkP, show C (kP h) = sub (e.symm (kP h)) from rfl, hsubcard]
    · rw [← hkQ, show C (kQ h) = sub (e.symm (kQ h)) from rfl, hsubcard]
  have hsingle : ∀ X : Finset V, univ.biUnion (fun _ : Fin 1 => X) = X := fun X => by
    ext v; simp
  have hpw1 : ∀ X : Finset V, Pairwise fun h h' : Fin 1 => Disjoint X X := fun X h h' hh =>
    absurd (Subsingleton.elim h h') hh
  refine ⟨D, fun u v h => (hArc u v h).1, fun i i' h h' u hu v hv huv => ?_, hP,
    fun u v h1 h2 => hAnti u v ⟨h1, h2⟩, fun u v h => hS.bip u v (hArc u v h).1,
    fun i i' h h' => ⟨?_, ?_⟩, fun i j => ⟨?_, ?_⟩⟩
  · exact hTot _ _ (hneAB i h i' h') u (by rw [hCe, hsubA]; exact hu) v
      (by rw [hCe, hsubB]; exact hv) huv
  · have := hpair (fun _ : Fin 1 => Asub i h) (fun _ : Fin 1 => Bsub i' h')
      (fun _ => e (true, i, h)) (fun _ => e (false, i', h')) one_pos
      (fun _ => by rw [hCe, hsubA]) (fun _ => by rw [hCe, hsubB])
      (fun _ _ => hneAB i h i' h') (hpw1 _) (hpw1 _)
      (fun y hy _ => hdA y (hmemB (by rwa [hsingle] at hy)) i h)
      (fun x hx _ => hdB x (hmemA (by rwa [hsingle] at hx)) i' h')
    rwa [hsingle, hsingle] at this
  · have := hpair (fun _ : Fin 1 => Bsub i' h') (fun _ : Fin 1 => Asub i h)
      (fun _ => e (false, i', h')) (fun _ => e (true, i, h)) one_pos
      (fun _ => by rw [hCe, hsubB]) (fun _ => by rw [hCe, hsubA])
      (fun _ _ => (hneAB i h i' h').symm) (hpw1 _) (hpw1 _)
      (fun y hy _ => hdB y (hmemA (by rwa [hsingle] at hy)) i' h')
      (fun x hx _ => hdA x (hmemB (by rwa [hsingle] at hx)) i h)
    rwa [hsingle, hsingle] at this
  · rw [acl_eq_biUnion hP i, bcl_eq_biUnion hP j]
    exact hpair (Asub i) (Bsub j) (fun h => e (true, i, h)) (fun h => e (false, j, h)) hL
      (fun h => by rw [hCe, hsubA]) (fun h => by rw [hCe, hsubB])
      (fun h h' => hneAB i h j h') (hP.disjA i) (hP.disjB j)
      (fun y hy h => hdA y (mem_clusterUnion.2 ⟨j, by rw [← bcl_eq_biUnion hP j] at hy; exact hy⟩) i h)
      (fun x hx h => hdB x (mem_clusterUnion.2 ⟨i, by rw [← acl_eq_biUnion hP i] at hx; exact hx⟩) j h)
  · rw [acl_eq_biUnion hP i, bcl_eq_biUnion hP j]
    exact hpair (Bsub j) (Asub i) (fun h => e (false, j, h)) (fun h => e (true, i, h)) hL
      (fun h => by rw [hCe, hsubB]) (fun h => by rw [hCe, hsubA])
      (fun h h' => (hneAB i h' j h).symm) (hP.disjB j) (hP.disjA i)
      (fun y hy h => hdB y (mem_clusterUnion.2 ⟨i, by rw [← acl_eq_biUnion hP i] at hy; exact hy⟩) j h)
      (fun x hx h => hdA x (mem_clusterUnion.2 ⟨j, by rw [← bcl_eq_biUnion hP j] at hx; exact hx⟩) i h)

/-- **Proposition 4.7.1.** Every `(K, L, m, ε₀, ε)`-bi-scheme with `m/L` large has an orientation
satisfying (BSch1')–(BSch3') with `2√ε` (no (BSch4'), see the module docstring). -/
theorem prop_4_7_1 (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {K L m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
      {Asub Bsub : Fin K → Fin L → Finset V},
      IsBiScheme G K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub → N ≤ m / L →
      ∃ D : Digraph V, (∀ u v, D.Adj u v → G.Adj u v) ∧
        (∀ i i' h h', ∀ u ∈ Asub i h, ∀ v ∈ Bsub i' h', G.Adj u v → D.Adj u v ∨ D.Adj v u) ∧
        IsBiSchemeDirW D K L m ε₀ (2 * Real.sqrt ε) A₀ B₀ Acl Bcl Asub Bsub := by
  obtain ⟨N, hN⟩ := prop_4_7_1_cl.{u} ε hε0 hε
  refine ⟨N, ?_⟩
  intro V _ _ G _ K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub hS hm
  obtain ⟨D, h1, h2, h3⟩ := hN G (by convert hS) hm
  exact ⟨D, h1, h2, by convert h3⟩

end CKLOT
