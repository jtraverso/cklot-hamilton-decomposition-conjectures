/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipSchemeFam

@[expose] public section

/-!
# An oriented bi-scheme supplies the cluster data (memoir Lemma 4.5.2)

The memoir takes an `ε`-uniform `ℓ'`-refinement of the clusters for the bi-universal walk. Here
`ℓ' = 6` and the six cells of a cluster are unions of `L / 6` subclusters, so no new refinement is
needed: the pairs of cells are regular as large sub-pairs of cluster pairs, and their degrees are
sums of the degrees into subclusters.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
  OverfullWork.ChenShan OverfullWork.ChenShan.ExpandedCycleVisit
open scoped Classical

attribute [-instance] Subtype.instDecidableEq

variable {V : Type*} [Fintype V] [DecidableEq V] {K L : ℕ} [NeZero K]

/-- The cluster at position `x`. -/
def ccl (Acl Bcl : Fin K → Finset V) (x : ℕ) : Finset V :=
  csub (L := 1) (fun i _ => Acl i) (fun i _ => Bcl i) 0 x

theorem superregular_subtype {G : Digraph V} {B X Y : Finset V} {ε d : ℝ} (hX : X ⊆ B) (hY : Y ⊆ B)
    (h : IsSuperregularPair G ε d X Y) :
    IsSuperregularPair (subD B G.Adj) ε d (X.subtype (· ∈ B)) (Y.subtype (· ∈ B)) := by
  apply superregular_pullDirectedPair G (Function.Embedding.subtype _) (Function.Embedding.subtype _)
  rw [subtype_map_of_mem hX, subtype_map_of_mem hY]
  exact h

omit [Fintype V] in
theorem card_subtype_of_sub {B X : Finset V} (hX : X ⊆ B) : #(X.subtype (· ∈ B)) = #X := by
  rw [card_subtype, filter_true_of_mem hX]

section Cells

variable {m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
  {Asub Bsub : Fin K → Fin L → Finset V}

theorem ccl_sub (x : ℕ) : ccl Acl Bcl x ⊆ clusterUnion Acl ∪ clusterUnion Bcl := by
  intro v hv
  unfold ccl csub at hv
  split_ifs at hv
  · exact mem_union_left _ (mem_clusterUnion.mpr ⟨_, hv⟩)
  · exact mem_union_right _ (mem_clusterUnion.mpr ⟨_, hv⟩)

theorem ccl_eq_biUnion (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (x : ℕ) :
    ccl Acl Bcl x = univ.biUnion fun h => csub Asub Bsub h x := by
  unfold ccl csub
  split_ifs
  · have h := acl_eq_biUnion (Asub := Asub) (by convert hP) (cyc K (x / 2))
    ext v
    have := Finset.ext_iff.mp h v
    simp only [mem_biUnion] at this ⊢
    exact this
  · have h := bcl_eq_biUnion (Bsub := Bsub) (by convert hP) (cyc K (x / 2))
    ext v
    have := Finset.ext_iff.mp h v
    simp only [mem_biUnion] at this ⊢
    exact this

theorem csub_sub_ccl (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (h : Fin L) (x : ℕ) :
    csub Asub Bsub h x ⊆ ccl Acl Bcl x := by
  unfold ccl csub
  split_ifs
  · exact hP.subA _ _
  · exact hP.subB _ _

theorem card_ccl (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (x : ℕ) :
    #(ccl Acl Bcl x) = m := by
  unfold ccl csub
  split_ifs
  · exact hP.part.card_A _
  · exact hP.part.card_B _

theorem card_csub (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (h : Fin L) (x : ℕ) :
    #(csub Asub Bsub h x) = m / L := by
  unfold csub
  split_ifs
  · exact hP.cardA _ _
  · exact hP.cardB _ _

theorem csub_disj (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (x : ℕ) (h h' : Fin L)
    (hh : h ≠ h') : Disjoint (csub Asub Bsub h x) (csub Asub Bsub h' x) := by
  unfold csub
  split_ifs
  · exact hP.disjA _ hh
  · exact hP.disjB _ hh

/-- The walk cells of a cluster. -/
noncomputable def rcell (Asub Bsub : Fin K → Fin L → Finset V) (b : Bool × Fin 3) (x : ℕ) :
    Finset V :=
  (blk L b).biUnion fun h => csub Asub Bsub h x

theorem mem_rcell {b : Bool × Fin 3} {x : ℕ} {v : V} :
    v ∈ rcell Asub Bsub b x ↔ ∃ h ∈ blk L b, v ∈ csub Asub Bsub h x := mem_biUnion

theorem rcell_sub (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (b : Bool × Fin 3) (x : ℕ) :
    rcell Asub Bsub b x ⊆ ccl Acl Bcl x :=
  biUnion_subset.mpr fun h _ => csub_sub_ccl hP h x

theorem card_rcell (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (hL6 : 6 ∣ L)
    (b : Bool × Fin 3) (x : ℕ) : #(rcell Asub Bsub b x) = L / 6 * (m / L) := by
  unfold rcell
  rw [card_biUnion (fun h _ h' _ hh => csub_disj hP x h h' hh),
    sum_congr rfl (fun h _ => card_csub hP h x), sum_const, card_blk hL6, smul_eq_mul]

theorem six_mul_card_rcell (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) (hL : 0 < L)
    (hL6 : 6 ∣ L) (b : Bool × Fin 3) (x : ℕ) : 6 * #(rcell Asub Bsub b x) = m := by
  rw [card_rcell hP hL6]
  obtain ⟨l, hl⟩ := hL6
  obtain ⟨s, hs⟩ := hP.dvd
  have h₁ : L / 6 = l := by omega
  have h₂ : m / L = s := by rw [hs, Nat.mul_div_cancel_left _ hL]
  rw [h₁, h₂, hs, hl]
  ring

theorem parK_cases {k : ℕ} {x y : Fin k} (hxy : parK y = !parK x) :
    (x.val % 2 = 0 ∧ y.val % 2 ≠ 0) ∨ (x.val % 2 ≠ 0 ∧ y.val % 2 = 0) := by
  unfold parK at hxy
  rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one y.val with h' | h' <;> simp [h, h'] at hxy ⊢

variable {Gd : Digraph V} {ε : ℝ}

theorem ccl_superregular (hS : IsBiSchemeDirW Gd K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub) {k : ℕ}
    {x y : Fin k} (hxy : parK y = !parK x) :
    IsSuperregularPair Gd ε (1 / 2) (ccl Acl Bcl x.val) (ccl Acl Bcl y.val) := by
  unfold ccl csub
  rcases parK_cases hxy with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [if_pos h, if_neg h']
    exact (hS.srCl _ _).1
  · rw [if_neg h, if_pos h']
    exact (hS.srCl _ _).2

theorem csub_superregular (hS : IsBiSchemeDirW Gd K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub) {k : ℕ}
    {x y : Fin k} (hxy : parK y = !parK x) (h h' : Fin L) :
    IsSuperregularPair Gd ε (1 / 2) (csub Asub Bsub h x.val) (csub Asub Bsub h' y.val) := by
  unfold csub
  rcases parK_cases hxy with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [if_pos h, if_neg h']
    exact (hS.srSub _ _ _ _).1
  · rw [if_neg h, if_pos h']
    exact (hS.srSub _ _ _ _).2

theorem rcell_superregular (hS : IsBiSchemeDirW Gd K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub) (hL : 0 < L)
    (hL6 : 6 ∣ L) {ε' : ℝ} (hε : 0 ≤ ε) (hεε : 6 * ε ≤ ε') (hε' : ε' ≤ 1) {k : ℕ} {x y : Fin k}
    (hxy : parK y = !parK x) (b b' : Bool × Fin 3) :
    IsSuperregularPair Gd ε' (1 / 2) (rcell Asub Bsub b x.val) (rcell Asub Bsub b' y.val) := by
  have hP := hS.part
  have hεε' : ε ≤ ε' := by linarith
  have hfrac (b : Bool × Fin 3) (x : ℕ) :
      (#(ccl Acl Bcl x) : ℝ) * ε ≤ #(rcell Asub Bsub b x) * ε' := by
    have h₁ : (m : ℝ) = 6 * (#(rcell Asub Bsub b x) : ℝ) := by
      exact_mod_cast (six_mul_card_rcell hP hL hL6 b x).symm
    rw [card_ccl hP, h₁]
    have h₂ := mul_le_mul_of_nonneg_left hεε (Nat.cast_nonneg (α := ℝ) #(rcell Asub Bsub b x))
    linarith
  have prof (b : Bool × Fin 3) (x : ℕ) (Q : Finset V)
      (h : ∀ h', |profileCount (csub Asub Bsub h' x) Q - 1 / 2 * (#(csub Asub Bsub h' x) : ℝ)| ≤
        ε' * (#(csub Asub Bsub h' x) : ℝ)) :
      |profileCount (rcell Asub Bsub b x) Q - 1 / 2 * (#(rcell Asub Bsub b x) : ℝ)| ≤
        ε' * (#(rcell Asub Bsub b x) : ℝ) := by
    unfold rcell
    convert profile_biUnion (blk L b) (fun h => csub Asub Bsub h x)
      (fun i _ j _ hij => csub_disj hP x i j hij) Q (fun i _ => h i)
  have hout : ∀ v ∈ rcell Asub Bsub b x.val, |profileCount (rcell Asub Bsub b' y.val)
      (outProfile Gd v) - 1 / 2 * (#(rcell Asub Bsub b' y.val) : ℝ)| ≤
        ε' * (#(rcell Asub Bsub b' y.val) : ℝ) := by
    intro v hv
    obtain ⟨h, hb, hh⟩ := mem_rcell.mp hv
    refine prof b' y.val _ fun h' => ?_
    obtain ⟨-, -, h₁, -⟩ := csub_superregular hS hxy h h'
    exact (h₁ v hh).trans (mul_le_mul_of_nonneg_right hεε' (Nat.cast_nonneg _))
  have hin : ∀ v ∈ rcell Asub Bsub b' y.val, |profileCount (rcell Asub Bsub b x.val)
      (inProfile Gd v) - 1 / 2 * (#(rcell Asub Bsub b x.val) : ℝ)| ≤
        ε' * (#(rcell Asub Bsub b x.val) : ℝ) := by
    intro v hv
    obtain ⟨h, hb, hh⟩ := mem_rcell.mp hv
    refine prof b x.val _ fun h' => ?_
    obtain ⟨-, -, -, h₁⟩ := csub_superregular hS hxy h' h
    exact (h₁ v hh).trans (mul_le_mul_of_nonneg_right hεε' (Nat.cast_nonneg _))
  exact superregular_sub (ccl_superregular hS hxy) (rcell_sub hP b _) (rcell_sub hP b' _)
    (hfrac b x.val) (hfrac b' y.val) hε' (by linarith) hout hin

end Cells

theorem exists_clusterData {Gd : Digraph V} {m k : ℕ} {ε₀ ε ε' : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin L → Finset V}
    (hS : IsBiSchemeDirW Gd K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub) (hL : 0 < L) (hL6 : 6 ∣ L)
    (h24 : 24 ∣ m) (hk : k = 2 * K) (hε : 0 ≤ ε) (hεε : 6 * ε ≤ ε') (hε' : ε' ≤ 1) :
    ∃ c : ↥(clusterUnion Acl ∪ clusterUnion Bcl) → Fin k,
      (∀ v x, c v = x ↔ v.val ∈ ccl Acl Bcl x.val) ∧
      ClusterData (subD (clusterUnion Acl ∪ clusterUnion Bcl) Gd.Adj) k L m ε' c
        (cellB (clusterUnion Acl ∪ clusterUnion Bcl) Asub Bsub k)
        (fun i => (rcell Asub Bsub i.1 i.2.val).subtype
          (· ∈ clusterUnion Acl ∪ clusterUnion Bcl)) := by
  have hP := hS.part
  obtain ⟨c, hc⟩ := exists_position hP.part hk
  replace hc (v x) : c v = x ↔ v.val ∈ ccl Acl Bcl x.val := hc v x
  have hfib (x : Fin k) : (univ.filter fun v => c v = x) =
      (ccl Acl Bcl x.val).subtype (· ∈ clusterUnion Acl ∪ clusterUnion Bcl) := by
    ext v
    rw [mem_filter, mem_subtype, hc]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hlab (h : Fin L) (x : Fin k) (v : ↥(clusterUnion Acl ∪ clusterUnion Bcl))
      (hv : v.val ∈ csub Asub Bsub h x.val) : c v = x := (hc v x).mpr (csub_sub_ccl hP _ _ hv)
  have hcov (v : ↥(clusterUnion Acl ∪ clusterUnion Bcl)) :
      ∃ h, v.val ∈ csub Asub Bsub h (c v).val := by
    have hv : v.val ∈ ccl Acl Bcl (c v).val := (hc v (c v)).mp rfl
    rw [ccl_eq_biUnion hP] at hv
    obtain ⟨h, -, hh⟩ := mem_biUnion.mp hv
    exact ⟨h, hh⟩
  have hεε' : ε ≤ ε' := by linarith
  refine ⟨c, hc, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    rw [hfib, card_subtype_of_sub (ccl_sub _), card_ccl hP]
  · rintro ⟨h, x⟩
    exact (card_subtype_of_sub ((csub_sub_ccl hP h x.val).trans (ccl_sub _))).trans
      (card_csub hP _ _)
  · rintro ⟨h, x⟩ ⟨h', y⟩ hne
    rw [disjoint_left]
    intro v hv hv'
    have hv₁ : v.val ∈ csub Asub Bsub h x.val := mem_subtype.mp hv
    have hv₂ : v.val ∈ csub Asub Bsub h' y.val := mem_subtype.mp hv'
    have hxy : x = y := (hlab h x v hv₁).symm.trans (hlab h' y v hv₂)
    subst hxy
    by_cases he : h = h'
    · exact hne (by rw [he])
    · exact disjoint_left.mp (csub_disj hP _ _ _ he) hv₁ hv₂
  · intro v
    obtain ⟨h, hh⟩ := hcov v
    exact ⟨(h, c v), mem_subtype.mpr hh⟩
  · rintro ⟨h, x⟩ v hv
    exact hlab h x v (mem_subtype.mp hv)
  · rintro ⟨b, x⟩
    refine (card_subtype_of_sub ((rcell_sub hP b x.val).trans (ccl_sub _))).trans ?_
    have := six_mul_card_rcell hP hL hL6 b x.val
    obtain ⟨l, hl⟩ := h24
    omega
  · rintro ⟨b, x⟩ ⟨b', y⟩ hne
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨h, hb, hh⟩ := mem_rcell.mp (mem_subtype.mp hv)
    obtain ⟨h', hb', hh'⟩ := mem_rcell.mp (mem_subtype.mp hv')
    have hxy : x = y := (hlab h x v hh).symm.trans (hlab h' y v hh')
    subst hxy
    by_cases he : h = h'
    · subst he
      exact hne (Prod.ext (blk_unique hb hb') rfl)
    · exact disjoint_left.mp (csub_disj hP _ _ _ he) hh hh'
  · intro v
    obtain ⟨h, hh⟩ := hcov v
    obtain ⟨b, hb⟩ := exists_blk h
    exact ⟨(b, c v), mem_subtype.mpr (mem_rcell.mpr ⟨h, hb, hh⟩)⟩
  · rintro ⟨b, x⟩ v hv
    obtain ⟨h, hb, hh⟩ := mem_rcell.mp (mem_subtype.mp hv)
    exact hlab h x v hh
  · intro x y hxy
    rw [hfib, hfib]
    exact superregular_subtype (ccl_sub _) (ccl_sub _)
      (superregular_recentre (ccl_superregular hS hxy) (by linarith) (by simpa using hεε'))
  · intro b b' x y hxy
    exact superregular_subtype ((rcell_sub hP b x.val).trans (ccl_sub _))
      ((rcell_sub hP b' y.val).trans (ccl_sub _))
      (rcell_superregular hS hL hL6 hε hεε hε' hxy b b')

end CKLOT
