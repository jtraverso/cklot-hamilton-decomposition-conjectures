/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipGrob
public import CKLOTMain.Bipartite.BipAlphaNum

@[expose] public section

/-!
# The directed robustly decomposable digraph (memoir §4.7, Steps 3–4)

`DirRob` packages the fine and the coarse special factors, the chord absorber and the parity
reserve, with the robust decomposition property. `exists_dirRob` builds it from an oriented
bi-scheme, balanced exceptional systems with prescribed intervals and styles, and `BipRob`.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.InducedDigraphSampling
  OverfullWork.DirectedSpanningConfiguration
open scoped Classical

attribute [-instance] Subtype.instDecidableEq

universe u

/-- The same fixed system in a larger digraph. -/
def FixSys.mono {α : Type*} {Gd Gd' : Digraph α} {A S E : Finset α} (h : Gd ≤ Gd')
    (X : FixSys Gd A S E) : FixSys Gd' A S E where
  P := X.P
  Fict := X.Fict
  sys := ⟨X.sys.len, X.sys.nodup, X.sys.disj, fun p hp =>
    (X.sys.chain p hp).imp fun _ _ h' => h'.imp (fun h' => h h') id⟩
  head := X.head
  last := X.last
  cardS := X.cardS
  cardE := X.cardE
  cover := X.cover
  fict_in := X.fict_in
  fict_match := X.fict_match
  fict_avoid := X.fict_avoid

section Degrees

variable {α : Type*} [Fintype α]

theorem degree_sup_le (D E : Digraph α) (v : α) :
    inDegree (D ⊔ E) v ≤ inDegree D v + inDegree E v ∧
      outDegree (D ⊔ E) v ≤ outDegree D v + outDegree E v := by
  constructor
  · refine (card_le_card (t := (univ.filter fun u => D.Adj u v) ∪ univ.filter fun u => E.Adj u v)
      fun x hx => ?_).trans (card_union_le _ _)
    simpa [Digraph.sup_adj] using hx
  · refine (card_le_card (t := (univ.filter fun u => D.Adj v u) ∪ univ.filter fun u => E.Adj v u)
      fun x hx => ?_).trans (card_union_le _ _)
    simpa [Digraph.sup_adj] using hx

theorem degree_iSup_le {I : Type*} [Fintype I] (D : I → Digraph α) (v : α) :
    inDegree (⨆ i, D i) v ≤ ∑ i, inDegree (D i) v ∧
      outDegree (⨆ i, D i) v ≤ ∑ i, outDegree (D i) v := by
  constructor
  · refine (card_le_card (t := univ.biUnion fun i => univ.filter fun u => (D i).Adj u v)
      fun x hx => ?_).trans card_biUnion_le
    simpa [Digraph.iSup_adj] using hx
  · refine (card_le_card (t := univ.biUnion fun i => univ.filter fun u => (D i).Adj v u)
      fun x hx => ?_).trans card_biUnion_le
    simpa [Digraph.iSup_adj] using hx

/-- The arcs of a digraph on `↥B` as arcs on the whole vertex type. -/
def liftD {B : Finset α} (D : Digraph ↥B) : Digraph α :=
  ⟨fun u v => ∃ x y : ↥B, x.val = u ∧ y.val = v ∧ D.Adj x y⟩

theorem liftD_degree {B : Finset α} (D : Digraph ↥B) {Δ : ℕ}
    (h : ∀ v, inDegree D v ≤ Δ ∧ outDegree D v ≤ Δ) (v : α) :
    inDegree (liftD D) v ≤ Δ ∧ outDegree (liftD D) v ≤ Δ := by
  by_cases hv : v ∈ B
  · constructor
    · refine (card_le_card (t := (univ.filter fun x => D.Adj x ⟨v, hv⟩).map
        (Function.Embedding.subtype _)) fun u hu => ?_).trans ((card_map _).trans_le (h ⟨v, hv⟩).1)
      obtain ⟨x, y, rfl, rfl, hxy⟩ := (mem_filter.mp hu).2
      exact mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hxy⟩, rfl⟩
    · refine (card_le_card (t := (univ.filter fun x => D.Adj ⟨v, hv⟩ x).map
        (Function.Embedding.subtype _)) fun u hu => ?_).trans ((card_map _).trans_le (h ⟨v, hv⟩).2)
      obtain ⟨x, y, rfl, rfl, hxy⟩ := (mem_filter.mp hu).2
      exact mem_map.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hxy⟩, rfl⟩
  · constructor
    · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)).trans_le (Nat.zero_le _)
      rintro u - ⟨x, y, -, rfl, -⟩
      exact hv y.prop
    · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)).trans_le (Nat.zero_le _)
      rintro u - ⟨x, y, rfl, -, -⟩
      exact hv x.prop

end Degrees

variable {V : Type u} [Fintype V] [DecidableEq V] {K : ℕ} [NeZero K]

/-- The systems of both families of special factors. -/
def allCons {α J J' : Type*} {Gd Gd' : Digraph α} {f n f' n' r r' : ℕ}
    {C : J × Fin (f * n) → Finset α} {C' : J' × Fin (f' * n') → Finset α} {hn : 0 < n}
    {hn' : 0 < n'} (Xf : Fam Gd C hn r) (Xc : Fam Gd' C' hn' r') :
    (Fin r × (J × Fin f)) ⊕ (Fin r' × (J' × Fin f')) → α → α → Prop := fun i => match i with
  | .inl i => (Xf i.1 i.2).cons
  | .inr i => (Xc i.1 i.2).cons

/-- The fictive pairs of both families of special factors. -/
def allFict {α J J' : Type*} {Gd Gd' : Digraph α} {f n f' n' r r' : ℕ}
    {C : J × Fin (f * n) → Finset α} {C' : J' × Fin (f' * n') → Finset α} {hn : 0 < n}
    {hn' : 0 < n'} (Xf : Fam Gd C hn r) (Xc : Fam Gd' C' hn' r') :
    (Fin r × (J × Fin f)) ⊕ (Fin r' × (J' × Fin f')) → Finset (α × α) := fun i => match i with
  | .inl i => (Xf i.1 i.2).Fict
  | .inr i => (Xc i.1 i.2).Fict

/-- The directed robustly decomposable digraph. -/
structure DirRob (Gd : Digraph V) (A₀ B₀ : Finset V) (Acl Bcl : Fin K → Finset V) {f : ℕ}
    (Asub Bsub : Fin K → Fin f → Finset V) (ε₀ : ℝ) (m n q r₃ sC rca r : ℕ) (hn : 0 < n) (hq : 0 < q)
    (JF : Fin r₃ → Fin f → Fin f → Finset (List V)) (JC : Fin sC → Fin 7 → Fin 1 → Finset (List V))
    where
  /-- fine special factors -/
  Xf : Fam (subD (clusterUnion Acl ∪ clusterUnion Bcl) Gd.Adj)
    (cellB (clusterUnion Acl ∪ clusterUnion Bcl) Asub Bsub (f * n)) hn r₃
  Lf : Fin r₃ → Fin f → Fin f → List (JSkel V)
  Uf : Fin r₃ → Fin f → Fin f → List V
  Sf : Fin r₃ → Fin f → Fin f → List (Seg V)
  Pf : Fin r₃ → Fin f → Fin f → Finset (List V)
  fine : BFData (Gd := Gd) (clusterUnion Acl ∪ clusterUnion Bcl) A₀ B₀ Acl Bcl Asub Bsub ε₀ m r₃ f n
    hn JF Xf Lf Uf Sf Pf
  /-- the digraph of the coarse factors -/
  G' : Digraph V
  Xc : Fam (subD (clusterUnion Acl ∪ clusterUnion Bcl) G'.Adj)
    (cellB (clusterUnion Acl ∪ clusterUnion Bcl) (fun i (_ : Fin 1) => Acl i) (fun i _ => Bcl i)
      (7 * q)) hq sC
  Lc : Fin sC → Fin 7 → Fin 1 → List (JSkel V)
  Uc : Fin sC → Fin 7 → Fin 1 → List V
  Sc : Fin sC → Fin 7 → Fin 1 → List (Seg V)
  Pc : Fin sC → Fin 7 → Fin 1 → Finset (List V)
  coarse : BFData (Gd := G') (clusterUnion Acl ∪ clusterUnion Bcl) A₀ B₀ Acl Bcl
    (fun i (_ : Fin 1) => Acl i) (fun i _ => Bcl i) ε₀ m sC 7 q hq JC Xc Lc Uc Sc Pc
  CA : Digraph ↥(clusterUnion Acl ∪ clusterUnion Bcl)
  Pa : Digraph ↥(clusterUnion Acl ∪ clusterUnion Bcl)
  le' : G' ≤ Gd
  leCA : CA ≤ subD _ Gd.Adj
  lePa : Pa ≤ subD _ Gd.Adj
  degCA : ∀ v, inDegree CA v = rca ∧ outDegree CA v = rca
  degPa : ∀ v, inDegree Pa v = 5 * sC ∧ outDegree Pa v = 5 * sC
  disj : Disjoint Pa CA
  disjAf : ∀ a j, Disjoint CA (Xf a j).realD
  disjAc : ∀ a j, Disjoint CA (Xc a j).realD
  disjPf : ∀ a j, Disjoint Pa (Xf a j).realD
  disjPc : ∀ a j, Disjoint Pa (Xc a j).realD
  disjfc : ∀ a b j j', Disjoint (Xf a j).realD (Xc b j').realD
  rob : ∀ H : Digraph ↥(clusterUnion Acl ∪ clusterUnion Bcl),
    (∀ v, inDegree H v = r ∧ outDegree H v = r) →
    (∀ x y, H.Adj x y → (x.val ∈ clusterUnion Acl ∧ y.val ∈ clusterUnion Bcl) ∨
      (x.val ∈ clusterUnion Bcl ∧ y.val ∈ clusterUnion Acl)) →
    Disjoint H CA → Disjoint H Pa → (∀ a j, Disjoint H (Xf a j).realD) →
    (∀ a j, Disjoint H (Xc a j).realD) → DecompOf (allCons Xf Xc) (allFict Xf Xc) (H ⊔ (CA ⊔ Pa))

/-- The parity of the position of a clustered vertex is its side. -/
theorem parK_position {m k : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) {v : V} {x : Fin k} (h : v ∈ ccl Acl Bcl x.val) :
    parK x = decide (v ∈ clusterUnion Bcl) := by
  unfold ccl csub at h
  unfold parK
  split_ifs at h with hx
  · have h₁ : v ∉ clusterUnion Bcl := by
      intro hv
      obtain ⟨j, hj⟩ := mem_clusterUnion.mp hv
      exact disjoint_left.mp (hP.disj_AB _ _) h hj
    simp [h₁, hx]
  · have h₁ : v ∈ clusterUnion Bcl := mem_clusterUnion.mpr ⟨_, h⟩
    simp [h₁, show x.val % 2 = 1 by omega]

set_option maxHeartbeats 1600000 in
theorem exists_dirRob {Gd : Digraph V} (Gu : SimpleGraph V) {f m n q r₃ sC rca r : ℕ}
    {ε₀ δ εα t₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {Asub Bsub : Fin K → Fin f → Finset V}
    (hS : IsBiSchemeDirW Gd K f m ε₀ δ A₀ B₀ Acl Bcl Asub Bsub) (hf0 : 0 < f) (hf6 : 6 ∣ f)
    (h24 : 24 ∣ m) (hm : 0 < m) (hfK : f ∣ K) (h7K : 7 ∣ K) (hn1 : n = 2 * (K / f))
    (hq1 : q = 2 * (K / 7)) (hn : 0 < n) (hq : 0 < q) (hk : 7 * q = f * n)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 32) (hδα : 6 * δ ≤ εα) (hεα : εα ≤ 1)
    {JF : Fin r₃ → Fin f → Fin f → Finset (List V)} {JC : Fin sC → Fin 7 → Fin 1 → Finset (List V)}
    (hJF : BESFam Gu A₀ B₀ Acl Bcl Asub Bsub ε₀ r₃ f JF)
    (hJC : BESFam Gu A₀ B₀ Acl Bcl (fun i (_ : Fin 1) => Acl i) (fun i _ => Bcl i) ε₀ sC 7 JC)
    (hq₃ : 768 * r₃ ≤ m / f) (hqC : 768 * sC ≤ m)
    (hA : 8 + 16 * ε₀ * Fintype.card V ≤ ((m / f : ℕ) : ℝ))
    (hB : 40 * (2 * ((K / f : ℕ) : ℝ) + 8) * (4 * ε₀ * Fintype.card V + 1) <
      7 * ((m / f : ℕ) : ℝ))
    (hBc : 40 * (2 * ((K / 7 : ℕ) : ℝ) + 8) * (4 * ε₀ * Fintype.card V + 1) < 7 * (m : ℝ))
    (ht₀ : 2 * (ε₀ * Fintype.card V) ≤ t₀) (hdel : 1024 * ((rca : ℝ) + r₃) ≤ m)
    (hrob : ∀ (c : ↥(clusterUnion Acl ∪ clusterUnion Bcl) → Fin (f * n))
      (Ce : Fin f × Fin (f * n) → Finset ↥(clusterUnion Acl ∪ clusterUnion Bcl))
      (Ro : (Bool × Fin 3) × Fin (f * n) → Finset ↥(clusterUnion Acl ∪ clusterUnion Bcl)),
      ClusterData (subD (clusterUnion Acl ∪ clusterUnion Bcl) Gd.Adj) (f * n) f m εα c Ce Ro →
      ∀ Xf : Fam (subD (clusterUnion Acl ∪ clusterUnion Bcl) Gd.Adj) Ce hn r₃,
      (∀ a b j j', (a, j) ≠ (b, j') → Disjoint (Xf a j).realD (Xf b j').realD) →
      (∀ a j, (#(Xf a j).Fict : ℝ) ≤ t₀) →
      BipRob (subD (clusterUnion Acl ∪ clusterUnion Bcl) Gd.Adj) (fun v => parK (c v)) rca r sC t₀ Xf
        (fun i : Fin 1 × Fin (7 * q) => univ.filter fun v => c v = finCongr hk i.2) hq) :
    Nonempty (DirRob Gd A₀ B₀ Acl Bcl Asub Bsub ε₀ m n q r₃ sC rca r hn hq JF JC) := by
  have hP := hS.part
  have hKf : f * (K / f) = K := Nat.mul_div_cancel' hfK
  have hf2 : 2 ≤ f := by
    obtain ⟨l, rfl⟩ := hf6
    omega
  have hk2 : f * n = 2 * K := by
    rw [hn1]
    calc f * (2 * (K / f)) = 2 * (f * (K / f)) := by ring
      _ = 2 * K := by rw [hKf]
  obtain ⟨c, hc, hCD⟩ := exists_clusterData hS hf0 hf6 h24 hk2 hδ0 hδα hεα
  obtain ⟨Xf, Lf, Uf, Sf, Pf, hXf⟩ := exists_bfData Gu hS hf2 hfK hn1 hn hJF hδ0
    (by linarith) hq₃ hA hB
  have hR := hrob c _ _ hCD Xf hXf.disj (fun a ⟨h, i⟩ => (hXf.card a i h).trans ht₀)
  have hcell : (fun i : Fin 1 × Fin (7 * q) => univ.filter fun v => c v = finCongr hk i.2) =
      cellB (clusterUnion Acl ∪ clusterUnion Bcl) (fun i (_ : Fin 1) => Acl i) (fun i _ => Bcl i)
        (7 * q) := by
    funext i
    ext v
    rw [mem_filter, hc]
    unfold cellB
    rw [mem_subtype]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  rw [hcell] at hR
  obtain ⟨CA, c₁, c₂, c₃, c₄⟩ := hR
  let Δ := rca + r₃
  let R : Digraph ↥(clusterUnion Acl ∪ clusterUnion Bcl) := CA ⊔ ⨆ a, ⨆ j, (Xf a j).consD
  have hcells (i : Fin f × Fin (f * n)) :
      #(cellB (clusterUnion Acl ∪ clusterUnion Bcl) Asub Bsub (f * n) i) = m / f := hCD.cardC i
  have hround (a : Fin r₃) := fam_round_degree hf2 hcells hCD.disjC hCD.coverC (Xf a)
  have hRdeg (v) : inDegree R v ≤ Δ ∧ outDegree R v ≤ Δ := by
    have h₁ := degree_sup_le CA (⨆ a, ⨆ j, (Xf a j).consD) v
    have h₂ := degree_iSup_le (fun a => ⨆ j, (Xf a j).consD) v
    rw [sum_congr rfl (fun a _ => ((hround a).2 v).1),
      sum_congr rfl (fun a _ => ((hround a).2 v).2)] at h₂
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h₂
    have h₃ := c₂ v
    change inDegree (CA ⊔ _) v ≤ rca + r₃ ∧ outDegree (CA ⊔ _) v ≤ rca + r₃
    omega
  let G' := delArcs Gd (liftD R)
  have hGle : G' ≤ Gd := fun _ _ h => h.1
  have hnotR {x y} (h : (subD (clusterUnion Acl ∪ clusterUnion Bcl) G'.Adj).Adj x y) :
      ¬ R.Adj x y := fun h' => h.2 ⟨x, y, rfl, rfl, h'⟩
  have hS' : IsBiSchemeDirW G' K 1 m ε₀ (1 / 16) A₀ B₀ Acl Bcl (fun i _ => Acl i)
      (fun i _ => Bcl i) := by
    refine hS.one.of_deletion (isSparseDeletion_delArcs Gd (liftD R) (liftD_degree R hRdeg))
      (by linarith) (by norm_num) (by norm_num) (by rw [Nat.div_one]; exact hm) ?_
    rw [Nat.div_one]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h₁ : ((Δ : ℕ) : ℝ) = rca + r₃ := by push_cast [Δ]; ring
    rw [h₁]
    nlinarith
  obtain ⟨Xc, Lc, Uc, Sc, Pc, hXc⟩ := exists_bfData Gu hS' (by norm_num) h7K hq1 hq hJC
    (by norm_num) le_rfl (by rw [Nat.div_one]; exact hqC)
    (by
      rw [Nat.div_one]
      refine hA.trans ?_
      exact_mod_cast Nat.div_le_self _ _)
    (by rw [Nat.div_one]; exact hBc)
  have hsub : subD (clusterUnion Acl ∪ clusterUnion Bcl) G'.Adj ≤
      subD (clusterUnion Acl ∪ clusterUnion Bcl) Gd.Adj := fun _ _ h => hGle h
  have hAc (a j) : Disjoint CA (Xc a j).realD := by
    rw [disjoint_iff_inf_le]
    rintro x y ⟨h₁, h₂⟩
    exact hnotR ((Xc a j).realD_le h₂) (Or.inl h₁)
  have hfc (a b j j') : Disjoint (Xf a j).realD (Xc b j').realD := by
    rw [disjoint_iff_inf_le]
    rintro x y ⟨h₁, h₂⟩
    refine hnotR ((Xc b j').realD_le h₂) (Or.inr ?_)
    rw [Digraph.iSup_adj]
    refine ⟨a, ?_⟩
    rw [Digraph.iSup_adj]
    exact ⟨j, h₁.1⟩
  obtain ⟨Pa, p₁, p₂, p₃, p₄, p₅, p₆⟩ := c₄ (fun a j => (Xc a j).mono hsub)
    (fun a b j j' h => hXc.disj a b j j' h) hfc hAc
    (fun a ⟨h, i⟩ => (hXc.card a i h).trans ht₀)
  refine ⟨⟨Xf, Lf, Uf, Sf, Pf, hXf, G', Xc, Lc, Uc, Sc, Pc, hXc, CA, Pa, hGle, c₁, p₁, c₂, p₂, p₃,
    c₃, hAc, p₄, p₅, hfc, fun H h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩⟩
  have hside : ∀ x y, H.Adj x y → parK (c y) = !parK (c x) := by
    intro x y hxy
    have hx := parK_position hP.part ((hc x (c x)).mp rfl)
    have hy := parK_position hP.part ((hc y (c y)).mp rfl)
    have hAB {v : V} (h : v ∈ clusterUnion Acl) : v ∉ clusterUnion Bcl := by
      intro h'
      obtain ⟨i, hi⟩ := mem_clusterUnion.mp h
      obtain ⟨j, hj⟩ := mem_clusterUnion.mp h'
      exact disjoint_left.mp (hP.part.disj_AB i j) hi hj
    change parK (c y) = !parK (c x)
    rw [hx, hy]
    rcases h₂ x y hxy with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp [hAB h, h']
    · simp [hAB h', h]
  obtain ⟨τ, t₁, t₂, t₃, t₄⟩ := p₆ H h₁ hside h₃ h₄ h₅ h₆
  refine ⟨τ, t₁, ?_, ?_, ?_⟩
  · rintro (i | i) x y h
    · exact t₂ (.inl i) x y h
    · exact t₂ (.inr i) x y h
  · rintro (i | i) (i' | i') x hne h h'
    · exact t₃ (.inl i) (.inl i') x hne h h'
    · exact t₃ (.inl i) (.inr i') x hne h h'
    · exact t₃ (.inr i) (.inl i') x hne h h'
    · exact t₃ (.inr i) (.inr i') x hne h h'
  · intro x y
    have h := t₄ x y
    simp only [Sum.exists] at h ⊢
    exact h

end CKLOT
