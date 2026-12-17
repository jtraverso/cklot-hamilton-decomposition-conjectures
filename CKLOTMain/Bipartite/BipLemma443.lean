/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipBEPSQ
public import CKLOTBipartite.BipLemma461Aux

/-!
# Lemma 4.4.3: a balanced exceptional system extends to a balanced exceptional path system

**Lemma 4.4.3** (`lemma_4_4_3`). Let `(G, P, P')` be a `[K, L, m, ε₀, ε]`-bi-scheme; only
(BSch1')–(BSch3') are used (`IsBiSchemeDirW`; `IsBiSchemeDir.toW` gives the memoir's form), `I = A_s B_s … A_{s+len}` an interval of the cluster cycle (`1 ≤ len < K`), `J`
an `(i₁, i₂, i₃, i₄)`-BES of style `h` with `i₁, …, i₄` interior to `I`, labelled by `Lab`. Then there
is a balanced exceptional path system of style `h` for `G` spanning `I` and containing `J`, in the
starred form `IsBEPS` (`P*₁,dir = U ++ segL S` consistent with `J*`, other paths `Ps`).

Proof as in the memoir, except that (BSch4') is not used: the memoir chooses `z_r` in the common
neighbourhood of `y_r` and `w_{r+1}` ((BSch4')); here `z_r w_{r+1}` (and the pairs `b a` of the
zigzag paths) are chosen jointly as an arc between two large sets of a superregular pair
(`exists_arc_of_superregular`). `exists_Q` builds `P*₁,dir` (`z' w₁ x₁ y₁ z₁ w₂ …` plus a path through the
unused positions) and the extra paths `P^k_r`; by `count_QP` every subcluster of the interval
meets `Q` in exactly `NQ` vertices; the residual subclusters are filled by perfect matchings of
the superregular pairs (`exists_residual_matching`, `exists_rows`).

Explicit numerics instead of the hierarchy `1/n ≪ ε, ε₀ ≪ 1`, `ε₀ ≪ 1/K, 1/L`:
`(2 len + 8)(4ε₀n + 1) < (1 − ε)m/5L` (greedy choices; we bound the used vertices globally, not
per cluster, hence the factor `len ≤ K`), `ε ≤ 1/6` (so that the arc threshold `εm/L` fits) and `ε m/L + 2 + 4ε₀n ≤ (1/2 − ε) m/L` (matchings).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {K L : ℕ} [NeZero K]

/-- The subcluster at a position: `(true, t) ↦ A_{s+t,h}`, `(false, t) ↦ B_{s+t,h}`. -/
def clP (Asub Bsub : Fin K → Fin L → Finset V) (h : Fin L) (s : ℕ) (p : Bool × ℕ) : Finset V :=
  if p.1 then Asub (cyc K (s + p.2)) h else Bsub (cyc K (s + p.2)) h

theorem clP_true (Asub Bsub : Fin K → Fin L → Finset V) (h : Fin L) (s t : ℕ) :
    clP Asub Bsub h s (true, t) = Asub (cyc K (s + t)) h := by simp [clP]

theorem clP_false (Asub Bsub : Fin K → Fin L → Finset V) (h : Fin L) (s t : ℕ) :
    clP Asub Bsub h s (false, t) = Bsub (cyc K (s + t)) h := by simp [clP]

theorem cyc_inj {s t t' : ℕ} (ht : t < K) (ht' : t' < K) (h : cyc K (s + t) = cyc K (s + t')) :
    t = t' := by
  simp only [cyc, Fin.mk.injEq] at h
  have h' : t ≡ t' [MOD K] := Nat.ModEq.add_left_cancel' s h
  unfold Nat.ModEq at h'
  rwa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at h'

section Part

variable {m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
  {Asub Bsub : Fin K → Fin L → Finset V}

theorem clP_disjoint (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) {h : Fin L}
    {s len : ℕ} (hlenK : len < K) {p q : Bool × ℕ} (hp : ValidP len p) (hq : ValidP len q)
    (hpq : p ≠ q) : Disjoint (clP Asub Bsub h s p) (clP Asub Bsub h s q) := by
  obtain ⟨b, t⟩ := p
  obtain ⟨b', t'⟩ := q
  obtain ⟨hp1, -⟩ := hp
  obtain ⟨hq1, -⟩ := hq
  simp only at hp1 hq1
  cases b <;> cases b' <;> simp only [clP_true, clP_false]
  · have htt : t ≠ t' := fun h => hpq (by rw [h])
    have hc : cyc K (s + t) ≠ cyc K (s + t') := fun h => htt (cyc_inj (by omega) (by omega) h)
    exact (hP.part.disj_B hc).mono (hP.subB _ _) (hP.subB _ _)
  · exact ((hP.part.disj_AB _ _).symm).mono (hP.subB _ _) (hP.subA _ _)
  · exact (hP.part.disj_AB _ _).mono (hP.subA _ _) (hP.subB _ _)
  · have htt : t ≠ t' := fun h => hpq (by rw [h])
    have hc : cyc K (s + t) ≠ cyc K (s + t') := fun h => htt (cyc_inj (by omega) (by omega) h)
    exact (hP.part.disj_A hc).mono (hP.subA _ _) (hP.subA _ _)

theorem disjoint_clusterUnion_AB (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) :
    Disjoint (clusterUnion Acl) (clusterUnion Bcl) := by
  rw [disjoint_left]
  intro v hA hB
  obtain ⟨i, hi⟩ := mem_clusterUnion.1 hA
  obtain ⟨j, hj⟩ := mem_clusterUnion.1 hB
  exact disjoint_left.1 (hP.part.disj_AB i j) hi hj

theorem not_mem_exc_of_A (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) {v : V}
    (hv : v ∈ clusterUnion Acl) : v ∉ A₀ ∪ B₀ := by
  obtain ⟨i, hi⟩ := mem_clusterUnion.1 hv
  exact disjoint_left.1 (hP.part.disj_A_exc i) hi

theorem not_mem_exc_of_B (hP : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub) {v : V}
    (hv : v ∈ clusterUnion Bcl) : v ∉ A₀ ∪ B₀ := by
  obtain ⟨i, hi⟩ := mem_clusterUnion.1 hv
  exact disjoint_left.1 (hP.part.disj_B_exc i) hi

end Part

/-- Positions of a skeleton are valid. -/
theorem valid_of_mem_skP {len : ℕ} (hlen : 1 ≤ len) {T : List ℕ}
    (hT : ∀ t ∈ T, 1 ≤ t ∧ t < len) {p : Bool × ℕ} (hp : p ∈ skP len T) : ValidP len p := by
  simp only [skP, sprP, prP, List.mem_cons, List.mem_flatMap, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | ⟨q, hq, hpq⟩
  · exact ⟨Nat.zero_le _, by simp⟩
  · rcases hq with ⟨t, ht, rfl⟩ | rfl
    · have := hT t ht
      rcases hpq with rfl | rfl
      · exact ⟨this.2.le, fun _ => this.2⟩
      · exact ⟨this.2.le, by simp⟩
    · rcases hpq with rfl | rfl
      · exact ⟨Nat.zero_le _, fun _ => by omega⟩
      · exact ⟨le_rfl, by simp⟩

theorem skP_head (len : ℕ) (T : List ℕ) : (skP len T).head? = some (true, 0) := rfl

theorem skP_getLast (len : ℕ) (T : List ℕ) : (skP len T).getLast? = some (true, len) := by
  simp [skP, sprP, prP_append, prP_cons, prP_nil, List.getLast?_cons, List.getLast?_append]

theorem forall₂_head {α β : Type*} {R : α → β → Prop} {l : List α} {ps : List β}
    (h : List.Forall₂ R l ps) : ∀ v ∈ l.head?, ∀ q ∈ ps.head?, R v q := by
  cases h with
  | nil => simp
  | cons h1 _ => intro v hv q hq; cases hv; cases hq; exact h1

theorem forall₂_getLast {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {ps : List β}, List.Forall₂ R l ps → ∀ v ∈ l.getLast?, ∀ q ∈ ps.getLast?, R v q
  | [], [], _ => by simp
  | [a], [b], List.Forall₂.cons h1 _ => by
    intro v hv q hq; cases hv; cases hq; exact h1
  | a :: a' :: l, b :: b' :: ps, List.Forall₂.cons _ h2 => by
    intro v hv q hq
    rw [List.getLast?_cons_cons] at hv hq
    exact forall₂_getLast h2 v hv q hq
  | [_], _ :: _ :: _, List.Forall₂.cons _ h2 => by cases h2
  | _ :: _ :: _, [_], List.Forall₂.cons _ h2 => by cases h2

theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {ps : List β}, List.Forall₂ R l ps → ∀ v ∈ l, ∃ q ∈ ps, R v q
  | [], [], _ => by simp
  | a :: l, b :: ps, List.Forall₂.cons h1 h2 => by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨b, List.mem_cons_self, h1⟩
    · obtain ⟨q, hq, h⟩ := forall₂_mem_left h2 v hv
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- `segL S` is a chain of `G`-edges and fictive pairs. -/
theorem isChain_segL {R F : V → V → Prop} :
    ∀ S : List (Seg V), (∀ t ∈ S, F t.x t.y) → (∀ t ∈ S, t.tl.IsChain R) →
      S.IsChain (fun t t' => R t.last t'.x) → (segL S).IsChain fun u v => R u v ∨ F u v
  | [], _, _, _ => by simp [segL]
  | t :: S', hF, hT, hC => by
    have hseg : segL (t :: S') = t.x :: t.y :: (t.W ++ segL S') := by simp [segL, Seg.list]
    rw [hseg, List.isChain_cons_cons]
    refine ⟨Or.inr (hF t List.mem_cons_self), ?_⟩
    have htl : t.y :: (t.W ++ segL S') = t.tl ++ segL S' := rfl
    rw [htl, List.isChain_append]
    refine ⟨(hT t List.mem_cons_self).imp fun _ _ h => Or.inl h,
      isChain_segL S' (fun t' h => hF t' (List.mem_cons_of_mem _ h))
        (fun t' h => hT t' (List.mem_cons_of_mem _ h)) hC.tail, ?_⟩
    intro a ha b hb
    rw [segL_head?] at hb
    rcases S' with _ | ⟨t', S''⟩
    · simp at hb
    · simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at hb
      subst hb
      have hl : t.tl.getLast? = some t.last := List.getLast?_eq_getLast _
      rw [hl] at ha
      cases ha
      exact Or.inl (List.isChain_cons_cons.1 hC).1

theorem isChain_U_segL {R F : V → V → Prop} {U : List V} {S : List (Seg V)}
    (hU : (U ++ (S.head?.map Seg.x).toList).IsChain R) (hF : ∀ t ∈ S, F t.x t.y)
    (hT : ∀ t ∈ S, t.tl.IsChain R) (hC : S.IsChain (fun t t' => R t.last t'.x)) :
    (U ++ segL S).IsChain fun u v => R u v ∨ F u v := by
  rw [List.isChain_append] at hU ⊢
  refine ⟨hU.1.imp fun _ _ h => Or.inl h, isChain_segL S hF hT hC, ?_⟩
  intro a ha b hb
  rw [segL_head?] at hb
  refine Or.inl (hU.2.2 a ha b ?_)
  rcases S with _ | ⟨t, S'⟩
  · simp at hb
  · simpa using hb

theorem infix_segL {S : List (Seg V)} {t : Seg V} (ht : t ∈ S) : [t.x, t.y] <:+: segL S := by
  have h1 : t.list <:+: segL S :=
    List.infix_of_mem_flatten (List.mem_map.2 ⟨t, ht, rfl⟩)
  exact (List.prefix_iff_eq_take.2 (by simp [Seg.list])).isInfix.trans h1

open scoped Classical in
/-- A `[K, L, m, ε₀, ε]`-bi-scheme **without (BSch4')**: (BSch1')–(BSch3') only, i.e. the
partition, the orientation, bipartiteness and the superregular pairs. Lemmas 4.4.3 and 4.4.4 need
only this (a change of proof, not of the memoir's statements, since every
`IsBiSchemeDir` is one, `IsBiSchemeDir.toW`). -/
structure IsBiSchemeDirW (G : Digraph V) (K L m : ℕ) (ε₀ ε : ℝ) (A₀ B₀ : Finset V)
    (Acl Bcl : Fin K → Finset V) (Asub Bsub : Fin K → Fin L → Finset V) : Prop where
  part : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub
  oriented : ∀ u v, G.Adj u v → ¬ G.Adj v u
  bip : ∀ u v, G.Adj u v → (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Bcl) ∨
    (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Acl)
  srSub : ∀ i i' h h', IsSuperregularPair G ε (1 / 2) (Asub i h) (Bsub i' h') ∧
    IsSuperregularPair G ε (1 / 2) (Bsub i' h') (Asub i h)
  srCl : ∀ i j, IsSuperregularPair G ε (1 / 2) (Acl i) (Bcl j) ∧
    IsSuperregularPair G ε (1 / 2) (Bcl j) (Acl i)

theorem IsBiSchemeDir.toW {G : Digraph V} {K' L' m : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K' → Finset V} {Asub Bsub : Fin K' → Fin L' → Finset V}
    (hS : IsBiSchemeDir G K' L' m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub) :
    IsBiSchemeDirW G K' L' m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub :=
  ⟨hS.part, hS.oriented, hS.bip, hS.srSub, hS.srCl⟩

theorem exists_adj_of_incidences_pos {D : Digraph V} {X Y : Finset V}
    (h : 0 < incidences D X Y) : ∃ x ∈ X, ∃ y ∈ Y, D.Adj x y := by
  by_contra hc
  push_neg at hc
  apply h.ne'
  unfold incidences
  refine sum_eq_zero fun y hy => ?_
  unfold inNeighbours
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun x hx => hc x hx y hy

/-- Two sets of more than `ε |A|`, `ε |B|` vertices of an `ε`-superregular pair `(A, B)` of
density `1/2` (`ε < 1/4`) are joined by an arc. -/
theorem exists_arc_of_superregular {D : Digraph V} {A B X Y : Finset V} {ε : ℝ}
    (h : IsSuperregularPair D ε (1 / 2) A B) (hε0 : 0 ≤ ε) (hε : ε < 1 / 4) (hX : X ⊆ A)
    (hY : Y ⊆ B) (hXc : (#A : ℝ) * ε < #X) (hYc : (#B : ℝ) * ε < #Y) :
    ∃ x ∈ X, ∃ y ∈ Y, D.Adj x y := by
  obtain ⟨-, -, hR⟩ := IsSuperregularPair.physical_lower_bounds D A B _ _ h
  have h1 := hR X hX Y hY hXc.le hYc.le
  apply exists_adj_of_incidences_pos
  have hX0 : (0 : ℝ) < #X := lt_of_le_of_lt (by positivity) hXc
  have hY0 : (0 : ℝ) < #Y := lt_of_le_of_lt (by positivity) hYc
  have : (0 : ℝ) < (1 / 2 - 2 * ε) * #X * #Y := mul_pos (mul_pos (by linarith) hX0) hY0
  exact_mod_cast this.trans_le h1

/-- **Lemma 4.4.3** (starred form). -/
theorem lemma_4_4_3 {G : Digraph V} {m : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin L → Finset V}
    (hSch : IsBiSchemeDirW G K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub)
    {h : Fin L} {s len : ℕ} (hlen : 1 ≤ len) (hlenK : len < K)
    {i₁ i₂ i₃ i₄ : Fin K} {J : Finset (List V)} {R : V → V → Prop}
    (hJ : IsBES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ Acl Bcl i₁ i₂ i₃ i₄ ε₀ J)
    (hJP : IsPathSys R J)
    (hstyle : ∀ p ∈ J, ∀ v ∈ p, v ∈ A₀ ∪ B₀ ∪ Asub i₁ h ∪ Asub i₂ h ∪ Bsub i₃ h ∪ Bsub i₄ h)
    (hint : ∀ i ∈ [i₁, i₂, i₃, i₄], ∃ t, 1 ≤ t ∧ t < len ∧ i = cyc K (s + t))
    {Lab : List (JSkel V)} (hLab : IsJLabel (clusterUnion Acl) (clusterUnion Bcl) J Lab)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6)
    (hN1 : (2 * len + 8 : ℝ) * (4 * ε₀ * Fintype.card V + 1) < (1 - ε) * m / (5 * L))
    (hN2 : ε * ((m : ℝ) / L) + 2 + 4 * ε₀ * Fintype.card V ≤ (1 / 2 - ε) * ((m : ℝ) / L)) :
    ∃ U S Ps, IsBEPS G.Adj A₀ B₀ Acl Bcl Asub Bsub ε₀ h s len (m / L) J Lab U S Ps := by
  have hP := hSch.part
  have hL : 0 < L := Fin.pos h
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  obtain ⟨Mc, hMcdef⟩ : ∃ Mc, Mc = m / L := ⟨_, rfl⟩
  rw [← hMcdef]
  have hMc : (Mc : ℝ) = (m : ℝ) / L := by rw [hMcdef]; exact Nat.cast_div hP.dvd hLR
  have hM0 : (0 : ℝ) ≤ Mc := Nat.cast_nonneg _
  have hcardA : ∀ t, #(clP Asub Bsub h s (true, t)) = Mc := fun t => by
    rw [clP_true, hP.cardA, hMcdef]
  have hcardB : ∀ t, #(clP Asub Bsub h s (false, t)) = Mc := fun t => by
    rw [clP_false, hP.cardB, hMcdef]
  -- the fictive pairs
  obtain ⟨E, hEdef⟩ : ∃ E, E = jstar Lab := ⟨_, rfl⟩
  have hEmem : ∀ e ∈ E, e.1 ∈ clusterUnion Acl ∧ e.2 ∈ clusterUnion Bcl ∧
      (∃ w, psAdj J e.1 w) ∧ ∃ w, psAdj J e.2 w := fun e he =>
    hLab.jstar_mem (hEdef ▸ he)
  have hinJ : ∀ v w, psAdj J v w → ∃ p ∈ J, v ∈ p := by
    rintro v w ⟨p, hp, h1 | h1⟩
    · exact ⟨p, hp, h1.subset (by simp)⟩
    · exact ⟨p, hp, h1.subset (by simp)⟩
  have hloc : ∀ v, (∃ p ∈ J, v ∈ p) → v ∈ A₀ ∪ B₀ ∨
      ∃ t, 1 ≤ t ∧ t < len ∧ (v ∈ clP Asub Bsub h s (true, t) ∨
        v ∈ clP Asub Bsub h s (false, t)) := by
    rintro v ⟨p, hp, hv⟩
    have hs := hstyle p hp v hv
    rw [mem_union, mem_union, mem_union, mem_union] at hs
    rcases hs with ((((h0 | h1) | h2) | h3) | h4)
    · exact Or.inl h0
    · obtain ⟨t, ht1, ht2, hi⟩ := hint i₁ (by simp)
      exact Or.inr ⟨t, ht1, ht2, Or.inl (by rw [clP_true, ← hi]; exact h1)⟩
    · obtain ⟨t, ht1, ht2, hi⟩ := hint i₂ (by simp)
      exact Or.inr ⟨t, ht1, ht2, Or.inl (by rw [clP_true, ← hi]; exact h2)⟩
    · obtain ⟨t, ht1, ht2, hi⟩ := hint i₃ (by simp)
      exact Or.inr ⟨t, ht1, ht2, Or.inr (by rw [clP_false, ← hi]; exact h3)⟩
    · obtain ⟨t, ht1, ht2, hi⟩ := hint i₄ (by simp)
      exact Or.inr ⟨t, ht1, ht2, Or.inr (by rw [clP_false, ← hi]; exact h4)⟩
  have hclA : ∀ t, clP Asub Bsub h s (true, t) ⊆ clusterUnion Acl := fun t v hv => by
    rw [clP_true] at hv; exact mem_clusterUnion.2 ⟨_, hP.subA _ _ hv⟩
  have hclB : ∀ t, clP Asub Bsub h s (false, t) ⊆ clusterUnion Bcl := fun t v hv => by
    rw [clP_false] at hv; exact mem_clusterUnion.2 ⟨_, hP.subB _ _ hv⟩
  have hdAB := disjoint_clusterUnion_AB hP
  have hxloc : ∀ e ∈ E, ∃ t, 1 ≤ t ∧ t < len ∧ e.1 ∈ clP Asub Bsub h s (true, t) := by
    intro e he
    obtain ⟨hA, -, ⟨w, hw⟩, -⟩ := hEmem e he
    rcases hloc e.1 (hinJ _ _ hw) with h0 | ⟨t, ht1, ht2, h1 | h1⟩
    · exact absurd h0 (not_mem_exc_of_A hP hA)
    · exact ⟨t, ht1, ht2, h1⟩
    · exact absurd (hclB t h1) (disjoint_left.1 hdAB hA)
  have hyloc : ∀ e ∈ E, ∃ t, 1 ≤ t ∧ t < len ∧ e.2 ∈ clP Asub Bsub h s (false, t) := by
    intro e he
    obtain ⟨-, hB, -, ⟨w, hw⟩⟩ := hEmem e he
    rcases hloc e.2 (hinJ _ _ hw) with h0 | ⟨t, ht1, ht2, h1 | h1⟩
    · exact absurd h0 (not_mem_exc_of_B hP hB)
    · exact absurd (hclA t h1) (disjoint_right.1 hdAB hB)
    · exact ⟨t, ht1, ht2, h1⟩
  obtain ⟨tx, htx⟩ : ∃ tx : V × V → ℕ, ∀ e ∈ E,
      1 ≤ tx e ∧ tx e < len ∧ e.1 ∈ clP Asub Bsub h s (true, tx e) := by
    refine ⟨fun e => if hh : ∃ t, 1 ≤ t ∧ t < len ∧ e.1 ∈ clP Asub Bsub h s (true, t)
      then hh.choose else 0, fun e he => ?_⟩
    have hh := hxloc e he
    simp only [dif_pos hh]
    exact hh.choose_spec
  obtain ⟨ty, hty⟩ : ∃ ty : V × V → ℕ, ∀ e ∈ E,
      1 ≤ ty e ∧ ty e < len ∧ e.2 ∈ clP Asub Bsub h s (false, ty e) := by
    refine ⟨fun e => if hh : ∃ t, 1 ≤ t ∧ t < len ∧ e.2 ∈ clP Asub Bsub h s (false, t)
      then hh.choose else 0, fun e he => ?_⟩
    have hh := hyloc e he
    simp only [dif_pos hh]
    exact hh.choose_spec
  -- size of `E`
  have hEsize : (2 * E.length : ℝ) ≤ 4 * ε₀ * Fintype.card V := by
    have h1 := hLab.length_jstar_le
    have h2 := card_psAdj_verts_le hJP
    have h3 := hJ.small
    rw [← hEdef] at h1
    have : (E.length : ℝ) ≤ 2 * #(orientPairs (psGraph J) univ) := by
      exact_mod_cast h1.trans h2
    linarith
  -- the greedy threshold
  obtain ⟨Th, hThdef⟩ : ∃ Th, Th = (2 * len + 8) * (2 * E.length + 1) := ⟨_, rfl⟩
  have hThR : (Th : ℝ) < (1 - ε) * m / (5 * L) := by
    have : (Th : ℝ) ≤ (2 * len + 8) * (4 * ε₀ * Fintype.card V + 1) := by
      rw [hThdef]; push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hfifth : (1 - ε) * m / (5 * L) = (1 - ε) * Mc / 5 := by
    rw [hMc]; field_simp
  -- the arc threshold `Ar = ⌊ε m/L⌋`: sets of more than `Ar` vertices are `ε`-large
  obtain ⟨Ar, hArdef⟩ : ∃ Ar : ℕ, Ar = ⌊ε * (Mc : ℝ)⌋₊ := ⟨_, rfl⟩
  have hεMc : (0 : ℝ) ≤ ε * Mc := mul_nonneg hε0 hM0
  have hArle : (Ar : ℝ) ≤ ε * Mc := by rw [hArdef]; exact Nat.floor_le hεMc
  have hArlt : ε * (Mc : ℝ) < (Ar : ℝ) + 1 := by rw [hArdef]; exact Nat.lt_floor_add_one _
  have hfifth2 : (1 - ε) * (Mc : ℝ) / 5 + ε * Mc ≤ (1 / 2 - ε) * Mc := by
    have : (0 : ℝ) ≤ (3 / 10 - 9 * ε / 5) * Mc := mul_nonneg (by linarith) hM0
    linarith
  have hThMc : (Th : ℝ) + Ar < (1 / 2 - ε) * Mc := by linarith
  have hThMc' : (Th : ℝ) + Ar < Mc := by
    have : (0 : ℝ) ≤ (1 / 2 + ε) * Mc := mul_nonneg (by linarith) hM0
    linarith
  set AS := (univ : Finset (Fin K)).biUnion fun i => Asub i h with hAS
  set BS := (univ : Finset (Fin K)).biUnion fun i => Bsub i h with hBS
  have hASu : AS ⊆ clusterUnion Acl := fun v hv => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hv; exact mem_clusterUnion.2 ⟨i, hP.subA _ _ hi⟩
  have hBSu : BS ⊆ clusterUnion Bcl := fun v hv => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hv; exact mem_clusterUnion.2 ⟨i, hP.subB _ _ hi⟩
  have hlarge : ∀ X : Finset V, Ar < #X → (Mc : ℝ) * ε < #X := by
    intro X hX
    have : ((Ar + 1 : ℕ) : ℝ) ≤ #X := by exact_mod_cast hX
    push_cast at this
    linarith
  have hG : GHyp G.Adj (clP Asub Bsub h s) AS BS len Th Ar := by
    refine ⟨fun t _ v hv => ?_, fun t _ v hv => ?_, hdAB.mono hASu hBSu, fun t _ => ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [clP_true] at hv; exact mem_biUnion.2 ⟨_, mem_univ _, hv⟩
    · rw [clP_false] at hv; exact mem_biUnion.2 ⟨_, mem_univ _, hv⟩
    · rw [hcardA]; exact_mod_cast hThMc'
    · intro a ha t _
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 ha
      obtain ⟨hOut, -, -⟩ := IsSuperregularPair.physical_lower_bounds G _ _ _ _
        (hSch.srSub i (cyc K (s + t)) h h).1
      have h1 := hOut a hi
      rw [hP.cardB, ← hMcdef] at h1
      rw [clP_false]
      exact_mod_cast hThMc.trans_le h1
    · intro b hb t _
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 hb
      obtain ⟨hOut, -, -⟩ := IsSuperregularPair.physical_lower_bounds G _ _ _ _
        (hSch.srSub (cyc K (s + t)) i h h).2
      have h1 := hOut b hi
      rw [hP.cardA, ← hMcdef] at h1
      rw [clP_true]
      exact_mod_cast hThMc.trans_le h1
    · intro a ha t _
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 ha
      obtain ⟨-, hIn, -⟩ := IsSuperregularPair.physical_lower_bounds G _ _ _ _
        (hSch.srSub i (cyc K (s + t)) h h).2
      have h1 := hIn a hi
      rw [hP.cardB, ← hMcdef] at h1
      unfold inNeighbours at h1
      rw [clP_false]
      exact_mod_cast hThMc.trans_le h1
    · intro t _ t' _ X hX Y hY hXc hYc
      rw [clP_false] at hX
      rw [clP_true] at hY
      refine exists_arc_of_superregular (hSch.srSub (cyc K (s + t')) (cyc K (s + t)) h h).2
        hε0 (by linarith) hX hY ?_ ?_
      · rw [hP.cardB, ← hMcdef]; exact hlarge X hXc
      · rw [hP.cardA, ← hMcdef]; exact hlarge Y hYc
    · intro t _ t' _ X hX Y hY hXc hYc
      rw [clP_true] at hX
      rw [clP_false] at hY
      refine exists_arc_of_superregular (hSch.srSub (cyc K (s + t)) (cyc K (s + t')) h h).1
        hε0 (by linarith) hX hY ?_ ?_
      · rw [hP.cardA, ← hMcdef]; exact hlarge X hXc
      · rw [hP.cardB, ← hMcdef]; exact hlarge Y hYc
  -- the path system `Q`
  have h1E : (E.map Prod.fst).Nodup := hEdef ▸ jstar_fst_nodup hLab.nodup
  have h2E : (E.map Prod.snd).Nodup := by
    rw [hEdef]
    exact (jstar_nodup hLab.nodup).map_on fun x hx y hy hxy =>
      jstar_inj hLab.nodup x hx y hy (Or.inr hxy)
  have h12E : ∀ e ∈ E, ∀ e' ∈ E, e.1 ≠ e'.2 := fun e he e' he' heq =>
    disjoint_left.1 hdAB (hEmem e he).1 (heq ▸ (hEmem e' he').2.1)
  obtain ⟨U, S, Xs, hS1, hSU, hST, hSC, hQ1, hQX, hQnd⟩ := exists_Q hG hlen tx ty E
    (fun e he => ⟨(htx e he).2.2, (hty e he).2.2, (htx e he).1, (htx e he).2.1, (hty e he).1,
      (hty e he).2.1⟩) h1E h2E h12E (by rw [hThdef])
  obtain ⟨T1, hT1def⟩ : ∃ T1, T1 = T1of len tx ty E := ⟨_, rfl⟩
  rw [← hT1def] at hQ1 hQX
  have hT0int : ∀ t ∈ T0of tx ty E, 1 ≤ t ∧ t < len := by
    intro t ht
    simp only [T0of, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨e, he, rfl | rfl⟩ := ht
    · exact ⟨(htx e he).1, (htx e he).2.1⟩
    · exact ⟨(hty e he).1, (hty e he).2.1⟩
  have hT1int : ∀ t ∈ T1, 1 ≤ t ∧ t < len := by
    intro t ht
    rw [hT1def, T1of, List.mem_append, List.mem_filter] at ht
    rcases ht with ht | ⟨ht, -⟩
    · exact hT0int t ht
    · exact mem_intP.1 ht
  have hcov : ∀ t, 1 ≤ t → t < len → t ∈ T1 := by
    intro t h1 h2
    rw [hT1def, T1of, List.mem_append, List.mem_filter]
    by_cases ht : t ∈ T0of tx ty E
    · exact Or.inl ht
    · exact Or.inr ⟨mem_intP.2 ⟨h1, h2⟩, by simpa using ht⟩
  have hQF : List.Forall₂ (fun v p => v ∈ clP Asub Bsub h s p) ((U ++ segL S) :: Xs).flatten
      (QP len T1).flatten := by
    refine List.rel_flatten ?_
    rw [QP]
    refine List.Forall₂.cons hQ1 ?_
    rw [List.forall₂_map_right_iff]
    exact hQX.imp fun _ _ h => h.1
  have hvalid : ∀ p ∈ (QP len T1).flatten, ValidP len p := by
    intro p hp
    rw [List.mem_flatten] at hp
    obtain ⟨ps, hps, hp⟩ := hp
    rw [QP, List.mem_cons, List.mem_map] at hps
    rcases hps with rfl | ⟨T, hT, rfl⟩
    · exact valid_of_mem_skP hlen hT1int hp
    · exact valid_of_mem_skP hlen (mem_XT hT) hp
  have hcount : ∀ c, ValidP len c →
      #((clP Asub Bsub h s c).filter fun v => v ∈ ((U ++ segL S) :: Xs).flatten) =
        NQ len T1 := by
    intro c hc
    rw [card_filter_mem_eq_count hQnd hQF fun p hp hpc => clP_disjoint hP hlenK (hvalid p hp)
      hc hpc]
    exact count_QP hlen hT1int hcov hc
  have hNQle : NQ len T1 ≤ 1 + 2 * E.length := by
    have := NQ_le (len := len) (T0of tx ty E) ((intP len).filter fun t => t ∉ T0of tx ty E)
      ((nodup_intP len).filter _)
    have hl : (T0of tx ty E).length = 2 * E.length := length_flatMap_two _ _ E
    rw [hT1def]
    exact this.trans (by rw [hl])
  have hNQR : (NQ len T1 : ℝ) ≤ 4 * ε₀ * Fintype.card V + 1 := by
    have : (NQ len T1 : ℝ) ≤ 1 + 2 * E.length := by exact_mod_cast hNQle
    linarith
  rw [← hMc] at hN2
  have hNQMc : NQ len T1 ≤ Mc := by
    have : (0 : ℝ) ≤ ε * Mc := mul_nonneg hε0 hM0
    have : (NQ len T1 : ℝ) ≤ Mc := by nlinarith
    exact_mod_cast this
  -- residual subclusters
  obtain ⟨Ar, hAr⟩ : ∃ Ar : ℕ → Finset V, ∀ j, Ar j =
      (clP Asub Bsub h s (true, j)).filter fun v => v ∉ ((U ++ segL S) :: Xs).flatten :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Br, hBr⟩ : ∃ Br : ℕ → Finset V, ∀ j, Br j =
      (clP Asub Bsub h s (false, j)).filter fun v => v ∉ ((U ++ segL S) :: Xs).flatten :=
    ⟨_, fun _ => rfl⟩
  have hArsub : ∀ j, Ar j ⊆ clP Asub Bsub h s (true, j) := fun j => by
    rw [hAr]; exact filter_subset _ _
  have hBrsub : ∀ j, Br j ⊆ clP Asub Bsub h s (false, j) := fun j => by
    rw [hBr]; exact filter_subset _ _
  have hcardAr : ∀ j ≤ len, #(Ar j) = Mc - NQ len T1 := by
    intro j hj
    have h1 := card_filter_add_card_filter_not (s := clP Asub Bsub h s (true, j))
      (fun v => v ∈ ((U ++ segL S) :: Xs).flatten)
    rw [hcount _ ⟨hj, by simp⟩, hcardA] at h1
    rw [hAr]
    omega
  have hcardBr : ∀ j < len, #(Br j) = Mc - NQ len T1 := by
    intro j hj
    have h1 := card_filter_add_card_filter_not (s := clP Asub Bsub h s (false, j))
      (fun v => v ∈ ((U ++ segL S) :: Xs).flatten)
    rw [hcount _ ⟨hj.le, fun _ => hj⟩, hcardB] at h1
    rw [hBr]
    omega
  -- matchings
  obtain ⟨r, hrdef⟩ : ∃ r, r = ⌊ε * Mc⌋₊ + 1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by omega
  have hr1 : (Mc : ℝ) * ε ≤ r := by
    rw [hrdef, mul_comm]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hr2 : (r : ℝ) + NQ len T1 ≤ (1 / 2 - ε) * Mc := by
    have : (r : ℝ) ≤ ε * Mc + 1 := by
      rw [hrdef]; push_cast
      have := Nat.floor_le (a := ε * (Mc : ℝ)) (mul_nonneg hε0 hM0)
      linarith
    linarith
  have hφex : ∀ j, ∃ φ : V → V, j < len → (∀ a ∈ Ar j, φ a ∈ Br j ∧ G.Adj a (φ a)) ∧
      Set.InjOn φ (Ar j) ∧ ∀ b ∈ Br j, ∃ a ∈ Ar j, φ a = b := by
    intro j
    by_cases hj : j < len
    swap
    · exact ⟨id, fun h => absurd h hj⟩
    have hpair := (hSch.srSub (cyc K (s + j)) (cyc K (s + j)) h h).1
    rw [← clP_true Asub Bsub h s j, ← clP_false Asub Bsub h s j] at hpair
    obtain ⟨φ0, hφ0⟩ := exists_residual_matching (N := NQ len T1) (r := r) G hpair (hArsub j) (hBrsub j)
      (by rw [hcardAr j hj.le, hcardBr j hj]) (by rw [hcardAr j hj.le, hcardA]; omega)
      (by rw [hcardBr j hj, hcardB]; omega) (by linarith) hr0
      (by rw [hcardA]; exact hr1) (by rw [hcardB]; exact hr1)
      (by rw [hcardA]; exact hr2) (by rw [hcardB]; exact hr2)
    exact ⟨φ0, fun _ => hφ0⟩
  have hψex : ∀ j, ∃ ψ : V → V, j < len → (∀ b ∈ Br j, ψ b ∈ Ar (j + 1) ∧ G.Adj b (ψ b)) ∧
      Set.InjOn ψ (Br j) ∧ ∀ a ∈ Ar (j + 1), ∃ b ∈ Br j, ψ b = a := by
    intro j
    by_cases hj : j < len
    swap
    · exact ⟨id, fun h => absurd h hj⟩
    have hpair := (hSch.srSub (cyc K (s + (j + 1))) (cyc K (s + j)) h h).2
    rw [← clP_true Asub Bsub h s (j + 1), ← clP_false Asub Bsub h s j] at hpair
    obtain ⟨φ0, hφ0⟩ := exists_residual_matching (N := NQ len T1) (r := r) G hpair (hBrsub j) (hArsub (j + 1))
      (by rw [hcardAr (j + 1) hj, hcardBr j hj]) (by rw [hcardBr j hj, hcardB]; omega)
      (by rw [hcardAr (j + 1) hj, hcardA]; omega) (by linarith) hr0
      (by rw [hcardB]; exact hr1) (by rw [hcardA]; exact hr1)
      (by rw [hcardB]; exact hr2) (by rw [hcardA]; exact hr2)
    exact ⟨φ0, fun _ => hφ0⟩
  choose φ hφ using hφex
  choose ψ hψ using hψex
  have hφ1 := fun j hj => (hφ j hj).1
  have hφ2 := fun j hj => (hφ j hj).2.1
  have hφ3 := fun j hj => (hφ j hj).2.2
  have hψ1 := fun j hj => (hψ j hj).1
  have hψ2 := fun j hj => (hψ j hj).2.1
  have hψ3 := fun j hj => (hψ j hj).2.2
  obtain ⟨Rw, hRlen, hRnd, hRp, hRmem⟩ := exists_rows (G := G.Adj) (Ar := Ar) (Br := Br)
    (φ := φ) (ψ := ψ) hlen hφ1 hφ2 hφ3 hψ1 hψ2 hψ3
    (fun j hj j' hj' hne => (clP_disjoint (h := h) (s := s) hP hlenK ⟨hj, by simp⟩
      ⟨hj', by simp⟩ (by simp [hne])).mono (hArsub j) (hArsub j'))
    (fun j hj j' hj' hne => (clP_disjoint (h := h) (s := s) hP hlenK ⟨hj.le, fun _ => hj⟩
      ⟨hj'.le, fun _ => hj'⟩ (by simp [hne])).mono (hBrsub j) (hBrsub j'))
    (fun j hj j' hj' => (clP_disjoint (h := h) (s := s) hP hlenK ⟨hj, by simp⟩
      ⟨hj'.le, fun _ => hj'⟩ (by simp)).mono (hArsub j) (hBrsub j'))
  -- the final family
  have hAllflat : ((U ++ segL S) :: (Xs ++ Rw)).flatten =
      ((U ++ segL S) :: Xs).flatten ++ Rw.flatten := by
    simp [List.flatten_append]
  have hRnot : ∀ v ∈ Rw.flatten, v ∉ ((U ++ segL S) :: Xs).flatten := by
    intro v hv
    rcases (hRmem v).1 hv with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
    · rw [hAr] at hj; exact (mem_filter.1 hj).2
    · rw [hBr] at hj; exact (mem_filter.1 hj).2
  have hAllnd : ((U ++ segL S) :: (Xs ++ Rw)).flatten.Nodup := by
    rw [hAllflat, List.nodup_append]
    refine ⟨hQnd, hRnd, fun a ha b hb hab => ?_⟩
    subst hab
    exact hRnot a hb ha
  have hXlen : ∀ p ∈ Xs, 3 ≤ p.length ∧ p.IsChain G.Adj := by
    intro p hp
    obtain ⟨T, -, hT⟩ := forall₂_mem_left hQX p hp
    refine ⟨?_, hT.2⟩
    rw [hT.1.length_eq, length_skP]; omega
  have hP1len : 3 ≤ (U ++ segL S).length := by rw [hQ1.length_eq, length_skP]; omega
  have hFS : ∀ t ∈ S, (t.x, t.y) ∈ (jstar Lab).toFinset := by
    intro t ht
    rw [List.mem_toFinset, ← hEdef, ← hS1]
    exact List.mem_map.2 ⟨t, ht, rfl⟩
  obtain ⟨hsys, hcard, hAllnd'⟩ := pathSys_of_flatten
    (R := fun u v => G.Adj u v ∨ (u, v) ∈ (jstar Lab).toFinset) hAllnd (by
      intro p hp
      rw [List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · exact ⟨by omega, isChain_U_segL hSU hFS hST hSC⟩
      · exact ⟨by have := (hXlen p hp).1; omega, (hXlen p hp).2.imp fun _ _ h => Or.inl h⟩
      · exact ⟨(hRp p hp).2.1, (hRp p hp).1.imp fun _ _ h => Or.inl h⟩)
  have hinsert : insert (U ++ segL S) (Xs ++ Rw).toFinset =
      ((U ++ segL S) :: (Xs ++ Rw)).toFinset := by
    rw [List.toFinset_cons]
  have hXslen : Xs.length = (XT len T1).length := hQX.length_eq
  have hQPlen := length_QP len T1
  rw [QP, List.length_cons, List.length_map] at hQPlen
  have hQmem : ∀ v ∈ ((U ++ segL S) :: Xs).flatten, ∃ p, ValidP len p ∧
      v ∈ clP Asub Bsub h s p := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := forall₂_mem_left hQF v hv
    exact ⟨p, hvalid p hp, hvp⟩
  refine ⟨U, S, (Xs ++ Rw).toFinset, ⟨⟨i₁, i₂, i₃, i₄, hJ⟩, hLab, hS1.trans hEdef, ?_, ?_, hSU,
    hST, hSC, ?_, ?_⟩⟩
  · -- `P*₁` is not among the other paths
    rw [List.mem_toFinset]
    exact (List.nodup_cons.1 hAllnd').1
  · rw [hinsert]
    refine ⟨?_, hsys, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- number of paths
      rw [hcard, List.length_cons, List.length_append, hRlen, hcardAr 0 (Nat.zero_le _),
        hXslen]
      omega
    · -- heads
      intro p hp a ha
      rw [List.mem_toFinset, List.mem_cons, List.mem_append] at hp
      have h0 : Asub (cyc K s) h = clP Asub Bsub h s (true, 0) := (clP_true Asub Bsub h s 0).symm
      rw [h0]
      rcases hp with rfl | hp | hp
      · exact forall₂_head hQ1 a ha _ (skP_head len T1)
      · obtain ⟨T, -, hT⟩ := forall₂_mem_left hQX p hp
        exact forall₂_head hT.1 a ha _ (skP_head len T)
      · exact hArsub 0 ((hRp p hp).2.2.1 a ha)
    · -- ends
      intro p hp b hb
      rw [List.mem_toFinset, List.mem_cons, List.mem_append] at hp
      rw [← clP_true Asub Bsub h s len]
      rcases hp with rfl | hp | hp
      · exact forall₂_getLast hQ1 b hb _ (skP_getLast len T1)
      · obtain ⟨T, -, hT⟩ := forall₂_mem_left hQX p hp
        exact forall₂_getLast hT.1 b hb _ (skP_getLast len T)
      · exact hArsub len ((hRp p hp).2.2.2 b hb)
    · -- fictive pairs lie on `P*₁`
      intro e he
      rw [List.mem_toFinset, ← hEdef, ← hS1, List.mem_map] at he
      obtain ⟨t, ht, rfl⟩ := he
      exact ⟨U ++ segL S, by rw [List.mem_toFinset]; exact List.mem_cons_self,
        (infix_segL ht).trans (List.suffix_append U (segL S)).isInfix⟩
    · -- the fictive pairs form a matching
      intro e he e' he' hne
      rw [List.mem_toFinset] at he he'
      have hA := (hEmem e (hEdef ▸ he)).1
      have hB := (hEmem e (hEdef ▸ he)).2.1
      have hA' := (hEmem e' (hEdef ▸ he')).1
      have hB' := (hEmem e' (hEdef ▸ he')).2.1
      refine ⟨fun h => hne (jstar_inj hLab.nodup e he e' he' (Or.inl h)), fun h => ?_,
        fun h => ?_, fun h => hne (jstar_inj hLab.nodup e he e' he' (Or.inr h))⟩
      · exact disjoint_left.1 hdAB hA (h ▸ hB')
      · exact disjoint_left.1 hdAB hA' (h ▸ hB)
    · -- the fictive pairs avoid the end clusters
      intro e he
      rw [List.mem_toFinset, ← hEdef] at he
      obtain ⟨htx1, htx2, hx⟩ := htx e he
      have hB := (hEmem e he).2.1
      have hAe : ∀ t, t ≤ len → t ≠ tx e → e.1 ∉ Acl (cyc K (s + t)) := by
        intro t ht hne hmem
        have hx' : e.1 ∈ Acl (cyc K (s + tx e)) := by
          rw [clP_true] at hx; exact hP.subA _ _ hx
        have hc : cyc K (s + tx e) ≠ cyc K (s + t) := fun hc =>
          hne (cyc_inj (by omega) (by omega) hc).symm
        exact disjoint_left.1 (hP.part.disj_A hc) hx' hmem
      have hBA : ∀ i, e.2 ∉ Acl i := fun i hi =>
        disjoint_left.1 hdAB (mem_clusterUnion.2 ⟨i, hi⟩) hB
      refine ⟨?_, ?_⟩
      · rw [mem_union, not_or]
        exact ⟨hAe 0 (Nat.zero_le _) (by omega), hAe len le_rfl (by omega)⟩
      · rw [mem_union, not_or]
        exact ⟨hBA _, hBA _⟩
    · -- vertex set
      intro v
      have hiv : ∀ c, ValidP len c → v ∈ clP Asub Bsub h s c →
          v ∈ intervalVerts Asub Bsub h s len := by
        rintro ⟨b, t⟩ ⟨ht1, ht2⟩ hvc
        simp only [intervalVerts, mem_union, mem_biUnion, mem_range]
        cases b
        · rw [clP_false] at hvc
          exact Or.inr ⟨t, ht2 rfl, hvc⟩
        · rw [clP_true] at hvc
          exact Or.inl ⟨t, Nat.lt_succ_of_le ht1, hvc⟩
      constructor
      · rintro ⟨p, hp, hv⟩
        rw [List.mem_toFinset] at hp
        have hv' : v ∈ ((U ++ segL S) :: (Xs ++ Rw)).flatten := List.mem_flatten.2 ⟨p, hp, hv⟩
        rw [hAllflat, List.mem_append] at hv'
        rcases hv' with hv' | hv'
        · obtain ⟨c, hc, hvc⟩ := hQmem v hv'
          exact hiv c hc hvc
        · rcases (hRmem v).1 hv' with ⟨j, hj, hvj⟩ | ⟨j, hj, hvj⟩
          · exact hiv (true, j) ⟨hj, by simp⟩ (hArsub j hvj)
          · exact hiv (false, j) ⟨hj.le, fun _ => hj⟩ (hBrsub j hvj)
      · intro hv
        have hfin : v ∈ ((U ++ segL S) :: Xs).flatten ∨ v ∈ Rw.flatten →
            ∃ p ∈ ((U ++ segL S) :: (Xs ++ Rw)).toFinset, v ∈ p := by
          intro hor
          have : v ∈ ((U ++ segL S) :: (Xs ++ Rw)).flatten := by
            rw [hAllflat, List.mem_append]; exact hor
          obtain ⟨p, hp, hvp⟩ := List.mem_flatten.1 this
          exact ⟨p, List.mem_toFinset.2 hp, hvp⟩
        refine hfin ?_
        by_cases hq : v ∈ ((U ++ segL S) :: Xs).flatten
        · exact Or.inl hq
        refine Or.inr ((hRmem v).2 ?_)
        simp only [intervalVerts, mem_union, mem_biUnion, mem_range] at hv
        rcases hv with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
        · refine Or.inl ⟨t, by omega, ?_⟩
          rw [hAr, mem_filter, clP_true]
          exact ⟨hvt, hq⟩
        · refine Or.inr ⟨t, ht, ?_⟩
          rw [hBr, mem_filter, clP_false]
          exact ⟨hvt, hq⟩
  · -- the other paths are chains of `G`
    intro p hp
    rw [List.mem_toFinset, List.mem_append] at hp
    rcases hp with hp | hp
    · exact (hXlen p hp).2
    · exact (hRp p hp).1
  · -- `J` avoids the end subclusters
    intro p hp v hv
    have hAe : ∀ t, t ≤ len → (t = 0 ∨ t = len) → v ∉ Asub (cyc K (s + t)) h := by
      intro t ht ht0 hvA
      rcases hloc v ⟨p, hp, hv⟩ with h0 | ⟨t', ht1, ht2, h1 | h1⟩
      · exact not_mem_exc_of_A hP (mem_clusterUnion.2 ⟨_, hP.subA _ _ hvA⟩) h0
      · rw [clP_true] at h1
        have hc : cyc K (s + t') ≠ cyc K (s + t) := fun hc => by
          have := cyc_inj (by omega) (by omega) hc; omega
        exact disjoint_left.1 (hP.part.disj_A hc) (hP.subA _ _ h1) (hP.subA _ _ hvA)
      · rw [clP_false] at h1
        exact disjoint_left.1 (hP.part.disj_AB _ _) (hP.subA _ _ hvA) (hP.subB _ _ h1)
    exact ⟨hAe 0 (Nat.zero_le _) (Or.inl rfl), hAe len le_rfl (Or.inr rfl)⟩

end CKLOT
