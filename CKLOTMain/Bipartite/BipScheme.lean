/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipStarBES
public import CKLOTTwoCliques.RobustDecomp.BalancedSuperregular

/-!
# §4.4.2–4.4.4 and §4.7: definitions (bi-schemes, special path systems, balanced exceptional
path systems and factors) and Proposition 4.4.2

* `IsKLMPartition`: a `(K, L, m, ε₀)`-partition `(P, P')` (clusters `Acl i`, `Bcl i` split into
  `L` subclusters `Asub i h`, `Bsub i h` of size `m/L`).
* `cyc K t`: the cluster index `t mod K` (the cycle `C = A₁B₁ … A_KB_K` on the clusters);
  `intervalVerts … h s len`: the style-`h` vertices of the interval `A_s B_s … B_{s+len-1} A_{s+len}`.
  The canonical interval partition into `f` intervals uses `s = j·(K/f)`, `len = K/f` (`j < f`).
* `IsBiSchemeDir` ((BSch1)–(BSch4), Section 4.4.4) and `IsBiScheme` ((BSch1)–(BSch3'), §4.7).
* `IsSPS` ((SPS1)–(SPS3)) and `IsSF` (special factor).
* `IsBEPS` ((BEPS1)–(BEPS4)) in the *starred* form used by the memoir's proofs: the data are the
  balanced exceptional system `J` with a labelling `L` of `J*`, the directed path
  `P*₁,dir = U ++ segL S` (consistent with `J*`) and the other paths `Ps`; `BEPS*_dir` is then a
  special path system with fictive edges `J*_dir` (`IsBEPS.sps`). The undirected `P₁` is
  `P*₁,dir − J*_dir + J` (Proposition 4.4.1 (i), `prop_4_4_1_i`).
* `IsBF`: balanced exceptional factor.
* `prop_4_4_2`: a Hamilton cycle `C = P*₁ ++ Rest` of `G + J*` containing `P*₁` gives the Hamilton
  cycle `C − BEPS* + BEPS` of `G ∪ J`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A `(K, L, m, ε₀)`-partition: a `(K, m, ε₀)`-partition whose clusters are split into `L`
subclusters of size `m / L`. -/
structure IsKLMPartition (K L m : ℕ) (ε₀ : ℝ) (A₀ B₀ : Finset V) (Acl Bcl : Fin K → Finset V)
    (Asub Bsub : Fin K → Fin L → Finset V) : Prop where
  part : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl
  dvd : L ∣ m
  cardA : ∀ i h, #(Asub i h) = m / L
  cardB : ∀ i h, #(Bsub i h) = m / L
  subA : ∀ i h, Asub i h ⊆ Acl i
  subB : ∀ i h, Bsub i h ⊆ Bcl i
  disjA : ∀ i, Pairwise fun h h' => Disjoint (Asub i h) (Asub i h')
  disjB : ∀ i, Pairwise fun h h' => Disjoint (Bsub i h) (Bsub i h')

open scoped Classical in
/-- A `[K, L, m, ε₀, ε]`-bi-scheme (Section 4.4.4): an oriented bipartite graph on `A ∪ B` with
superregular pairs between all subclusters and all clusters, and large common neighbourhoods. -/
structure IsBiSchemeDir (G : Digraph V) (K L m : ℕ) (ε₀ ε : ℝ) (A₀ B₀ : Finset V)
    (Acl Bcl : Fin K → Finset V) (Asub Bsub : Fin K → Fin L → Finset V) : Prop where
  part : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub
  oriented : ∀ u v, G.Adj u v → ¬ G.Adj v u
  bip : ∀ u v, G.Adj u v → (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Bcl) ∨
    (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Acl)
  srSub : ∀ i i' h h', IsSuperregularPair G ε (1 / 2) (Asub i h) (Bsub i' h') ∧
    IsSuperregularPair G ε (1 / 2) (Bsub i' h') (Asub i h)
  srCl : ∀ i j, IsSuperregularPair G ε (1 / 2) (Acl i) (Bcl j) ∧
    IsSuperregularPair G ε (1 / 2) (Bcl j) (Acl i)
  commonA : ∀ x ∈ clusterUnion Acl, ∀ y ∈ clusterUnion Acl, x ≠ y → ∀ i h,
    (1 - ε) * m / (5 * L) ≤ #((Bsub i h).filter fun z => G.Adj x z ∧ G.Adj z y)
  commonB : ∀ x ∈ clusterUnion Bcl, ∀ y ∈ clusterUnion Bcl, x ≠ y → ∀ i h,
    (1 - ε) * m / (5 * L) ≤ #((Asub i h).filter fun z => G.Adj x z ∧ G.Adj z y)

/-- A `(K, L, m, ε₀, ε)`-bi-scheme (undirected, §4.7): (BSch1)–(BSch3). -/
structure IsBiScheme (G : SimpleGraph V) [DecidableRel G.Adj] (K L m : ℕ) (ε₀ ε : ℝ)
    (A₀ B₀ : Finset V) (Acl Bcl : Fin K → Finset V) (Asub Bsub : Fin K → Fin L → Finset V) :
    Prop where
  part : IsKLMPartition K L m ε₀ A₀ B₀ Acl Bcl Asub Bsub
  bip : ∀ u v, G.Adj u v → (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Bcl) ∨
    (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Acl)
  degA : ∀ v ∈ clusterUnion Bcl, ∀ i h, (1 - ε) * m / L ≤ #((Asub i h).filter (G.Adj v))
  degB : ∀ w ∈ clusterUnion Acl, ∀ i h, (1 - ε) * m / L ≤ #((Bsub i h).filter (G.Adj w))

/-- The cluster index `t mod K`. -/
def cyc (K : ℕ) [NeZero K] (t : ℕ) : Fin K := ⟨t % K, Nat.mod_lt _ (NeZero.pos K)⟩

variable {K L : ℕ} [NeZero K]

/-- The vertices of style `h` of the interval `A_s B_s A_{s+1} … B_{s+len-1} A_{s+len}`. -/
def intervalVerts (Asub Bsub : Fin K → Fin L → Finset V) (h : Fin L) (s len : ℕ) : Finset V :=
  ((range (len + 1)).biUnion fun t => Asub (cyc K (s + t)) h) ∪
    ((range len).biUnion fun t => Bsub (cyc K (s + t)) h)

/-- A special path system of style `h` in the digraph `G` spanning the interval starting at `A_s`
of length `len` ((SPS1)–(SPS3)); `N = m / L` paths, fictive matching `Fict`. -/
structure IsSPS (G : V → V → Prop) (Acl : Fin K → Finset V) (Asub Bsub : Fin K → Fin L → Finset V)
    (h : Fin L) (s len N : ℕ) (P : Finset (List V)) (Fict : Finset (V × V)) : Prop where
  card : #P = N
  sys : IsPathSys (fun u v => G u v ∨ (u, v) ∈ Fict) P
  head : ∀ p ∈ P, ∀ a ∈ p.head?, a ∈ Asub (cyc K s) h
  last : ∀ p ∈ P, ∀ b ∈ p.getLast?, b ∈ Asub (cyc K (s + len)) h
  fict_in : ∀ e ∈ Fict, ∃ p ∈ P, [e.1, e.2] <:+: p
  fict_match : ∀ e ∈ Fict, ∀ e' ∈ Fict, e ≠ e' →
    e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2
  fict_avoid : ∀ e ∈ Fict, e.1 ∉ Acl (cyc K s) ∪ Acl (cyc K (s + len)) ∧
    e.2 ∉ Acl (cyc K s) ∪ Acl (cyc K (s + len))
  verts : ∀ v, (∃ p ∈ P, v ∈ p) ↔ v ∈ intervalVerts Asub Bsub h s len

/-- A special factor with parameters `(L, f)`: special path systems `P j h` of style `h` spanning
the `j`-th interval of the canonical interval partition into `f` intervals. -/
def IsSF (G : V → V → Prop) (Acl : Fin K → Finset V) (Asub Bsub : Fin K → Fin L → Finset V)
    (m f : ℕ) (P : Fin f → Fin L → Finset (List V)) (Fict : Fin f → Fin L → Finset (V × V)) :
    Prop :=
  ∀ (j : Fin f) (h : Fin L),
    IsSPS G Acl Asub Bsub h ((j : ℕ) * (K / f)) (K / f) (m / L) (P j h) (Fict j h)

/-- A balanced exceptional path system of style `h` for the oriented bipartite graph `G`
spanning the interval starting at `A_s` of length `len`, in starred form ((BEPS1)–(BEPS4)): `J`
is a BES (with respect to `P`) labelled by `L`, `P*₁,dir = U ++ segL S` is consistent with `J*`
(non-fictive pairs in `G`), and `BEPS*_dir = {P*₁,dir} ∪ Ps` is a special path system with
fictive edges `J*_dir`; the edges of `J` avoid `A_{s,h}` and `A_{s+len,h}`. -/
structure IsBEPS (G : V → V → Prop) (A₀ B₀ : Finset V) (Acl Bcl : Fin K → Finset V)
    (Asub Bsub : Fin K → Fin L → Finset V) (ε₀ : ℝ) (h : Fin L) (s len N : ℕ)
    (J : Finset (List V)) (Lab : List (JSkel V)) (U : List V) (S : List (Seg V))
    (Ps : Finset (List V)) : Prop where
  bes : ∃ i₁ i₂ i₃ i₄, IsBES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ Acl Bcl i₁ i₂ i₃ i₄ ε₀ J
  label : IsJLabel (clusterUnion Acl) (clusterUnion Bcl) J Lab
  hS : S.map Seg.pair = jstar Lab
  notMem : U ++ segL S ∉ Ps
  sps : IsSPS G Acl Asub Bsub h s len N (insert (U ++ segL S) Ps) (jstar Lab).toFinset
  chainU : (U ++ (S.head?.map Seg.x).toList).IsChain G
  chainS : ∀ t ∈ S, t.tl.IsChain G
  chainB : S.IsChain fun t t' => G t.last t'.x
  others : ∀ p ∈ Ps, p.IsChain G
  avoid : ∀ p ∈ J, ∀ v ∈ p, v ∉ Asub (cyc K s) h ∧ v ∉ Asub (cyc K (s + len)) h

/-- A balanced exceptional factor with parameters `(L, f)`. -/
def IsBF (G : V → V → Prop) (A₀ B₀ : Finset V) (Acl Bcl : Fin K → Finset V)
    (Asub Bsub : Fin K → Fin L → Finset V) (ε₀ : ℝ) (m f : ℕ)
    (J : Fin f → Fin L → Finset (List V)) (Lab : Fin f → Fin L → List (JSkel V))
    (U : Fin f → Fin L → List V) (S : Fin f → Fin L → List (Seg V))
    (Ps : Fin f → Fin L → Finset (List V)) : Prop :=
  ∀ (j : Fin f) (h : Fin L), IsBEPS G A₀ B₀ Acl Bcl Asub Bsub ε₀ h ((j : ℕ) * (K / f)) (K / f)
    (m / L)
    (J j h) (Lab j h) (U j h) (S j h) (Ps j h)

/-- **Proposition 4.4.2.** Let `BEPS` be a balanced exceptional path system for an orientation
`Gd` of `G[A, B]` (`hGd`), with `J ⊆ H`. If `C = P*₁,dir ++ Rest` is a Hamilton cycle on `A ∪ B` of
`G + J*` containing `P*₁,dir` (the remaining pairs of `C` are edges of `G`), then
`C − BEPS* + BEPS` is a Hamilton cycle of `G ∪ J` containing `J`. -/
theorem prop_4_4_2 {G H : SimpleGraph V} {Gd : V → V → Prop} (hGd : ∀ u v, Gd u v → G.Adj u v)
    {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin L → Finset V}
    {ε₀ : ℝ} {h : Fin L} {s len N : ℕ} {J : Finset (List V)} {Lab : List (JSkel V)} {U : List V}
    {S : List (Seg V)} {Ps : Finset (List V)}
    (hpart : IsPart4 (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀)
    (hB : IsBEPS Gd A₀ B₀ Acl Bcl Asub Bsub ε₀ h s len N J Lab U S Ps)
    (hJH : IsPathSys H.Adj J) (Rest : List V) (hC : (U ++ segL S ++ Rest).Nodup)
    (hCV : ∀ v, v ∈ U ++ segL S ++ Rest ↔ v ∈ clusterUnion Acl ∪ clusterUnion Bcl)
    (hRest : ∀ z₁ ∈ (U ++ segL S).head?, ∀ z₂ ∈ (U ++ segL S).getLast?,
      (z₂ :: (Rest ++ [z₁])).IsChain G.Adj) :
    ∃ C' : List V, C'.Nodup ∧ (∀ v, v ∈ C') ∧
      CycChain (fun u v => G.Adj u v ∨ psAdj J u v) C' ∧
      ∀ p ∈ J, p <:+: C' ∨ p.reverse <:+: C' := by
  obtain ⟨i₁, i₂, i₃, i₄, hJ⟩ := hB.bes
  have hAcl : ∀ i, Acl i ⊆ clusterUnion Acl := fun i v hv => mem_biUnion.2 ⟨i, mem_univ _, hv⟩
  have hBcl : ∀ i, Bcl i ⊆ clusterUnion Bcl := fun i v hv => mem_biUnion.2 ⟨i, mem_univ _, hv⟩
  have hQ := isA0B0Sys_of_bes hJH hJ hAcl hBcl
  have hinn := hB.label.mem_innerL_iff hQ hJ.cover
  have hne : U ++ segL S ≠ [] := by
    intro h0
    have := hB.sps.sys.len _ (mem_insert_self _ _)
    rw [h0] at this
    simp at this
  obtain ⟨C', hp, hch, hJin⟩ := prop_4_4_1_cycle hB.label (R := G.Adj) U Rest hB.hS hne
    (hB.chainU.imp fun a b h => hGd a b h) (fun t ht => (hB.chainS t ht).imp fun a b h => hGd a b h)
    (hB.chainB.imp fun a b h => hGd _ _ h) hRest
  have hdisj : ∀ v, v ∈ clusterUnion Acl ∪ clusterUnion Bcl → v ∉ A₀ ∪ B₀ := by
    intro v hv hv0
    have h1 := hpart.disjoint_AB
    rcases mem_union.1 hv with h | h <;> rcases mem_union.1 hv0 with h' | h'
    · exact disjoint_left.1 hpart.1 h h'
    · exact disjoint_left.1 h1 (mem_union_left _ h) (mem_union_right _ h')
    · exact disjoint_left.1 h1 (mem_union_right _ h') (mem_union_left _ h)
    · exact disjoint_left.1 hpart.2.1 h h'
  have hnd : (U ++ segL S ++ Rest ++ innerL Lab).Nodup := by
    rw [List.nodup_append]
    refine ⟨hC, hB.label.nodup_innerL, fun a ha b hb hab => ?_⟩
    subst hab
    exact hdisj a ((hCV a).1 ha) ((hinn a).1 hb)
  refine ⟨C', hp.nodup_iff.2 hnd, fun v => ?_, ?_, hJin⟩
  · rw [hp.mem_iff, List.mem_append, hCV, hinn]
    by_cases hv : v ∈ clusterUnion Acl ∪ A₀
    · rcases mem_union.1 hv with h | h
      · exact Or.inl (mem_union_left _ h)
      · exact Or.inr (mem_union_left _ h)
    · have : v ∈ clusterUnion Bcl ∪ B₀ := by rw [← hpart.compl_eq]; exact mem_compl.2 hv
      rcases mem_union.1 this with h | h
      · exact Or.inl (mem_union_right _ h)
      · exact Or.inr (mem_union_right _ h)
  · unfold CycChain at hch ⊢
    refine hch.imp fun u v h => ?_
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inl h.symm
    · exact Or.inr h

end CKLOT
