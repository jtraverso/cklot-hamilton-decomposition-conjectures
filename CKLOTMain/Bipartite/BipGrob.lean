/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipGrobAux
public import CKLOTMain.Bipartite.BipCorCycle
public import CKLOTMain.Bipartite.BipStarDeg
public import CKLOTMain.Bipartite.BipFamDeg
public import OverfullWork.EvenRegularOrientation

@[expose] public section

/-!
# The robustly decomposable graph, directed part (memoir §4.7, Steps 3–4)

`exists_directed_rob`: for an oriented bi-scheme and balanced exceptional systems `JF` (fine) and
`JC` (coarse) with suitable styles and intervals, there are special factors containing them, a
chord absorber and a parity reserve, with the robust decomposition property of `BipRob`.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.InducedDigraphSampling
  OverfullWork.DirectedSpanningConfiguration
open scoped Classical

attribute [-instance] Subtype.instDecidableEq

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {K L : ℕ} [NeZero K]

/-- The fictive pairs of a labelled balanced exceptional system. -/
def fic (Lab : List (JSkel V)) : Finset (V × V) := (jstar Lab).toFinset

/-- The starred path system of a balanced exceptional path system. -/
def star (U : List V) (S : List (Seg V)) (Ps : Finset (List V)) : Finset (List V) :=
  insert (U ++ segL S) Ps

/-- Balanced exceptional systems with prescribed intervals and styles, ready for Lemma 4.4.4. -/
structure BESFam (Gu : SimpleGraph V) (A₀ B₀ : Finset V) (Acl Bcl : Fin K → Finset V)
    (Asub Bsub : Fin K → Fin L → Finset V) (ε₀ : ℝ) (q f : ℕ)
    (J : Fin q → Fin f → Fin L → Finset (List V)) : Prop where
  sys : ∀ j i h, IsPathSys Gu.Adj (J j i h)
  bes : ∃ I : Fin q → Fin f → Fin L → Fin K × Fin K × Fin K × Fin K, ∀ j i h,
    IsBES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ Acl Bcl (I j i h).1
      (I j i h).2.1 (I j i h).2.2.1 (I j i h).2.2.2 ε₀ (J j i h) ∧
    (∀ p ∈ J j i h, ∀ v ∈ p, v ∈ A₀ ∪ B₀ ∪ Asub (I j i h).1 h ∪
      Asub (I j i h).2.1 h ∪ Bsub (I j i h).2.2.1 h ∪ Bsub (I j i h).2.2.2 h) ∧
    ∀ c ∈ [(I j i h).1, (I j i h).2.1, (I j i h).2.2.1, (I j i h).2.2.2],
      ∃ t, 1 ≤ t ∧ t < K / f ∧ c = cyc K ((i : ℕ) * (K / f) + t)

/-- Special factors through a family of balanced exceptional systems, as a `Fam`. -/
structure BFData {Gd : Digraph V} (B : Finset V) (A₀ B₀ : Finset V) (Acl Bcl : Fin K → Finset V)
    (Asub Bsub : Fin K → Fin L → Finset V) (ε₀ : ℝ) (m q f n : ℕ) (hn : 0 < n)
    (J : Fin q → Fin f → Fin L → Finset (List V))
    (X : Fam (subD B Gd.Adj) (cellB B Asub Bsub (f * n)) hn q)
    (Lab : Fin q → Fin f → Fin L → List (JSkel V)) (U : Fin q → Fin f → Fin L → List V)
    (S : Fin q → Fin f → Fin L → List (Seg V)) (Ps : Fin q → Fin f → Fin L → Finset (List V)) :
    Prop where
  beps : ∀ (j : Fin q) (i : Fin f) (h : Fin L), IsBEPS Gd.Adj A₀ B₀ Acl Bcl Asub Bsub ε₀ h ((i : ℕ) * (K / f)) (K / f) (m / L)
    (J j i h) (Lab j i h) (U j i h) (S j i h) (Ps j i h)
  cons : ∀ j i h x y, (X j (h, i)).cons x y ↔ ∃ p ∈ star (U j i h) (S j i h) (Ps j i h),
    [x.val, y.val] <:+: p
  fict : ∀ j i h x y, (x, y) ∈ (X j (h, i)).Fict ↔ (x.val, y.val) ∈ fic (Lab j i h)
  card : ∀ j i h, (#(X j (h, i)).Fict : ℝ) ≤ 2 * (ε₀ * Fintype.card V)
  disj : ∀ a b j j', (a, j) ≠ (b, j') → Disjoint (X a j).realD (X b j').realD

theorem exists_bfData {Gd : Digraph V} (Gu : SimpleGraph V) {m q f n : ℕ} {ε₀ ε : ℝ}
    {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin L → Finset V}
    (hS : IsBiSchemeDirW Gd K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub) (hf : 2 ≤ f) (hdvd : f ∣ K)
    (hn0 : n = 2 * (K / f)) (hn : 0 < n) {J : Fin q → Fin f → Fin L → Finset (List V)}
    (hJ : BESFam Gu A₀ B₀ Acl Bcl Asub Bsub ε₀ q f J)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 16) (hq : 768 * q ≤ m / L)
    (hA : 8 + 16 * ε₀ * Fintype.card V ≤ ((m / L : ℕ) : ℝ))
    (hB : 40 * (2 * ((K / f : ℕ) : ℝ) + 8) * (4 * ε₀ * Fintype.card V + 1) <
      7 * ((m / L : ℕ) : ℝ)) :
    ∃ X Lab U S Ps, BFData (Gd := Gd) (clusterUnion Acl ∪ clusterUnion Bcl) A₀ B₀ Acl Bcl Asub Bsub
      ε₀ m q f n hn J X Lab U S Ps := by
  have hP := hS.part
  obtain ⟨I, hI⟩ := hJ.bes
  obtain ⟨Lab, U, S, Ps, h₁, h₂, h₃⟩ := lemma_4_4_4_simple Gu hS hf hdvd J I
    (fun j i h => (hI j i h).1) hJ.sys (fun j i h => (hI j i h).2.1) (fun j i h => (hI j i h).2.2)
    hε0 hε hq hA hB
  obtain ⟨X, hX⟩ := exists_fam_of_sps (G := Gd.Adj) (B := clusterUnion Acl ∪ clusterUnion Bcl)
    (Acl := Acl) (Asub := Asub) (Bsub := Bsub) (len := K / f) (N := m / L)
    (Nat.mul_div_cancel' hdvd).symm hn0 hn
    (fun i h v hv => mem_union_left _ (mem_clusterUnion.mpr ⟨i, hP.subA i h hv⟩))
    (fun i h v hv => mem_union_right _ (mem_clusterUnion.mpr ⟨i, hP.subB i h hv⟩))
    hP.cardA hP.subA (P := fun a j h => star (U a j h) (S a j h) (Ps a j h))
    (F := fun a j h => fic (Lab a j h)) (fun a j h => (h₁ a j h).sps)
  have hreal (a : Fin q) (h : Fin L) (i : Fin f) (x y) (hxy : (X a (h, i)).realD.Adj x y) :
      (x.val, y.val) ∈ realPairs (star (U a i h) (S a i h) (Ps a i h)) (fic (Lab a i h)) := by
    obtain ⟨p, hp, hi⟩ := ((hX a h i).1 x y).mp hxy.1
    exact mem_realPairs.mpr ⟨⟨p, hp, mem_pairsL_iff.mpr hi⟩,
      fun hf => hxy.2 (((hX a h i).2.1 x y).mpr hf)⟩
  refine ⟨X, Lab, U, S, Ps, h₁, fun j i h => (hX j h i).1, fun j i h => (hX j h i).2.1,
    fun j i h => ?_, ?_⟩
  · refine (show ((#(X j (h, i)).Fict : ℕ) : ℝ) ≤ #(fic (Lab j i h)) by
      exact_mod_cast (hX j h i).2.2).trans ?_
    exact (hI j i h).1.card_jstar_le (h₁ j i h).label (hJ.sys j i h)
  · rintro a b ⟨h, i⟩ ⟨h', i'⟩ hne
    rw [disjoint_iff_inf_le]
    rintro x y ⟨hx, hy⟩
    have hne' : (a, i, h) ≠ (b, i', h') := fun he => hne (by
      simp only [Prod.mk.injEq] at he ⊢
      exact ⟨he.1, he.2.2, he.2.1⟩)
    exact disjoint_left.mp (h₂ (a, i, h) (b, i', h') hne') (hreal _ _ _ x y hx) (hreal _ _ _ x y hy)

end CKLOT
