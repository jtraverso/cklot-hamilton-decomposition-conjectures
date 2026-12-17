/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipClusterData
public import CKLOTMain.Bipartite.BipLemma444Num
public import CKLOTBipartite.BipLemma461Aux

@[expose] public section

/-!
# Small facts for the robustly decomposable graph (memoir §4.7, Steps 2–4)

* `mem_pairsL_iff`: consecutive pairs as infixes.
* `IsBES.card_jstar_le`: a balanced exceptional system has at most `2 ε₀ n` fictive edges.
* `IsBiSchemeDirW.one`: a bi-scheme with the trivial refinement `L = 1`.
* `delArcs`: deletion of arcs of bounded degree is a sparse deletion.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.InducedDigraphSampling
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {K L : ℕ}

theorem mem_pairsL_iff : ∀ {p : List V} {e : V × V}, e ∈ pairsL p ↔ [e.1, e.2] <:+: p
  | [], e => by simp [pairsL]
  | [a], e => by
    constructor
    · intro h
      simp [pairsL] at h
    · intro h
      have := h.length_le
      simp at this
  | a :: b :: l, e => by
    have hi : [e.1, e.2] <:+: a :: b :: l ↔ [e.1, e.2] <+: a :: b :: l ∨ [e.1, e.2] <:+: b :: l :=
      List.infix_cons_iff
    rw [pairsL_cons_cons, List.mem_cons, mem_pairsL_iff (p := b :: l), hi]
    constructor
    · rintro (rfl | h)
      · exact Or.inl (by simp)
      · exact Or.inr h
    · rintro (h | h)
      · left
        simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at h
        exact Prod.ext h.1 h.2
      · exact Or.inr h

theorem IsBES.card_jstar_le {H : SimpleGraph V} {A A₀ B B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {i₁ i₂ i₃ i₄ : Fin K} {ε₀ : ℝ} {J : Finset (List V)} {Lab : List (JSkel V)}
    (hJ : IsBES A A₀ B B₀ Acl Bcl i₁ i₂ i₃ i₄ ε₀ J) (hL : IsJLabel A B J Lab)
    (hP : IsPathSys H.Adj J) :
    (#(jstar Lab).toFinset : ℝ) ≤ 2 * (ε₀ * Fintype.card V) := by
  have h1 := hL.length_jstar_le
  have h2 : #(univ.filter fun v => ∃ w, psAdj J v w) ≤ 2 * #(orientPairs (psGraph J) univ) :=
    card_psAdj_verts_le hP
  have h3 : #(jstar Lab).toFinset ≤ 2 * #(orientPairs (psGraph J) univ) :=
    (List.toFinset_card_le _).trans (h1.trans h2)
  have h4 : (#(jstar Lab).toFinset : ℝ) ≤ 2 * (#(orientPairs (psGraph J) univ) : ℝ) := by
    exact_mod_cast h3
  linarith [hJ.small]

theorem IsBiSchemeDirW.one [NeZero K] {G : Digraph V} {m : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin L → Finset V}
    (hS : IsBiSchemeDirW G K L m ε₀ ε A₀ B₀ Acl Bcl Asub Bsub) :
    IsBiSchemeDirW G K 1 m ε₀ ε A₀ B₀ Acl Bcl (fun i _ => Acl i) (fun i _ => Bcl i) := by
  have hP := hS.part.part
  refine ⟨⟨hP, one_dvd _, fun i _ => ?_, fun i _ => ?_, fun _ _ => Subset.rfl, fun _ _ => Subset.rfl,
    fun i h h' hne => (hne (Subsingleton.elim _ _)).elim,
    fun i h h' hne => (hne (Subsingleton.elim _ _)).elim⟩, hS.oriented, hS.bip,
    fun i j _ _ => hS.srCl i j, hS.srCl⟩
  · rw [Nat.div_one, hP.card_A]
  · rw [Nat.div_one, hP.card_B]

/-- `D` without the arcs of `R`. -/
def delArcs (D R : Digraph V) : Digraph V := ⟨fun u v => D.Adj u v ∧ ¬ R.Adj u v⟩

theorem isSparseDeletion_delArcs (D R : Digraph V) {Δ : ℕ}
    (hR : ∀ v, inDegree R v ≤ Δ ∧ outDegree R v ≤ Δ) : IsSparseDeletion D (delArcs D R) Δ := by
  refine ⟨fun u v h => h.1, fun v => ?_, fun u => ?_⟩
  · refine (card_le_card fun x hx => ?_).trans ((inProfile_card R v).le.trans (hR v).1)
    obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, by_contra fun h => h₂ ⟨h₁, h⟩⟩
  · refine (card_le_card fun x hx => ?_).trans ((outProfile_card R u).le.trans (hR u).2)
    obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, by_contra fun h => h₂ ⟨h₁, h⟩⟩

end CKLOT
