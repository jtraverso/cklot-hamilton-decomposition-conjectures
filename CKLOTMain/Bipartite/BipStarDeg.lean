/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipStarBES

@[expose] public section

/-!
# `J` and `J*` have the same degrees on `A ∪ B`

This is the vertex count behind (4.4.1) of the memoir: replacing a balanced exceptional system `J`
by its fictive matching `J*` does not change the degree of a vertex outside `V₀`.
-/

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem JSkel.mem_endsL_iff (s : JSkel V) (v : V) :
    v ∈ s.endsL ↔ ∃ e ∈ s.fict, v = e.1 ∨ v = e.2 := by
  cases s with
  | couple x x' y y' IA IB =>
    simp only [JSkel.endsL, JSkel.fict, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left]
    tauto
  | single x y I =>
    simp [JSkel.endsL, JSkel.fict]

omit [Fintype V] in
theorem JSkel.ends_of_path (s : JSkel V) {a b : V} {I : List V} (h : a :: (I ++ [b]) ∈ s.paths) :
    a ∈ s.endsL ∧ b ∈ s.endsL := by
  cases s with
  | couple x x' y y' IA IB =>
    simp only [JSkel.paths, List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq] at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have := (List.append_inj' h rfl).2
      simp only [List.cons.injEq, and_true] at this
      simp [JSkel.endsL, this]
    · have := (List.append_inj' h rfl).2
      simp only [List.cons.injEq, and_true] at this
      simp [JSkel.endsL, this]
  | single x y I' =>
    simp only [JSkel.paths, List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := (List.append_inj' h rfl).2
    simp only [List.cons.injEq, and_true] at this
    simp [JSkel.endsL, this]

theorem degree_psGraph_eq_fict {R : V → V → Prop} {A A₀ B B₀ : Finset V} {J : Finset (List V)}
    {L : List (JSkel V)} (hP : IsPathSys R J) (hQ : IsA0B0Sys A A₀ B B₀ J) (hL : IsJLabel A B J L)
    (hm : ∀ e ∈ jstar L, ∀ e' ∈ jstar L, e ≠ e' →
      e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2)
    {v : V} (hv : v ∉ A₀ ∪ B₀) :
    (psGraph J).degree v = #((jstar L).toFinset.filter fun e => v = e.1 ∨ v = e.2) := by
  have hjs {e : V × V} : e ∈ jstar L ↔ ∃ s ∈ L, e ∈ s.fict := by
    unfold jstar
    simp
  by_cases hp : ∃ p ∈ J, v ∈ p
  · obtain ⟨p, hp, hvp⟩ := hp
    have hnin : v ∉ p.tail.dropLast := fun h => hv (hQ.inner p hp v h)
    rw [degree_psGraph_end hP hp hvp hnin]
    symm
    apply le_antisymm
    · apply card_le_one.mpr
      intro e he e' he'
      simp only [mem_filter, List.mem_toFinset] at he he'
      by_contra hne
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hm e he.1 e' he'.1 hne
      rcases he.2 with h | h <;> rcases he'.2 with h' | h'
      · exact h₁ (h.symm.trans h')
      · exact h₂ (h.symm.trans h')
      · exact h₃ (h.symm.trans h')
      · exact h₄ (h.symm.trans h')
    · apply card_pos.mpr
      obtain ⟨s, hs, q, hq, hpq⟩ := hL.mem p hp
      obtain ⟨a, I, b, rfl, -⟩ := s.paths_split q hq
      have hvq : v = a ∨ v = b := by
        have hvI : v ∉ I := by
          intro h
          apply hnin
          rcases hpq with rfl | rfl
          · rwa [tail_dropLast_split]
          · rw [reverse_split, tail_dropLast_split]
            exact List.mem_reverse.2 h
        have hv' : v ∈ a :: (I ++ [b]) := by
          rcases hpq with rfl | rfl
          · exact hvp
          · exact List.mem_reverse.1 hvp
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv'
        tauto
      obtain ⟨ha, hb⟩ := s.ends_of_path hq
      have hve : v ∈ s.endsL := by
        rcases hvq with rfl | rfl
        · exact ha
        · exact hb
      obtain ⟨e, he, hve⟩ := (s.mem_endsL_iff v).1 hve
      exact ⟨e, mem_filter.2 ⟨List.mem_toFinset.2 (hjs.2 ⟨s, hs, he⟩), hve⟩⟩
  · have h0 : ∀ p ∈ J, v ∉ p := fun p hp' h => hp ⟨p, hp', h⟩
    rw [degree_psGraph_of_not_mem h0]
    symm
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e he hve
    obtain ⟨s, hs, hes⟩ := hjs.1 (List.mem_toFinset.1 he)
    have h₁ : v ∈ s.paths.flatten :=
      s.perm_paths.mem_iff.2 (List.mem_append_right _ ((s.mem_endsL_iff v).2 ⟨e, hes, hve⟩))
    obtain ⟨q, hq, hvq⟩ := List.mem_flatten.1 h₁
    rcases hL.sub s hs q hq with h | h
    · exact h0 _ h hvq
    · exact h0 _ h (List.mem_reverse.2 hvq)

end CKLOT
