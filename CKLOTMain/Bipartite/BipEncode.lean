/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipPathSys
public import CKLOTTwoCliques.RobustDecomp.Packing
public import OverfullWork.KuhnOsthusOriginalInterval

@[expose] public section

/-!
# Encoding a fixed special path system through dummy exceptional vertices

A special path system is a path system `P` covering an interval vertex set `A`, with starts `S`
and ends `T`. Some of its consecutive pairs (the fictive edges and padding arcs) are routed
through dummy vertices `z ∈ Z`: the pair `ep (false, z), ep (true, z)` becomes
`ep (false, z) → z → ep (true, z)`.

* `encArcs P Z ep`: the resulting digraph.
* `exists_intervalPathCover_of_pathSys`: a path system is an `IntervalPathCover`.
* `exists_originalInterval_of_pathSys`: the encoded system is an `OriginalInterval`, with
  exactly the arcs `encArcs P Z ep`.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedSpanningConfiguration
  OverfullWork.DirectedAbsorbingLadder
open scoped Classical

variable {W : Type*}

/-- The arcs of `P` with the pairs `ep (false, z), ep (true, z)` routed through `z`. -/
def encArcs (P : Finset (List W)) (Z : Finset W) (ep : Bool × Z → W) : Digraph W :=
  ⟨fun x y => ((∃ p ∈ P, [x, y] <:+: p) ∧ ¬ ∃ z : Z, ep (false, z) = x ∧ ep (true, z) = y) ∨
    (∃ z : Z, ep (false, z) = x ∧ z.val = y) ∨ (∃ z : Z, z.val = x ∧ ep (true, z) = y)⟩

theorem exists_intervalPathCover_of_pathSys {R : W → W → Prop} {P : Finset (List W)}
    (hP : IsPathSys R P) (A S T : Finset W)
    (hS : ∀ p ∈ P, ∀ a ∈ p.head?, a ∈ S) (hT : ∀ p ∈ P, ∀ a ∈ p.getLast?, a ∈ T)
    (hcS : #S = #P) (hcT : #T = #P) (hA : ∀ v, (∃ p ∈ P, v ∈ p) ↔ v ∈ A) :
    ∃ C : IntervalPathCover (⟨R⟩ : Digraph W) A S T,
      ∀ x y, C.digraph.Adj x y ↔ ∃ p ∈ P, [x, y] <:+: p := by
  have hne (p : P) : p.val ≠ [] := by
    intro h
    have := hP.len p.val p.prop
    rw [h] at this
    simp at this
  have hsame {p q : P} {v : W} (hp : v ∈ p.val) (hq : v ∈ q.val) : p = q := by
    by_contra h
    exact hP.disj p.val p.prop q.val q.prop (fun he => h (Subtype.ext he)) v hp hq
  let fS (p : P) : S := ⟨p.val.head (hne p), hS p.val p.prop _ (List.head?_eq_some_head (hne p))⟩
  let fT (p : P) : T :=
    ⟨p.val.getLast (hne p), hT p.val p.prop _ (List.getLast?_eq_some_getLast (hne p))⟩
  have hfS : Function.Bijective fS := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p q h => ?_, by simp only [Fintype.card_coe, hcS]⟩
    have h' : p.val.head (hne p) = q.val.head (hne q) := congrArg Subtype.val h
    exact hsame (List.head_mem (hne p)) (h' ▸ List.head_mem (hne q))
  have hfT : Function.Bijective fT := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p q h => ?_, by simp only [Fintype.card_coe, hcT]⟩
    have h' : p.val.getLast (hne p) = q.val.getLast (hne q) := congrArg Subtype.val h
    exact hsame (List.getLast_mem (hne p)) (h' ▸ List.getLast_mem (hne q))
  let eS := Equiv.ofBijective fS hfS
  let eT := Equiv.ofBijective fT hfT
  have hcons (p : P) : p.val.head (hne p) :: p.val.tail = p.val := List.cons_head_tail (hne p)
  let path (t : T) : PathRequest (⟨R⟩ : Digraph W) :=
    { source := (eT.symm t).val.head (hne _)
      target := t.val
      tail := (eT.symm t).val.tail
      route := by
        refine ⟨?_, ?_⟩
        · rw [hcons]
          exact hP.chain _ (eT.symm t).prop
        · rw [hcons, List.getLast?_eq_some_getLast (hne _)]
          exact congrArg some (congrArg Subtype.val (eT.apply_symm_apply t))
      simple := by
        rw [hcons]
        exact hP.nodup _ (eT.symm t).prop }
  have hv (t : T) : (path t).vertices = (eT.symm t).val := hcons _
  refine ⟨⟨path, eT.symm.trans eS, fun t => ⟨rfl, rfl⟩, ?_, ?_⟩, ?_⟩
  · intro i j hij v hi hj
    rw [hv] at hi hj
    exact hij (eT.symm.injective (hsame hi hj))
  · intro x
    rw [← hA]
    constructor
    · rintro ⟨p, hp, hx⟩
      refine ⟨eT ⟨p, hp⟩, ?_⟩
      rw [hv, eT.symm_apply_apply]
      exact hx
    · rintro ⟨t, ht⟩
      rw [hv] at ht
      exact ⟨_, (eT.symm t).prop, ht⟩
  · intro x y
    change (⨆ t, wordGraph (path t).vertices).Adj x y ↔ _
    rw [Digraph.iSup_adj]
    constructor
    · rintro ⟨t, ht⟩
      rw [hv] at ht
      exact ⟨_, (eT.symm t).prop, ht⟩
    · rintro ⟨p, hp, hx⟩
      refine ⟨eT ⟨p, hp⟩, ?_⟩
      rw [hv, eT.symm_apply_apply]
      exact hx

/-- The encoded special path system is an `OriginalInterval` with exactly the encoded arcs. -/
theorem exists_originalInterval_of_pathSys [Fintype W] {R : W → W → Prop} {P : Finset (List W)}
    (hP : IsPathSys R P) (Z A S T : Finset W)
    (hS : ∀ p ∈ P, ∀ a ∈ p.head?, a ∈ S) (hT : ∀ p ∈ P, ∀ a ∈ p.getLast?, a ∈ T)
    (hcS : #S = #P) (hcT : #T = #P) (hA : ∀ v, (∃ p ∈ P, v ∈ p) ↔ v ∈ A)
    (hAZ : Disjoint A Z) (ep : Bool × Z → W) (hEnd : ∀ p, ep p ∈ A \ (S ∪ T))
    (hInj : Function.Injective ep)
    (hKeep : ∀ z : Z, ∃ p ∈ P, [ep (false, z), ep (true, z)] <:+: p)
    {G : Digraph W} (hG : encArcs P Z ep ≤ G) :
    ∃ F : OriginalInterval G Z A S T, F.digraph = encArcs P Z ep := by
  obtain ⟨C, hC⟩ := exists_intervalPathCover_of_pathSys hP A S T hS hT hcS hcT hA
  obtain ⟨F⟩ := exists_original_interval_of_path_cover (encArcs P Z ep) _ Z A S T C ep hAZ hEnd
    hInj (fun z => (hC _ _).mpr (hKeep z))
    (fun z => ⟨Or.inr (Or.inl ⟨z, rfl, rfl⟩), Or.inr (Or.inr ⟨z, rfl, rfl⟩)⟩)
    (fun x y h hn => Or.inl ⟨(hC x y).mp h, hn⟩)
  have hepA (p) : ep p ∈ A := (mem_sdiff.mp (hEnd p)).1
  have hnZ {x : W} (hx : x ∈ A) (hz : x ∈ Z) : False := disjoint_left.mp hAZ hx hz
  have hout {x y : W} (h : ∃ p ∈ P, [x, y] <:+: p) : x ∈ A \ T :=
    (C.slots x).1.mp ⟨y, (hC x y).mpr h⟩
  have huniq {x y y' : W} (h : (encArcs P Z ep).Adj x y) (h' : (encArcs P Z ep).Adj x y') :
      y = y' := by
    rcases h with ⟨h, hn⟩ | ⟨z, hz, rfl⟩ | ⟨z, rfl, hz⟩ <;>
      rcases h' with ⟨h', hn'⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw', hw⟩
    · exact C.is_path_system.out_unique ((hC _ _).mpr h) ((hC _ _).mpr h')
    · subst hw
      exact (hn ⟨w, rfl, C.is_path_system.out_unique ((hC _ _).mpr (hKeep w))
        ((hC _ _).mpr h)⟩).elim
    · exact (hnZ (mem_sdiff.mp (hout h)).1 (hw' ▸ w.prop)).elim
    · subst hz
      exact (hn' ⟨z, rfl, C.is_path_system.out_unique ((hC _ _).mpr (hKeep z))
        ((hC _ _).mpr h')⟩).elim
    · exact congrArg Subtype.val (congrArg Prod.snd (hInj (hz.trans hw.symm)))
    · exact (hnZ (hepA (false, z)) (hz ▸ hw' ▸ w.prop)).elim
    · exact (hnZ (mem_sdiff.mp (hout h')).1 z.prop).elim
    · exact (hnZ (hepA (false, w)) (hw ▸ z.prop)).elim
    · have : w = z := Subtype.ext hw'
      subst this
      exact hz.symm.trans hw
  refine ⟨originalIntervalMono F hG, ?_⟩
  change F.digraph = _
  apply le_antisymm F.le
  intro x y h
  have hx : ∃ y', F.digraph.Adj x y' := by
    rcases h with ⟨h, _⟩ | ⟨z, rfl, _⟩ | ⟨z, rfl, _⟩
    · have hx := hout h
      exact ((F.slots x (fun hz => hnZ (mem_sdiff.mp hx).1 hz)).1).mpr hx
    · exact ((F.slots _ (fun hz => hnZ (hepA (false, z)) hz)).1).mpr (hout (hKeep z))
    · exact (F.cover z.val z.prop).1
  obtain ⟨y', hy'⟩ := hx
  exact huniq h (F.le hy') ▸ hy'

end CKLOT
