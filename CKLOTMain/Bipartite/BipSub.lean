/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipFixSys

@[expose] public section

/-!
# Special path systems on the clustered vertices

The robust decomposition lemma lives on the type of clustered vertices `↥B`, while the special path
systems of Section 4.4 are lists in the whole vertex type `V`. `exists_fixSys` restricts them.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

variable {V : Type*}

/-- The vertices of a list that lie in `B`. -/
noncomputable def subL (B : Finset V) (p : List V) : List ↥B :=
  p.filterMap fun v => if h : v ∈ B then some ⟨v, h⟩ else none

theorem map_subL {B : Finset V} : ∀ {p : List V}, (∀ v ∈ p, v ∈ B) →
    (subL B p).map Subtype.val = p
  | [], _ => rfl
  | v :: p, h => by
    have hv : v ∈ B := h v (by simp)
    have ih := map_subL (p := p) fun u hu => h u (by simp [hu])
    unfold subL at ih ⊢
    rw [List.filterMap_cons_some (b := ⟨v, hv⟩) (by simp [hv]), List.map_cons, ih]

theorem subL_map {B : Finset V} : ∀ l : List ↥B, subL B (l.map Subtype.val) = l
  | [] => rfl
  | v :: l => by
    have ih := subL_map l
    unfold subL at ih ⊢
    rw [List.map_cons, List.filterMap_cons_some (b := v) (by simp), ih]

theorem infix_subL {B : Finset V} {p : List V} (hp : ∀ v ∈ p, v ∈ B) (x y : ↥B) :
    [x, y] <:+: subL B p ↔ [x.val, y.val] <:+: p := by
  constructor
  · intro h
    have := h.map Subtype.val
    rwa [map_subL hp] at this
  · intro h
    have h₁ : subL B [x.val, y.val] <:+: subL B p := h.filterMap _
    have h₂ : subL B [x.val, y.val] = [x, y] := subL_map [x, y]
    rwa [h₂] at h₁

/-- The digraph induced on `↥B`. -/
def subD (B : Finset V) (G : V → V → Prop) : Digraph ↥B := ⟨fun x y => G x.val y.val⟩

/-- A special path system inside `B` as a `FixSys` on `↥B`. -/
theorem exists_fixSys (B : Finset V) (G : V → V → Prop) {P : Finset (List V)}
    {F : Finset (V × V)} (hP : IsPathSys (fun u v => G u v ∨ (u, v) ∈ F) P) {A S E : Finset V}
    (hAB : A ⊆ B) (hS : ∀ p ∈ P, ∀ a ∈ p.head?, a ∈ S) (hE : ∀ p ∈ P, ∀ a ∈ p.getLast?, a ∈ E)
    (hSB : S ⊆ B) (hEB : E ⊆ B) (hcS : #S = #P) (hcE : #E = #P)
    (hA : ∀ v, (∃ p ∈ P, v ∈ p) ↔ v ∈ A) (hF : ∀ e ∈ F, ∃ p ∈ P, [e.1, e.2] <:+: p)
    (hFm : ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2)
    (hFa : ∀ e ∈ F, (e.1 ∉ S ∧ e.1 ∉ E) ∧ (e.2 ∉ S ∧ e.2 ∉ E)) :
    ∃ X : FixSys (subD B G) (A.subtype (· ∈ B)) (S.subtype (· ∈ B)) (E.subtype (· ∈ B)),
      (∀ x y, X.cons x y ↔ ∃ p ∈ P, [x.val, y.val] <:+: p) ∧
      (∀ x y, (x, y) ∈ X.Fict ↔ (x.val, y.val) ∈ F) ∧ #X.Fict ≤ #F := by
  have hpB {p : List V} (hp : p ∈ P) : ∀ v ∈ p, v ∈ B := fun v hv => hAB ((hA v).mp ⟨p, hp, hv⟩)
  let P' := P.image (subL B)
  have hmem {q : List ↥B} (hq : q ∈ P') : ∃ p ∈ P, subL B p = q := mem_image.mp hq
  have hlen {p : List V} (hp : p ∈ P) : (subL B p).length = p.length := by
    conv_rhs => rw [← map_subL (hpB hp), List.length_map]
  have hvm {p : List V} (hp : p ∈ P) (x : ↥B) : x ∈ subL B p ↔ x.val ∈ p := by
    conv_rhs => rw [← map_subL (hpB hp)]
    rw [List.mem_map_of_injective Subtype.val_injective]
  let F' : Finset (↥B × ↥B) := univ.filter fun e => (e.1.val, e.2.val) ∈ F
  have hcons (x y : ↥B) : (∃ q ∈ P', [x, y] <:+: q) ↔ ∃ p ∈ P, [x.val, y.val] <:+: p := by
    constructor
    · rintro ⟨q, hq, h⟩
      obtain ⟨p, hp, rfl⟩ := hmem hq
      exact ⟨p, hp, (infix_subL (hpB hp) x y).mp h⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨_, mem_image_of_mem _ hp, (infix_subL (hpB hp) x y).mpr h⟩
  have hcard : #P' = #P := by
    apply card_image_of_injOn
    intro p hp p' hp' h
    have h₁ : (subL B p).map Subtype.val = (subL B p').map Subtype.val := congrArg _ h
    rwa [map_subL (hpB hp), map_subL (hpB hp')] at h₁
  have hcs {Q : Finset V} (hQ : Q ⊆ B) : #(Q.subtype (· ∈ B)) = #Q := by
    rw [card_subtype, filter_true_of_mem hQ]
  have hF'm {x y : ↥B} : (x, y) ∈ F' ↔ (x.val, y.val) ∈ F := by simp [F']
  have hF'c : #F' ≤ #F := by
    apply card_le_card_of_injOn (fun e => (e.1.val, e.2.val))
    · rintro ⟨x, y⟩ h
      exact hF'm.mp h
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hchain {p : List V} (hp : p ∈ P) :
      (subL B p).IsChain fun x y => (subD B G).Adj x y ∨ (x, y) ∈ F' := by
    have h := hP.chain p hp
    rw [← map_subL (hpB hp), List.isChain_map] at h
    exact h.imp fun x y h => h.imp id hF'm.mpr
  refine ⟨⟨P', F', ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcons, fun x y => hF'm, hF'c⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hmem hq
    rw [hlen hp]
    exact hP.len p hp
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hmem hq
    have := hP.nodup p hp
    rw [← map_subL (hpB hp)] at this
    exact this.of_map _
  · intro q hq q' hq' hne v hv hv'
    obtain ⟨p, hp, rfl⟩ := hmem hq
    obtain ⟨p', hp', rfl⟩ := hmem hq'
    exact hP.disj p hp p' hp' (fun h => hne (by rw [h])) v.val ((hvm hp v).mp hv)
      ((hvm hp' v).mp hv')
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hmem hq
    exact hchain hp
  · intro q hq a ha
    obtain ⟨p, hp, rfl⟩ := hmem hq
    refine mem_subtype.mpr (hS p hp _ ?_)
    conv => enter [1]; rw [← map_subL (hpB hp), List.head?_map]
    exact Option.mem_map_of_mem _ ha
  · intro q hq a ha
    obtain ⟨p, hp, rfl⟩ := hmem hq
    refine mem_subtype.mpr (hE p hp _ ?_)
    conv => enter [1]; rw [← map_subL (hpB hp), List.getLast?_map]
    exact Option.mem_map_of_mem _ ha
  · rw [hcs hSB, hcard, hcS]
  · rw [hcs hEB, hcard, hcE]
  · intro v
    rw [mem_subtype, ← hA]
    constructor
    · rintro ⟨q, hq, hv⟩
      obtain ⟨p, hp, rfl⟩ := hmem hq
      exact ⟨p, hp, (hvm hp v).mp hv⟩
    · rintro ⟨p, hp, hv⟩
      exact ⟨_, mem_image_of_mem _ hp, (hvm hp v).mpr hv⟩
  · rintro ⟨x, y⟩ he
    exact (hcons x y).mpr (hF _ (hF'm.mp he))
  · rintro ⟨x, y⟩ he ⟨x', y'⟩ he' hne
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hFm _ (hF'm.mp he) _ (hF'm.mp he') (fun h => hne
      (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))))
    rw [disjoint_left]
    intro z hz hz'
    simp only [pairEnds, mem_insert, mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h
    · exact h₁ (congrArg Subtype.val h)
    · exact h₂ (congrArg Subtype.val h)
    · exact h₃ (congrArg Subtype.val h)
    · exact h₄ (congrArg Subtype.val h)
  · rintro ⟨x, y⟩ he
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hFa _ (hF'm.mp he)
    simp only [mem_union, mem_subtype, not_or]
    exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩

end CKLOT
