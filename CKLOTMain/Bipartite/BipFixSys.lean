/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipEncode
public import CKLOTMain.Bipartite.BipSlots
public import CKLOTTwoCliques.RobustDecomp.EncodedPacking

@[expose] public section

/-!
# Fixed special path systems and their rows

`FixSys Gd A S E` is a special path system given beforehand: vertex-disjoint paths covering the
interval `A` from the cell `S` to the cell `E`; consecutive pairs are arcs of `Gd` or fictive, and
the fictive pairs form a matching avoiding `S ∪ E`.

A *row* (`IsRow`) lists `T` consecutive pairs, all fictive pairs among them, which are routed
through the `T` dummy vertices. `encD` is the resulting digraph on `α ⊕ Fin T`.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

attribute [-instance] instDecidableEqSum

variable {α : Type*}

/-- A special path system given beforehand. -/
structure FixSys (Gd : Digraph α) (A S E : Finset α) where
  P : Finset (List α)
  Fict : Finset (α × α)
  sys : IsPathSys (fun u v => Gd.Adj u v ∨ (u, v) ∈ Fict) P
  head : ∀ p ∈ P, ∀ a ∈ p.head?, a ∈ S
  last : ∀ p ∈ P, ∀ a ∈ p.getLast?, a ∈ E
  cardS : #S = #P
  cardE : #E = #P
  cover : ∀ v, (∃ p ∈ P, v ∈ p) ↔ v ∈ A
  fict_in : ∀ e ∈ Fict, ∃ p ∈ P, [e.1, e.2] <:+: p
  fict_match : ∀ e ∈ Fict, ∀ e' ∈ Fict, e ≠ e' → Disjoint (pairEnds e) (pairEnds e')
  fict_avoid : ∀ e ∈ Fict, e.1 ∉ S ∪ E ∧ e.2 ∉ S ∪ E

namespace FixSys

variable {Gd : Digraph α} {A S E : Finset α} (X : FixSys Gd A S E)

/-- Consecutive pairs of the system. -/
def cons (x y : α) : Prop := ∃ p ∈ X.P, [x, y] <:+: p

/-- The non-fictive arcs of the system. -/
def realD : Digraph α := ⟨fun x y => X.cons x y ∧ (x, y) ∉ X.Fict⟩

theorem rel_of_cons {x y : α} (h : X.cons x y) : Gd.Adj x y ∨ (x, y) ∈ X.Fict := by
  obtain ⟨p, hp, hi⟩ := h
  have := (X.sys.chain p hp).infix hi
  simpa using this

theorem realD_le : X.realD ≤ Gd := fun _ _ h => (X.rel_of_cons h.1).resolve_right h.2

theorem exists_cover : ∃ C : IntervalPathCover
    (⟨fun u v => Gd.Adj u v ∨ (u, v) ∈ X.Fict⟩ : Digraph α) A S E,
    ∀ x y, C.digraph.Adj x y ↔ X.cons x y :=
  exists_intervalPathCover_of_pathSys X.sys A S E X.head X.last X.cardS X.cardE X.cover

theorem cons_out_unique {x y z : α} (h : X.cons x y) (h' : X.cons x z) : y = z := by
  obtain ⟨C, hC⟩ := X.exists_cover
  exact C.is_path_system.out_unique ((hC _ _).mpr h) ((hC _ _).mpr h')

theorem cons_in_unique {x y z : α} (h : X.cons y x) (h' : X.cons z x) : y = z := by
  obtain ⟨C, hC⟩ := X.exists_cover
  exact C.is_path_system.in_unique ((hC _ _).mpr h) ((hC _ _).mpr h')

theorem cons_ne {x y : α} (h : X.cons x y) : x ≠ y := by
  obtain ⟨p, hp, hi⟩ := h
  have := (X.sys.nodup p hp).sublist hi.sublist
  simpa using this

theorem cons_mem {x y : α} (h : X.cons x y) : x ∈ A ∧ y ∈ A := by
  obtain ⟨p, hp, hi⟩ := h
  exact ⟨(X.cover x).mp ⟨p, hp, hi.subset (by simp)⟩, (X.cover y).mp ⟨p, hp, hi.subset (by simp)⟩⟩

theorem out_iff [Fintype α] (x : α) : (∃ y, X.cons x y) ↔ x ∈ A \ E := by
  obtain ⟨C, hC⟩ := X.exists_cover
  rw [← (C.slots x).1]
  exact exists_congr fun y => (hC x y).symm

/-- A row of `T` pairs of the system containing all its fictive pairs. -/
structure IsRow {T : ℕ} (row : Fin T → α × α) : Prop where
  cons : ∀ k, X.cons (row k).1 (row k).2
  avoid : ∀ k, (row k).1 ∉ S ∪ E ∧ (row k).2 ∉ S ∪ E
  fict : ∀ e ∈ X.Fict, ∃ k, row k = e
  disj : ∀ k l, k ≠ l → Disjoint (pairEnds (row k)) (pairEnds (row l))

/-- Padding candidates: real interior pairs. -/
noncomputable def cand : Finset (α × α) :=
  (A ×ˢ A).filter fun c => X.cons c.1 c.2 ∧ c ∉ X.Fict ∧ c.1 ∉ S ∪ E ∧ c.2 ∉ S ∪ E

theorem exists_cand [Fintype α] (Q : Finset α) (h : 2 * #Q + 4 * #X.P + #X.Fict < #A) :
    ∃ c ∈ X.cand, c.1 ∉ Q ∧ c.2 ∉ Q ∧ c.1 ≠ c.2 := by
  let B := Q ∪ (S ∪ E)
  let Pr := (univ : Finset α).filter fun x => ∃ y ∈ B, X.cons x y
  have hB : #B ≤ #Q + 2 * #X.P := by
    have h₁ := card_union_le Q (S ∪ E)
    have h₂ := card_union_le S E
    have h₃ := X.cardS
    have h₄ := X.cardE
    change #(Q ∪ (S ∪ E)) ≤ _
    omega
  have hPr : #Pr ≤ #B := by
    have hex (x : α) (hx : x ∈ Pr) : ∃ y ∈ B, X.cons x y := (mem_filter.mp hx).2
    by_cases hne : Nonempty α
    · choose! g hg using hex
      apply card_le_card_of_injOn g (fun x hx => (hg x hx).1)
      intro x hx y hy hxy
      exact X.cons_in_unique (hxy ▸ (hg x hx).2) (hg y hy).2
    · have := not_nonempty_iff.mp hne
      rw [Subsingleton.elim Pr ∅]
      exact Nat.zero_le _
  have hlt : #(B ∪ Pr ∪ X.Fict.image Prod.fst) < #A := by
    have h₁ := card_union_le (B ∪ Pr) (X.Fict.image Prod.fst)
    have h₂ := card_union_le B Pr
    have h₃ := card_image_le (s := X.Fict) (f := Prod.fst)
    omega
  obtain ⟨x, hxA, hx⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_union, not_or] at hx
  obtain ⟨⟨hxB, hxP⟩, hxF⟩ := hx
  have hxB' : x ∉ B := by simpa [B] using hxB
  have hxE : x ∉ S ∪ E := fun h => hxB' (mem_union_right _ h)
  obtain ⟨y, hy⟩ := (X.out_iff x).mpr
    (mem_sdiff.mpr ⟨hxA, fun h => hxE (mem_union_right _ h)⟩)
  have hyB : y ∉ B := fun h => hxP (mem_filter.mpr ⟨mem_univ _, y, h, hy⟩)
  refine ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr (X.cons_mem hy), hy, ?_, hxE,
    fun h => hyB (mem_union_right _ h)⟩, fun h => hxB' (mem_union_left _ h),
    fun h => hyB (mem_union_left _ h), X.cons_ne hy⟩
  exact fun h => hxF (mem_image.mpr ⟨(x, y), h, rfl⟩)

/-- The arcs on `α ⊕ Fin T` of the system with row `row`. -/
def encD {T : ℕ} (row : Fin T → α × α) : Digraph (α ⊕ Fin T) :=
  ⟨fun u v => match u, v with
    | .inl x, .inl y => X.cons x y ∧ ∀ k, row k ≠ (x, y)
    | .inl x, .inr k => x = (row k).1
    | .inr k, .inl y => y = (row k).2
    | .inr _, .inr _ => False⟩

theorem exists_originalInterval [Fintype α] {T : ℕ} {row : Fin T → α × α} (hr : X.IsRow row)
    {G : Digraph (α ⊕ Fin T)} (hG : X.encD row ≤ G) :
    ∃ F : OriginalInterval G (dummies α T) (A.map .inl) (S.map .inl) (E.map .inl),
      F.digraph = X.encD row := by
  let i : α ↪ α ⊕ Fin T := .inl
  let R : α ⊕ Fin T → α ⊕ Fin T → Prop := fun u v => ∃ x y, u = .inl x ∧ v = .inl y ∧
    (Gd.Adj x y ∨ (x, y) ∈ X.Fict)
  let m : List α ↪ List (α ⊕ Fin T) := ⟨List.map Sum.inl, List.map_injective_iff.mpr Sum.inl_injective⟩
  let P' := X.P.map m
  have hmem {q : List (α ⊕ Fin T)} (hq : q ∈ P') : ∃ p ∈ X.P, p.map Sum.inl = q := mem_map.mp hq
  have hP : IsPathSys R P' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := hmem hq
      rw [List.length_map]
      exact X.sys.len p hp
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := hmem hq
      exact (X.sys.nodup p hp).map Sum.inl_injective
    · intro q hq q' hq' hne v hv hv'
      obtain ⟨p, hp, rfl⟩ := hmem hq
      obtain ⟨p', hp', rfl⟩ := hmem hq'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hv'
      rw [Sum.inl_injective hxy] at hy
      exact X.sys.disj p hp p' hp' (fun h => hne (by rw [h])) x hx hy
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := hmem hq
      rw [List.isChain_map]
      exact (X.sys.chain p hp).imp fun x y h => ⟨x, y, rfl, rfl, h⟩
  have hcons (u v : α ⊕ Fin T) : (∃ q ∈ P', [u, v] <:+: q) ↔
      ∃ x y, u = .inl x ∧ v = .inl y ∧ X.cons x y := by
    constructor
    · rintro ⟨q, hq, h⟩
      obtain ⟨p, hp, rfl⟩ := hmem hq
      obtain ⟨l, hl, he⟩ := List.infix_map_iff.mp h
      match l, he with
      | [x, y], he =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
        exact ⟨x, y, he.1, he.2, p, hp, hl⟩
    · rintro ⟨x, y, rfl, rfl, p, hp, h⟩
      exact ⟨p.map Sum.inl, mem_map_of_mem m hp, h.map Sum.inl⟩
  have hAZ : Disjoint (A.map i) (dummies α T) := by
    rw [disjoint_left]
    intro u hu hz
    obtain ⟨x, _, rfl⟩ := mem_map.mp hu
    obtain ⟨k, hk⟩ := (mem_dummies _).mp hz
    exact Sum.inl_ne_inr hk
  have hep (p : Bool × ↥(dummies α T)) : rowEndpoint row p ∈ A.map i \ (S.map i ∪ E.map i) := by
    have h₁ := X.cons_mem (hr.cons (dummySlot p.2))
    have h₂ := hr.avoid (dummySlot p.2)
    rw [← map_union, ← Finset.map_sdiff]
    unfold rowEndpoint
    split_ifs
    · exact mem_map_of_mem i (mem_sdiff.mpr ⟨h₁.2, h₂.2⟩)
    · exact mem_map_of_mem i (mem_sdiff.mpr ⟨h₁.1, h₂.1⟩)
  have hz (k : Fin T) : ∃ z : ↥(dummies α T), dummySlot z = k := by
    let z : ↥(dummies α T) := ⟨.inr k, (mem_dummies _).mpr ⟨k, rfl⟩⟩
    exact ⟨z, (Sum.inr_injective (dummySlot_spec z)).symm⟩
  have henc : encArcs P' (dummies α T) (rowEndpoint row) = X.encD row := by
    ext u v
    change ((∃ q ∈ P', [u, v] <:+: q) ∧ ¬ ∃ z, _) ∨ _ ∨ _ ↔ _
    rw [hcons]
    simp only [rowEndpoint, ite_true, Bool.false_eq_true, ite_false]
    rcases u with x | k <;> rcases v with y | l
    · constructor
      · rintro (⟨⟨x', y', hx, hy, h⟩, hn⟩ | ⟨z, _, h⟩ | ⟨z, h, _⟩)
        · cases hx
          cases hy
          refine ⟨h, fun k hk => hn ?_⟩
          obtain ⟨z, rfl⟩ := hz k
          exact ⟨z, by rw [hk], by rw [hk]⟩
        · rw [dummySlot_spec z] at h
          exact (Sum.inr_ne_inl h).elim
        · rw [dummySlot_spec z] at h
          exact (Sum.inr_ne_inl h).elim
      · rintro ⟨h, hn⟩
        refine Or.inl ⟨⟨x, y, rfl, rfl, h⟩, ?_⟩
        rintro ⟨z, h₁, h₂⟩
        exact hn (dummySlot z) (Prod.ext (Sum.inl_injective h₁) (Sum.inl_injective h₂))
    · constructor
      · rintro (⟨⟨x', y', _, hy, _⟩, _⟩ | ⟨z, h, h'⟩ | ⟨z, h, h'⟩)
        · exact (Sum.inr_ne_inl hy).elim
        · rw [dummySlot_spec z, Sum.inr.injEq] at h'
          subst h'
          exact (Sum.inl_injective h).symm
        · exact (Sum.inl_ne_inr h').elim
      · intro h
        obtain ⟨z, rfl⟩ := hz l
        exact Or.inr (Or.inl ⟨z, congrArg Sum.inl (Eq.symm h), dummySlot_spec z⟩)
    · constructor
      · rintro (⟨⟨x', y', hx, _, _⟩, _⟩ | ⟨z, h, h'⟩ | ⟨z, h, h'⟩)
        · exact (Sum.inr_ne_inl hx).elim
        · exact (Sum.inl_ne_inr h).elim
        · rw [dummySlot_spec z, Sum.inr.injEq] at h
          subst h
          exact (Sum.inl_injective h').symm
      · intro h
        obtain ⟨z, rfl⟩ := hz k
        exact Or.inr (Or.inr ⟨z, dummySlot_spec z, congrArg Sum.inl (Eq.symm h)⟩)
    · constructor
      · rintro (⟨⟨x', y', hx, _, _⟩, _⟩ | ⟨z, h, h'⟩ | ⟨z, h, h'⟩)
        · exact (Sum.inr_ne_inl hx).elim
        · exact (Sum.inl_ne_inr h).elim
        · exact (Sum.inl_ne_inr h').elim
      · exact fun h => (h : False).elim
  have hcm : #P' = #X.P := card_map _
  obtain ⟨F, hF⟩ := exists_originalInterval_of_pathSys hP (dummies α T) (A.map i) (S.map i)
    (E.map i) (by
      intro q hq a ha
      obtain ⟨p, hp, rfl⟩ := hmem hq
      rw [List.head?_map] at ha
      obtain ⟨x, hx, rfl⟩ := Option.mem_map.mp ha
      exact mem_map_of_mem i (X.head p hp x hx)) (by
      intro q hq a ha
      obtain ⟨p, hp, rfl⟩ := hmem hq
      rw [List.getLast?_map] at ha
      obtain ⟨x, hx, rfl⟩ := Option.mem_map.mp ha
      exact mem_map_of_mem i (X.last p hp x hx))
    (by rw [card_map, hcm, X.cardS]) (by rw [card_map, hcm, X.cardE]) (by
      intro v
      constructor
      · rintro ⟨q, hq, hv⟩
        obtain ⟨p, hp, rfl⟩ := hmem hq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
        exact mem_map_of_mem i ((X.cover x).mp ⟨p, hp, hx⟩)
      · intro hv
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
        obtain ⟨p, hp, hxp⟩ := (X.cover x).mpr hx
        exact ⟨p.map Sum.inl, mem_map_of_mem m hp, List.mem_map_of_mem hxp⟩)
    hAZ (rowEndpoint row) hep
    (rowEndpoint_injective row (fun k => X.cons_ne (hr.cons k)) hr.disj)
    (fun z => (hcons _ _).mpr ⟨_, _, by simp [rowEndpoint], by simp [rowEndpoint],
      hr.cons (dummySlot z)⟩)
    (G := G) (by rw [henc]; exact hG)
  exact ⟨F, hF.trans henc⟩

end FixSys

end CKLOT
