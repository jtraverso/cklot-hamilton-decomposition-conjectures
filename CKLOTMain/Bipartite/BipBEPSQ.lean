/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipBEPSRows

/-!
# Lemma 4.4.3: the path system `Q`

`exists_Q`: in the abstract greedy setting (`GHyp`), given the fictive pairs `E = J*` with the
interior positions `tx e`, `ty e` of their ends, there are

* the directed path `P*₁,dir = U ++ segL S` (memoir: `z' w₁ x₁ y₁ z₁ w₂ … y_{s'} z_{s'}` followed by
  the path `P''` through the remaining positions), with skeleton `T1 = T0 ++ Z` where
  `T0 = [tx e₁, ty e₁, tx e₂, …]` and `Z` lists the interior positions not in `T0`;
* the further paths `Xs` (memoir: `P^k_r`), one for each skeleton of `XT len T1`;

all vertex-disjoint, every vertex in the cluster of its position.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- `T0 = [tx e₁, ty e₁, tx e₂, ty e₂, …]`. -/
def T0of (tx ty : V × V → ℕ) (E : List (V × V)) : List ℕ := E.flatMap fun e => [tx e, ty e]

/-- `T1 = T0 ++ Z`, `Z` = interior positions not in `T0`. -/
def T1of (len : ℕ) (tx ty : V × V → ℕ) (E : List (V × V)) : List ℕ :=
  T0of tx ty E ++ (intP len).filter fun t => t ∉ T0of tx ty E

theorem sum_length_of_forall₂ {α β : Type*} {f : β → ℕ} :
    ∀ {Xs : List (List α)} {XT : List β}, List.Forall₂ (fun p T => p.length = f T) Xs XT →
      (Xs.map List.length).sum = (XT.map f).sum
  | [], [], _ => rfl
  | _ :: _, _ :: _, List.Forall₂.cons h hs => by
    simp only [List.map_cons, List.sum_cons, h, sum_length_of_forall₂ hs]

theorem card_toFinset_flatten_le {α : Type*} [DecidableEq α] (Xs : List (List α)) :
    #Xs.flatten.toFinset ≤ (Xs.map List.length).sum := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_flatten]

variable {G : V → V → Prop} {cl : Bool × ℕ → Finset V} {AS BS : Finset V} {len Th Ar : ℕ}

theorem mem_BS_of_forall₂ (hG : GHyp G cl AS BS len Th Ar) {nb : V} {Tl : List V}
    {Ps : List (ℕ × ℕ)} (hPs : ∀ q ∈ Ps, q.1 < len ∧ q.2 ≤ len)
    (h : List.Forall₂ (fun v p => v ∈ cl p) (nb :: Tl) (prP Ps)) : nb ∈ BS := by
  rcases Ps with _ | ⟨q, Ps⟩
  · simp [prP] at h
  · rw [prP_cons] at h
    cases h with
    | cons h1 _ => exact hG.subB _ (hPs q List.mem_cons_self).1 h1

theorem map_diag_T0of (tx ty : V × V → ℕ) (E : List (V × V)) :
    (T0of tx ty E).map (fun t => (t, t)) = E.flatMap fun e => [(tx e, tx e), (ty e, ty e)] := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [T0of, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]; rfl

/-- **The path system `Q`** of the memoir's proof of Lemma 4.4.3. -/
theorem exists_Q (hG : GHyp G cl AS BS len Th Ar) (hlen : 1 ≤ len) (tx ty : V × V → ℕ)
    (E : List (V × V))
    (hE : ∀ e ∈ E, e.1 ∈ cl (true, tx e) ∧ e.2 ∈ cl (false, ty e) ∧ 1 ≤ tx e ∧ tx e < len ∧
      1 ≤ ty e ∧ ty e < len)
    (h1 : (E.map Prod.fst).Nodup) (h2 : (E.map Prod.snd).Nodup)
    (h12 : ∀ e ∈ E, ∀ e' ∈ E, e.1 ≠ e'.2)
    (hTh : (2 * len + 8) * (2 * E.length + 1) ≤ Th) :
    ∃ (U : List V) (S : List (Seg V)) (Xs : List (List V)),
      S.map Seg.pair = E ∧ (U ++ (S.head?.map Seg.x).toList).IsChain G ∧
      (∀ t ∈ S, t.tl.IsChain G) ∧ S.IsChain (fun t t' => G t.last t'.x) ∧
      List.Forall₂ (fun v p => v ∈ cl p) (U ++ segL S) (skP len (T1of len tx ty E)) ∧
      List.Forall₂ (fun p T => List.Forall₂ (fun v p => v ∈ cl p) p (skP len T) ∧ p.IsChain G)
        Xs (XT len (T1of len tx ty E)) ∧
      ((U ++ segL S) :: Xs).flatten.Nodup := by
  set T0 := T0of tx ty E with hT0
  set Zl := (intP len).filter fun t => t ∉ T0 with hZl
  set T1 := T1of len tx ty E with hT1
  have hT1' : T1 = T0 ++ Zl := rfl
  have hT0len : T0.length = 2 * E.length := length_flatMap_two _ _ E
  have hZnd : Zl.Nodup := (nodup_intP len).filter _
  have hZlen : Zl.length ≤ len :=
    (List.length_filter_le _ _).trans (by rw [length_intP]; omega)
  have hT0int : ∀ t ∈ T0, 1 ≤ t ∧ t < len := by
    intro t ht
    simp only [hT0, T0of, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨e, he, rfl | rfl⟩ := ht
    · exact ⟨(hE e he).2.2.1, (hE e he).2.2.2.1⟩
    · exact ⟨(hE e he).2.2.2.2.1, (hE e he).2.2.2.2.2⟩
  have hZint : ∀ t ∈ Zl, 1 ≤ t ∧ t < len := fun t ht => mem_intP.1 (List.mem_filter.1 ht).1
  have hT1int : ∀ t ∈ T1, 1 ≤ t ∧ t < len := by
    intro t ht
    rw [hT1', List.mem_append] at ht
    rcases ht with ht | ht
    · exact hT0int t ht
    · exact hZint t ht
  have hspr : ∀ T : List ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < len) →
      ∀ q ∈ sprP len T, q.1 < len ∧ q.2 ≤ len := by
    intro T hT q hq
    simp only [sprP, List.mem_append, List.mem_map, List.mem_singleton] at hq
    rcases hq with ⟨t, ht, rfl⟩ | rfl
    · exact ⟨(hT t ht).2, (hT t ht).2.le⟩
    · exact ⟨by omega, le_rfl⟩
  set XS := (XT len T1).map (sprP len) with hXS
  have hXSpos : ∀ Ps ∈ XS, ∀ q ∈ Ps, q.1 < len ∧ q.2 ≤ len := by
    intro Ps hPs
    rw [hXS, List.mem_map] at hPs
    obtain ⟨T, hT, rfl⟩ := hPs
    exact hspr T (mem_XT hT)
  have hsumXS : (XS.map fun Ps => 2 * Ps.length + 1).sum =
      ((XT len T1).map fun T => 2 * T.length + 3).sum := by
    rw [hXS, List.map_map]
    congr 1
    refine List.map_congr_left fun T _ => ?_
    simp [sprP]; ring
  -- the total length
  have htot : (2 * T1.length + 3) + ((XT len T1).map fun T => 2 * T.length + 3).sum ≤
      (2 * len + 7) * (T0.length + 1) := by
    have := length_flatten_QP (len := len) T0 Zl hZnd hZlen
    rw [List.length_flatten, QP, List.map_cons, List.sum_cons, List.map_map, length_skP] at this
    have he : (List.length ∘ skP len) = fun T => 2 * T.length + 3 := by
      funext T; simp [length_skP]
    rw [he] at this
    exact this
  have hT1len : T1.length = T0.length + Zl.length := by rw [hT1', List.length_append]
  -- conversion of the extras' format
  have hconvX : ∀ Xs : List (List V), List.Forall₂ (fun p Ps =>
      List.Forall₂ (fun v p => v ∈ cl p) p ((true, 0) :: prP Ps) ∧ p.IsChain G) Xs XS →
      List.Forall₂ (fun p T => List.Forall₂ (fun v p => v ∈ cl p) p (skP len T) ∧ p.IsChain G)
        Xs (XT len T1) := by
    intro Xs h
    rw [hXS, List.forall₂_map_right_iff] at h
    exact h
  have hlenX : ∀ Xs : List (List V), List.Forall₂ (fun p Ps =>
      List.Forall₂ (fun v p => v ∈ cl p) p ((true, 0) :: prP Ps) ∧ p.IsChain G) Xs XS →
      (Xs.map List.length).sum = ((XT len T1).map fun T => 2 * T.length + 3).sum := by
    intro Xs h
    rw [← hsumXS]
    refine sum_length_of_forall₂ (h.imp fun p Ps hp => ?_)
    rw [hp.1.length_eq, List.length_cons, length_prP]
  by_cases hEn : E = []
  · -- no fictive pairs: `P*₁` is a zigzag path like the others
    subst hEn
    obtain ⟨Ls, hL1, hL2, -⟩ := exists_extras hG (sprP len T1 :: XS) ∅
      (by
        intro Ps hPs
        rcases List.mem_cons.1 hPs with rfl | hPs
        · exact hspr T1 hT1int
        · exact hXSpos Ps hPs)
      (by
        rw [List.map_cons, List.sum_cons, hsumXS, card_empty]
        have : (sprP len T1).length = T1.length + 1 := by simp [sprP]
        rw [this]
        simp only [List.length_nil, mul_zero, zero_add, mul_one] at hTh hT0len
        nlinarith)
    obtain ⟨P, Xs, rfl⟩ : ∃ P Xs, Ls = P :: Xs := by
      cases hL1 with
      | cons _ _ => exact ⟨_, _, rfl⟩
    cases hL1 with
    | cons hP hXs =>
      refine ⟨P, [], Xs, rfl, by simpa using hP.2, by simp, List.isChain_nil, ?_, hconvX Xs hXs,
        by simpa [segL] using hL2⟩
      simpa [segL, skP] using hP.1
  · -- the general case
    set F₀ := (E.flatMap fun e => [e.1, e.2]).toFinset with hF₀
    have hF₀card : #F₀ ≤ 2 * E.length := by
      rw [hF₀]
      refine (List.toFinset_card_le _).trans ?_
      rw [length_flatMap_two]
    have hF₀mem : ∀ e ∈ E, e.1 ∈ F₀ ∧ e.2 ∈ F₀ := by
      intro e he
      simp only [hF₀, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false]
      exact ⟨⟨e, he, Or.inl rfl⟩, ⟨e, he, Or.inr rfl⟩⟩
    obtain ⟨Xs, hX1, hX2, hX3⟩ := exists_extras hG XS F₀ hXSpos (by
      rw [hsumXS]; nlinarith)
    have hXlen := hlenX Xs hX1
    set F₁ := F₀ ∪ Xs.flatten.toFinset with hF₁
    have hF₁card : #F₁ ≤ #F₀ + ((XT len T1).map fun T => 2 * T.length + 3).sum := by
      rw [hF₁, ← hXlen]
      exact (card_union_le _ _).trans (Nat.add_le_add_left (card_toFinset_flatten_le Xs) _)
    have hF₀₁ : F₀ ⊆ F₁ := fun v hv => mem_union_left _ hv
    have hX₁ : ∀ v ∈ Xs.flatten, v ∈ F₁ := fun v hv =>
      mem_union_right _ (List.mem_toFinset.2 hv)
    have hZslen : (sprP len Zl).length = Zl.length + 1 := by simp [sprP]
    -- `P*₁,dir`: `z' w₁` (a jointly chosen arc), the segments, and the zigzag tail through `Z`
    obtain ⟨z, w, S, pre, l, hS1, hS2, hS3, hl1, hz1, hzF, -, hzw, hwx, hS4, hS5, hS6, hS8⟩ :=
      exists_segs hG tx ty (sprP len Zl) (hspr Zl hZint) E none 0 F₁ hEn (Nat.zero_le _)
        (by simp)
        (fun e he => ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2.2.1, (hE e he).2.2.2.2.2,
          hF₀₁ (hF₀mem e he).1, hF₀₁ (hF₀mem e he).2⟩)
        h1 h2 h12 (by rw [hZslen]; rw [hT0len] at htot; nlinarith)
    have hUS : [z, w] ++ segL S = z :: (pre ++ l) := by
      rw [List.cons_append, List.singleton_append, hS2]
    obtain ⟨t₁, S', rfl⟩ : ∃ t₁ S', S = t₁ :: S' := by
      rcases S with _ | ⟨t₁, S'⟩
      · simp at hS1; exact absurd hS1 hEn
      · exact ⟨t₁, S', rfl⟩
    obtain ⟨e₁, E', rfl⟩ : ∃ e₁ E', E = e₁ :: E' := by
      rcases E with _ | ⟨e₁, E'⟩
      · exact absurd rfl hEn
      · exact ⟨e₁, E', rfl⟩
    have ht₁ : t₁.x = e₁.1 := by
      simp only [List.map_cons, List.cons.injEq] at hS1
      rw [← hS1.1]; rfl
    refine ⟨[z, w], t₁ :: S', Xs, hS1, ?_, hS4, hS5, ?_, hconvX Xs hX1, ?_⟩
    · simp only [List.head?_cons, Option.map_some, Option.toList_some, List.cons_append,
        List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hzw, by rw [ht₁]; exact hwx e₁ rfl⟩
    · rw [hUS, hT1', skP, sprP, List.map_append, List.append_assoc, map_diag_T0of, prP_append]
      exact List.Forall₂.cons hz1 (List.rel_append hS3 hl1)
    · rw [hUS, List.flatten_cons, List.nodup_append]
      refine ⟨hS6, hX2, ?_⟩
      intro a ha b hb hab
      subst hab
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hzF (hX₁ _ hb)
      · rcases hS8 a ha with ⟨e, he, rfl | rfl⟩ | ha'
        · exact hX3 _ hb (hF₀mem e he).1
        · exact hX3 _ hb (hF₀mem e he).2
        · exact ha' (hX₁ _ hb)

end CKLOT
