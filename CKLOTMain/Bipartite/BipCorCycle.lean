/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipLemma444Aux
public import CKLOTTwoCliques.TwoCliques.BridgeCycAdj
public import CKLOTMain.Bipartite.BipSub

@[expose] public section

/-!
# One Hamilton cycle of Corollary 4.5.4

`exists_undirected_cycle`: a directed Hamilton cycle `τ` of the clustered vertices that follows a
balanced exceptional path system in starred form becomes a Hamilton cycle of the whole vertex set:
the fictive edges are replaced by the balanced exceptional system `J` (Proposition 4.4.2). Its edges
are the non-fictive arcs of `τ` and the edges of `J`.
-/

namespace CKLOT

open Finset

variable {V : Type*}

/-- A single-cycle permutation as a cyclic list starting with a given path. -/
theorem exists_cycle_list {α : Type*} [Fintype α] (τ : Equiv.Perm α) (hτ : ∀ x y, τ.SameCycle x y)
    {a : α} {P : List α} (hch : (a :: P).IsChain fun x y => τ x = y) (hnd : (a :: P).Nodup) :
    ∃ Rest : List α, (a :: P ++ Rest).Nodup ∧ (∀ v, v ∈ a :: P ++ Rest) ∧
      CycChain (fun x y => τ x = y) (a :: P ++ Rest) := by
  classical
  let N := Fintype.card α
  have hon : τ.IsCycleOn ((univ : Finset α) : Set α) :=
    ⟨by simpa using τ.bijective, fun x _ y _ => hτ x y⟩
  let L := (List.range N).map fun i => (τ ^ i) a
  have hLall (v : α) : v ∈ L := by
    obtain ⟨n, hn, hv⟩ := hon.exists_pow_eq (mem_univ a) (mem_univ v)
    exact List.mem_map.mpr ⟨n, List.mem_range.mpr hn, hv⟩
  have hLlen : L.length = N := by simp [L]
  have hLnd : L.Nodup := by
    have h₁ : L.toFinset = univ := by
      ext v
      simp only [List.mem_toFinset, mem_univ, iff_true]
      exact hLall v
    have h₂ : Multiset.toFinset (L : Multiset α) = univ := h₁
    apply Multiset.coe_nodup.mp
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, h₂, card_univ, Multiset.coe_card, hLlen]
  have hpow : ∀ (Q : List α) (b : α), (b :: Q).IsChain (fun x y => τ x = y) →
      ∀ i (hi : i < (b :: Q).length), (b :: Q)[i] = (τ ^ i) b := by
    intro Q
    induction Q with
    | nil =>
      intro b _ i hi
      have : i = 0 := by simpa using hi
      subst this
      simp
    | cons c Q ih =>
      intro b h i hi
      rw [List.isChain_cons_cons] at h
      rcases i with _ | i
      · simp
      · have := ih c h.2 i (by simpa using hi)
        rw [List.getElem_cons_succ, this, ← h.1, pow_succ, Equiv.Perm.mul_apply]
  have hPlen : (a :: P).length ≤ N := hnd.length_le_card
  have hpre : a :: P = L.take (a :: P).length := by
    apply List.ext_getElem
    · rw [List.length_take, hLlen]
      omega
    · intro i h₁ h₂
      rw [hpow P a hch i h₁, List.getElem_take]
      simp [L]
  refine ⟨L.drop (a :: P).length, ?_⟩
  have hL : a :: P ++ L.drop (a :: P).length = L := by
    conv_lhs => rw [hpre]
    rw [← hpre]
    conv_lhs => lhs; rw [hpre]
    exact List.take_append_drop _ _
  rw [hL]
  refine ⟨hLnd, hLall, ?_⟩
  rw [cycChain_iff_get]
  intro i
  have hi : i.val < N := by have := i.isLt; omega
  have hget (j : Fin L.length) : L.get j = (τ ^ j.val) a := by simp [L]
  rw [hget, hget, val_finRotate]
  split_ifs with h
  · rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have h₁ : i.val + 1 = #(univ : Finset α) := by
      rw [card_univ]
      omega
    rw [h₁, hon.pow_card_apply (mem_univ a)]
    rfl
  · rw [← Equiv.Perm.mul_apply, ← pow_succ']

variable [Fintype V] [DecidableEq V] {K L : ℕ} [NeZero K]

/-- A pair of a segment starts at its fictive tail. -/
theorem seg_infix {S : List (Seg V)} {s : Seg V} (hs : s ∈ S) : [s.x, s.y] <:+: segL S := by
  have h : s.list <:+: segL S := List.infix_of_mem_flatten (List.mem_map_of_mem hs)
  exact (List.prefix_append [s.x, s.y] s.W).isInfix.trans h

theorem pair_mem_dropLast {α : Type*} {u v : α} {l : List α} (h : [u, v] <:+: l) :
    u ∈ l.dropLast := by
  obtain ⟨A, C, rfl⟩ := h
  rw [List.append_assoc, List.dropLast_append_of_ne_nil (by simp)]
  refine List.mem_append_right _ ?_
  rw [List.cons_append, List.dropLast_cons_of_ne_nil (by simp)]
  exact List.mem_cons_self

/-- The non-fictive arcs of a directed Hamilton cycle and the edges of `J` form a Hamilton cycle. -/
theorem exists_undirected_cycle {Gd : V → V → Prop} {H : SimpleGraph V} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin L → Finset V} {ε₀ : ℝ} {h : Fin L}
    {s len N : ℕ} {J : Finset (List V)} {Lab : List (JSkel V)} {U : List V} {S : List (Seg V)}
    {Ps : Finset (List V)} {B : Finset V} (hBdef : B = clusterUnion Acl ∪ clusterUnion Bcl)
    (hpart : IsPart4 (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀)
    (hB : IsBEPS Gd A₀ B₀ Acl Bcl Asub Bsub ε₀ h s len N J Lab U S Ps)
    (hJH : IsPathSys H.Adj J)
    (τ : Equiv.Perm ↥B) (hτ : ∀ x y, τ.SameCycle x y)
    (hfol : ∀ x y : ↥B,
      (∃ p ∈ insert (U ++ segL S) Ps, [x.val, y.val] <:+: p) → τ x = y)
    (hmem : ∀ p ∈ insert (U ++ segL S) Ps, ∀ v ∈ p, v ∈ B) :
    ∃ C : List V, C.Nodup ∧ (∀ v, v ∈ C) ∧
      CycChain (fun u v => (∃ x y, (x.val = u ∧ y.val = v ∨ x.val = v ∧ y.val = u) ∧ τ x = y ∧
        (x.val, y.val) ∉ jstar Lab) ∨ psAdj J u v) C ∧
      ∀ p ∈ J, p <:+: C ∨ p.reverse <:+: C := by
  set P₁ := U ++ segL S with hP₁
  have hP₁m : P₁ ∈ insert P₁ Ps := mem_insert_self _ _
  have hnd : P₁.Nodup := hB.sps.sys.nodup _ hP₁m
  have hlen : 2 ≤ P₁.length := hB.sps.sys.len _ hP₁m
  -- arcs that are not fictive
  let R : V → V → Prop := fun u v => ∃ x y : ↥B, x.val = u ∧ y.val = v ∧ τ x = y ∧
    (x.val, y.val) ∉ jstar Lab
  have hRne {u v : V} (huv : R u v) : u ≠ v := by
    rintro rfl
    obtain ⟨x, y, hx, hy, hxy, -⟩ := huv
    have hxy' : τ x = x := hxy.trans (Subtype.ext (hy.trans hx.symm))
    have hall (z : ↥B) : z = x := by
      obtain ⟨n, hn⟩ := hτ x z
      rw [← hn]
      exact (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hxy' n)
    match P₁, hlen, hnd, hmem P₁ hP₁m with
    | a :: b :: P, _, hnd, hm =>
      have h₁ := hall ⟨a, hm a (by simp)⟩
      have h₂ := hall ⟨b, hm b (by simp)⟩
      have : a = b := congrArg Subtype.val (h₁.trans h₂.symm)
      simp [this] at hnd
  have hfict {u v : V} (huv : (u, v) ∈ jstar Lab) : ∃ t ∈ S, t.x = u ∧ t.y = v := by
    rw [← hB.hS] at huv
    obtain ⟨t, ht, he⟩ := List.mem_map.mp huv
    exact ⟨t, ht, congrArg Prod.fst he, congrArg Prod.snd he⟩
  -- a pair of the system whose tail is not a fictive tail is not fictive
  have hreal {u v : V} (hp : ∃ p ∈ insert P₁ Ps, [u, v] <:+: p) (hu : ∀ t ∈ S, t.x ≠ u) : R u v := by
    obtain ⟨p, hp, hi⟩ := hp
    have h₁ := hmem p hp u (hi.subset (by simp))
    have h₂ := hmem p hp v (hi.subset (by simp))
    refine ⟨⟨u, h₁⟩, ⟨v, h₂⟩, rfl, rfl, hfol _ _ ⟨p, hp, hi⟩, fun hf => ?_⟩
    obtain ⟨t, ht, he, -⟩ := hfict hf
    exact hu t ht he
  have hsegnd : (segL S).Nodup := (List.nodup_append.mp hnd).2.1
  have hxseg {t : Seg V} (ht : t ∈ S) : t.x ∈ segL S := (seg_infix ht).subset (by simp)
  have hUx {u : V} (hu : u ∈ U) : ∀ t ∈ S, t.x ≠ u := by
    intro t ht he
    exact (List.nodup_append.mp hnd).2.2 u hu t.x (hxseg ht) he.symm
  have htlx {t : Seg V} (ht : t ∈ S) {u : V} (hu : u ∈ t.tl) : ∀ t' ∈ S, t'.x ≠ u := by
    intro t' ht' he
    obtain ⟨S₁, S₂, rfl⟩ := List.append_of_mem ht
    have hs : segL (S₁ ++ t :: S₂) = segL S₁ ++ ((t.x :: t.tl) ++ segL S₂) := by
      rw [segL_append, show t :: S₂ = [t] ++ S₂ from rfl, segL_append]
      simp [segL, Seg.list, Seg.tl]
    rw [hs] at hsegnd
    obtain ⟨-, h₂, h₃⟩ := List.nodup_append.mp hsegnd
    obtain ⟨h₄, -, h₅⟩ := List.nodup_append.mp h₂
    rcases List.mem_append.mp ht' with h₁ | h₁
    · exact h₃ t'.x ((seg_infix h₁).subset (by simp)) u
        (List.mem_append_left _ (List.mem_cons_of_mem _ hu)) he
    · rcases List.mem_cons.mp h₁ with rfl | h₁
      · exact (List.nodup_cons.mp h₄).1 (he ▸ hu)
      · exact h₅ u (List.mem_cons_of_mem _ hu) t'.x ((seg_infix h₁).subset (by simp)) he.symm
  let G : SimpleGraph V := ⟨fun u v => R u v ∨ R v u, ⟨fun u v h => h.symm⟩,
    ⟨fun u h => h.elim (fun h => hRne h rfl) (fun h => hRne h rfl)⟩⟩
  have hinS {t : Seg V} (ht : t ∈ S) : t.list <:+: P₁ :=
    (List.infix_of_mem_flatten (List.mem_map_of_mem ht)).trans (List.suffix_append U _).isInfix
  have htlin {t : Seg V} (ht : t ∈ S) : t.tl <:+: P₁ :=
    (List.suffix_cons t.x t.tl).isInfix.trans (hinS ht)
  have hB' : IsBEPS R A₀ B₀ Acl Bcl Asub Bsub ε₀ h s len N J Lab U S Ps := by
    refine ⟨hB.bes, hB.label, hB.hS, hB.notMem, ?_, ?_, ?_, ?_, ?_, hB.avoid⟩
    · have hs := hB.sps
      refine ⟨hs.card, ⟨hs.sys.len, hs.sys.nodup, hs.sys.disj, fun p hp => ?_⟩, hs.head, hs.last,
        hs.fict_in, hs.fict_match, hs.fict_avoid, hs.verts⟩
      apply chain_of_pairs
      intro u v hi
      have h₁ := hmem p hp u (hi.subset (by simp))
      have h₂ := hmem p hp v (hi.subset (by simp))
      by_cases hf : (u, v) ∈ jstar Lab
      · exact Or.inr (List.mem_toFinset.mpr hf)
      · exact Or.inl ⟨⟨u, h₁⟩, ⟨v, h₂⟩, rfl, rfl, hfol _ _ ⟨p, hp, hi⟩, hf⟩
    · apply chain_of_pairs
      intro u v hi
      have hin : U ++ (S.head?.map Seg.x).toList <:+: P₁ := by
        cases S with
        | nil => simp [hP₁, segL]
        | cons t S =>
          refine ⟨[], t.tl ++ segL S, ?_⟩
          simp [hP₁, segL, Seg.list, Seg.tl]
      refine hreal ⟨P₁, hP₁m, hi.trans hin⟩ ?_
      have hu : u ∈ U := by
        have := pair_mem_dropLast hi
        cases S with
        | nil =>
          exact List.mem_of_mem_dropLast (by simpa using this)
        | cons t S => simpa using this
      exact hUx hu
    · intro t ht
      apply chain_of_pairs
      intro u v hi
      exact hreal ⟨P₁, hP₁m, hi.trans (htlin ht)⟩ (htlx ht (hi.subset (by simp)))
    · apply chain_of_pairs
      intro t t' hi
      have ht : t ∈ S := hi.subset (by simp)
      refine hreal ⟨P₁, hP₁m, ?_⟩ (htlx ht (List.getLast_mem _))
      obtain ⟨S₁, S₂, hS⟩ := hi
      have h₁ : segL [t, t'] <:+: P₁ := by
        rw [hP₁, ← hS, segL_append, segL_append]
        exact ((List.suffix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix).trans
          (List.suffix_append _ _).isInfix
      refine List.IsInfix.trans ?_ h₁
      have h₂ : t.tl = t.tl.dropLast ++ [t.last] := (List.dropLast_append_getLast _).symm
      refine ⟨t.x :: t.tl.dropLast, t'.tl ++ [], ?_⟩
      have h₃ : segL [t, t'] = t.x :: (t.tl ++ (t'.x :: t'.tl)) := by simp [segL, Seg.list, Seg.tl]
      rw [h₃]
      conv_rhs => rw [h₂]
      simp
    · intro p hp
      apply chain_of_pairs
      intro u v hi
      refine hreal ⟨p, mem_insert_of_mem hp, hi⟩ ?_
      intro t ht he
      have hne : P₁ ≠ p := fun h => hB.notMem (by rw [← h] at hp; exact hp)
      exact hB.sps.sys.disj _ hP₁m p (mem_insert_of_mem hp) hne t.x ((hinS ht).subset (by simp [Seg.list]))
        (he ▸ hi.subset (by simp))
  -- the cyclic list
  have hmap := map_subL (hmem P₁ hP₁m)
  obtain ⟨a, Q, hQ⟩ : ∃ a Q, subL B P₁ = a :: Q := by
    cases h0 : subL B P₁ with
    | nil =>
      rw [h0] at hmap
      rw [← hmap] at hlen
      simp at hlen
    | cons a Q => exact ⟨a, Q, rfl⟩
  have hch : (a :: Q).IsChain fun x y => τ x = y := by
    rw [← hQ]
    apply chain_of_pairs
    intro x y hi
    exact hfol x y ⟨P₁, hP₁m, (infix_subL (hmem P₁ hP₁m) x y).mp hi⟩
  have hQnd : (a :: Q).Nodup := by
    rw [← hQ]
    rw [← hmap] at hnd
    exact hnd.of_map _
  obtain ⟨Rest, hR₁, hR₂, hR₃⟩ := exists_cycle_list τ hτ hch hQnd
  rw [hQ] at hmap
  have hlist : (a :: Q ++ Rest).map Subtype.val = P₁ ++ Rest.map Subtype.val := by
    rw [List.map_append, hmap]
  have hnd' : (P₁ ++ Rest.map Subtype.val).Nodup := by
    rw [← hlist]
    exact hR₁.map Subtype.val_injective
  obtain ⟨C, hC₁, hC₂, hC₃, hC₄⟩ := prop_4_4_2 (G := G) (fun _ _ h => Or.inl h) hpart hB' hJH
    (Rest.map Subtype.val) hnd' (fun v => by
      change v ∈ P₁ ++ _ ↔ _
      rw [← hlist, ← hBdef]
      constructor
      · intro hv
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
        exact x.prop
      · exact fun hv => List.mem_map.mpr ⟨⟨v, hv⟩, hR₂ _, rfl⟩) (by
      intro z₁ hz₁ z₂ hz₂
      change z₁ ∈ P₁.head? at hz₁
      change z₂ ∈ P₁.getLast? at hz₂
      have hz₁' : z₁ = a.val := by
        rw [← hmap] at hz₁
        simpa using hz₁.symm
      obtain ⟨P', hP'⟩ : ∃ P', P₁ = P' ++ [z₂] := List.getLast?_eq_some_iff.mp hz₂
      have hch' : (P' ++ (z₂ :: (Rest.map Subtype.val ++ [z₁]))).IsChain fun u v =>
          ∃ x y : ↥B, x.val = u ∧ y.val = v ∧ τ x = y := by
        have h₁ : (P' ++ (z₂ :: (Rest.map Subtype.val ++ [z₁]))) =
            ((a :: Q ++ Rest) ++ (a :: Q ++ Rest).take 1).map Subtype.val := by
          rw [List.map_append, hlist, hP', hz₁']
          simp
        rw [h₁, List.isChain_map]
        exact (show ((a :: Q ++ Rest) ++ (a :: Q ++ Rest).take 1).IsChain _ from hR₃).imp
          fun x y h => ⟨x, y, rfl, rfl, h⟩
      have hch₂ := (List.isChain_append.mp hch').2.1
      apply chain_of_pairs
      intro u v hi
      obtain ⟨x, y, rfl, rfl, hxy⟩ : ∃ x y : ↥B, x.val = u ∧ y.val = v ∧ τ x = y := by
        have := hch₂.infix hi
        simpa using this
      refine Or.inl ⟨x, y, rfl, rfl, hxy, fun hf => ?_⟩
      obtain ⟨t, ht, htx, -⟩ := hfict hf
      have hx := pair_mem_dropLast hi
      rw [← List.cons_append, List.dropLast_concat] at hx
      have hxP : x.val ∈ P₁ := (hinS ht).subset (by rw [← htx]; simp [Seg.list])
      rcases List.mem_cons.mp hx with hx | hx
      · have h₁ : [t.x, t.y] <:+: P' ++ [z₂] := by
          rw [← hP']
          exact (seg_infix ht).trans (List.suffix_append U _).isInfix
        have h₂ := pair_mem_dropLast h₁
        rw [List.dropLast_concat] at h₂
        rw [hP'] at hnd
        exact (List.nodup_append.mp hnd).2.2 _ h₂ z₂ (by simp) (htx.trans hx)
      · exact (List.nodup_append.mp hnd').2.2 _ hxP _ hx rfl)
  refine ⟨C, hC₁, hC₂, ?_, hC₄⟩
  unfold CycChain at hC₃ ⊢
  refine hC₃.imp fun u v h => h.imp ?_ id
  rintro (⟨x, y, hx, hy, h₁, h₂⟩ | ⟨x, y, hx, hy, h₁, h₂⟩)
  · exact ⟨x, y, Or.inl ⟨hx, hy⟩, h₁, h₂⟩
  · exact ⟨x, y, Or.inr ⟨hx, hy⟩, h₁, h₂⟩

end CKLOT
