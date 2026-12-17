/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipBEPSCount

/-!
# Lemma 4.4.3: the greedy part

Abstract setting: positions `p : Bool × ℕ` with clusters `cl p` (`true` = `A`-side, `false` =
`B`-side), a relation `G` (the oriented bipartite graph), a bound `Th` on the forbidden sets and a
bound `Ar` above which two sets of consecutive clusters are joined by an arc (`GHyp`; in a
bi-scheme this is (BSch3') alone, i.e. superregularity: (BSch4') is not used).

* `card_filter_mem_eq_count`: for a duplicate-free list `l` whose entries lie in the clusters of a
  position list `ps` (`Forall₂`), the number of entries of `l` in `cl c` is `ps.count c`.
* `exists_zigzag`: a directed path `b₁ a₁ b₂ a₂ …` through prescribed pairs of positions, starting
  after a given `A`-vertex (or anywhere), avoiding a forbidden set; after `a₀` the pair `b a` is
  chosen jointly as an arc from `N⁺(a₀) ∖ F` to `A_{t'} ∖ F`.
* `exists_extras`: a family of such paths starting in `A_s` (the memoir's `P^k_r`).
* `exists_segs`: the path `z' w₁ x₁ y₁ z₁ w₂ … y_k z_k` of `P*₁,dir` followed by its tail, built
  backwards (memoir: `w_r ∈ B(x_r)`, `z_r ∈ A(y_r)`, `w_r x_r`, `y_r z_r`, `z_r w_{r+1}` edges);
  each pair `z_r w_{r+1}` is chosen jointly as an arc of a superregular pair, instead of picking
  `z_r` in the common neighbourhood of `y_r` and `w_{r+1}`.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

theorem exists_mem_not_mem_of_card_lt {X F : Finset V} (h : #F < #X) : ∃ v ∈ X, v ∉ F := by
  by_contra hc
  push_neg at hc
  exact absurd (card_le_card hc) (not_le.2 h)

/-- Entries of a duplicate-free list in a cluster, counted through the positions. -/
theorem card_filter_mem_eq_count {cl : Bool × ℕ → Finset V} {c : Bool × ℕ} :
    ∀ {l : List V} {ps : List (Bool × ℕ)}, l.Nodup → List.Forall₂ (fun v p => v ∈ cl p) l ps →
      (∀ p ∈ ps, p ≠ c → Disjoint (cl p) (cl c)) →
      #((cl c).filter fun v => v ∈ l) = ps.count c
  | [], [], _, _, _ => by simp
  | v :: l, p :: ps, hnd, List.Forall₂.cons hv hF, hd => by
    rw [List.nodup_cons] at hnd
    have ih := card_filter_mem_eq_count hnd.2 hF fun q hq => hd q (List.mem_cons_of_mem _ hq)
    have hsplit : (cl c).filter (fun w => w ∈ v :: l) =
        ((cl c).filter fun w => w = v) ∪ (cl c).filter fun w => w ∈ l := by
      ext w; simp [mem_filter, List.mem_cons, or_and_right, and_or_left]
    have hdisj : Disjoint ((cl c).filter fun w => w = v) ((cl c).filter fun w => w ∈ l) := by
      rw [disjoint_left]
      intro w hw hw'
      rw [mem_filter] at hw hw'
      exact hnd.1 (hw.2 ▸ hw'.2)
    rw [hsplit, card_union_of_disjoint hdisj, ih, List.count_cons]
    by_cases hpc : p = c
    · subst hpc
      have : (cl p).filter (fun w => w = v) = {v} := by
        ext w; simp only [mem_filter, mem_singleton]; constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨hv, rfl⟩
      rw [this, card_singleton]
      simp; omega
    · have : (cl c).filter (fun w => w = v) = ∅ := by
        ext w; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hw rfl
        exact disjoint_left.1 (hd p (List.mem_cons_self ..) hpc) hv hw
      rw [this, card_empty]
      simp [hpc]

theorem lt_card_filter_not_mem {X F : Finset V} {Ar : ℕ} (h : #F + Ar < #X) :
    Ar < #(X.filter fun v => v ∉ F) := by
  have h1 := card_filter_add_card_filter_not (s := X) (fun v => v ∈ F)
  have h2 : #(X.filter fun v => v ∈ F) ≤ #F := card_le_card fun v hv => (mem_filter.1 hv).2
  omega

/-- The greedy hypotheses: forbidden sets have size at most `Th`; the out- and in-neighbourhoods
and the clusters have more than `Th + Ar` vertices; and between any two sets of more than `Ar`
vertices of consecutive clusters there is an arc (in a bi-scheme: (BSch3'), superregularity).
No common neighbourhoods ((BSch4')) are needed: every connecting pair is chosen jointly as an
arc of a superregular pair. -/
structure GHyp (G : V → V → Prop) (cl : Bool × ℕ → Finset V) (AS BS : Finset V)
    (len Th Ar : ℕ) : Prop where
  subA : ∀ t ≤ len, cl (true, t) ⊆ AS
  subB : ∀ t < len, cl (false, t) ⊆ BS
  disj : Disjoint AS BS
  free : ∀ t ≤ len, Th + Ar < #(cl (true, t))
  outA : ∀ a ∈ AS, ∀ t < len, Th + Ar < #((cl (false, t)).filter fun b => G a b)
  outB : ∀ b ∈ BS, ∀ t ≤ len, Th + Ar < #((cl (true, t)).filter fun a => G b a)
  inA : ∀ a ∈ AS, ∀ t < len, Th + Ar < #((cl (false, t)).filter fun b => G b a)
  arcBA : ∀ t < len, ∀ t' ≤ len, ∀ X ⊆ cl (false, t), ∀ Y ⊆ cl (true, t'),
    Ar < #X → Ar < #Y → ∃ x ∈ X, ∃ y ∈ Y, G x y
  arcAB : ∀ t ≤ len, ∀ t' < len, ∀ X ⊆ cl (true, t), ∀ Y ⊆ cl (false, t'),
    Ar < #X → Ar < #Y → ∃ x ∈ X, ∃ y ∈ Y, G x y

variable {G : V → V → Prop} {cl : Bool × ℕ → Finset V} {AS BS : Finset V} {len Th Ar : ℕ}

/-- A zigzag path `b₁ a₁ … b_q a_q` through the pairs `Ps`, after `st` (if given). -/
theorem exists_zigzag (hG : GHyp G cl AS BS len Th Ar) :
    ∀ (Ps : List (ℕ × ℕ)) (st : Option V) (F : Finset V),
      (∀ q ∈ Ps, q.1 < len ∧ q.2 ≤ len) → (∀ a ∈ st, a ∈ AS ∧ a ∈ F) →
      #F + 2 * Ps.length ≤ Th →
      ∃ l : List V, List.Forall₂ (fun v p => v ∈ cl p) l (prP Ps) ∧
        (st.toList ++ l).IsChain G ∧ l.Nodup ∧ ∀ v ∈ l, v ∉ F
  | [], st, F, _, _, _ => ⟨[], by simp [prP], by cases st <;> simp, List.nodup_nil, by simp⟩
  | q :: Ps, st, F, hPs, hst, hF => by
    have hq := hPs q List.mem_cons_self
    rw [List.length_cons] at hF
    have hab : ∃ a ∈ cl (true, q.2), a ∉ F ∧ ∃ b ∈ cl (false, q.1), b ∉ F ∧
        (∀ a₀ ∈ st, G a₀ b) ∧ G b a := by
      cases st with
      | none =>
        obtain ⟨a, ha, haF⟩ := exists_mem_not_mem_of_card_lt (X := cl (true, q.2)) (F := F)
          (by have := hG.free q.2 hq.2; omega)
        obtain ⟨b, hb, hbF⟩ := exists_mem_not_mem_of_card_lt
          (X := (cl (false, q.1)).filter fun b => G b a) (F := F)
          (by have := hG.inA a (hG.subA q.2 hq.2 ha) q.1 hq.1; omega)
        rw [mem_filter] at hb
        exact ⟨a, ha, haF, b, hb.1, hbF, by simp, hb.2⟩
      | some a₀ =>
        have h0 := hst a₀ rfl
        -- joint choice: an arc `b → a` from `N⁺(a₀) ∩ B_t ∖ F` to `A_{t'} ∖ F`
        obtain ⟨b, hb, a, ha, hba⟩ := hG.arcBA q.1 hq.1 q.2 hq.2
          (((cl (false, q.1)).filter fun b => G a₀ b).filter fun v => v ∉ F)
          (fun v hv => (mem_filter.1 (mem_filter.1 hv).1).1)
          ((cl (true, q.2)).filter fun v => v ∉ F) (filter_subset _ _)
          (lt_card_filter_not_mem (by have := hG.outA a₀ h0.1 q.1 hq.1; omega))
          (lt_card_filter_not_mem (by have := hG.free q.2 hq.2; omega))
        rw [mem_filter, mem_filter] at hb
        rw [mem_filter] at ha
        refine ⟨a, ha.1, ha.2, b, hb.1.1, hb.2, ?_, hba⟩
        intro a₁ ha₁
        cases ha₁
        exact hb.1.2
    obtain ⟨a, ha, haF, b, hb, hbF0, hst', hba⟩ := hab
    have haA : a ∈ AS := hG.subA q.2 hq.2 ha
    have hins := card_insert_le a F
    have hbF : b ∉ insert a F := by
      rw [mem_insert, not_or]
      exact ⟨fun h => disjoint_left.1 hG.disj haA (h ▸ hG.subB q.1 hq.1 hb), hbF0⟩
    have hins2 := card_insert_le b (insert a F)
    obtain ⟨l, hl1, hl2, hl3, hl4⟩ := exists_zigzag hG Ps (some a) (insert b (insert a F))
      (fun q' hq' => hPs q' (List.mem_cons_of_mem _ hq'))
      (by
        intro a' ha'
        cases ha'
        exact ⟨haA, mem_insert_of_mem (mem_insert_self _ _)⟩)
      (by omega)
    refine ⟨b :: a :: l, ?_, ?_, ?_, ?_⟩
    · rw [prP_cons]
      exact List.Forall₂.cons hb (List.Forall₂.cons ha hl1)
    · simp only [Option.toList_some, List.singleton_append] at hl2
      cases st with
      | none => simpa [List.isChain_cons_cons] using ⟨hba, hl2⟩
      | some a₀ =>
        simp only [Option.toList_some, List.singleton_append, List.isChain_cons_cons]
        exact ⟨hst' a₀ rfl, hba, by simpa [List.isChain_cons_cons] using hl2⟩
    · have hba' : b ≠ a := fun h => hbF (h ▸ mem_insert_self _ _)
      have hbl : b ∉ l := fun h => hl4 b h (mem_insert_self _ _)
      have hal : a ∉ l := fun h => hl4 a h (mem_insert_of_mem (mem_insert_self _ _))
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hba', hbl⟩, hal, hl3⟩
    · intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · exact fun h => hbF (mem_insert_of_mem h)
      · exact haF
      · exact fun h => hl4 v hv (mem_insert_of_mem (mem_insert_of_mem h))

/-- A family of zigzag paths `a₀ b₁ a₁ …` starting in `cl (true, 0)`. -/
theorem exists_extras (hG : GHyp G cl AS BS len Th Ar) :
    ∀ (XS : List (List (ℕ × ℕ))) (F : Finset V),
      (∀ Ps ∈ XS, ∀ q ∈ Ps, q.1 < len ∧ q.2 ≤ len) →
      #F + (XS.map fun Ps => 2 * Ps.length + 1).sum ≤ Th →
      ∃ Ls : List (List V), List.Forall₂ (fun p Ps =>
          List.Forall₂ (fun v p => v ∈ cl p) p ((true, 0) :: prP Ps) ∧ p.IsChain G) Ls XS ∧
        Ls.flatten.Nodup ∧ ∀ v ∈ Ls.flatten, v ∉ F
  | [], F, _, _ => ⟨[], List.Forall₂.nil, by simp, by simp⟩
  | Ps :: XS, F, hXS, hF => by
    rw [List.map_cons, List.sum_cons] at hF
    obtain ⟨a, ha, haF⟩ := exists_mem_not_mem_of_card_lt (X := cl (true, 0)) (F := F)
      (by have := hG.free 0 (Nat.zero_le _); omega)
    have hins := card_insert_le a F
    obtain ⟨l, hl1, hl2, hl3, hl4⟩ := exists_zigzag hG Ps (some a) (insert a F)
      (hXS Ps List.mem_cons_self)
      (by intro a' ha'; cases ha'; exact ⟨hG.subA 0 (Nat.zero_le _) ha, mem_insert_self _ _⟩)
      (by omega)
    have hlen : l.length = 2 * Ps.length := by rw [hl1.length_eq, length_prP]
    set p := a :: l with hp
    have hpF : #(F ∪ p.toFinset) ≤ #F + (2 * Ps.length + 1) := by
      refine (card_union_le _ _).trans ?_
      have h1 := List.toFinset_card_le p
      have h2 : p.length = 2 * Ps.length + 1 := by rw [hp, List.length_cons, hlen]
      omega
    obtain ⟨Ls, hL1, hL2, hL3⟩ := exists_extras hG XS (F ∪ p.toFinset)
      (fun Ps' h => hXS Ps' (List.mem_cons_of_mem _ h)) (by omega)
    have hpnd : p.Nodup := by
      rw [hp, List.nodup_cons]
      exact ⟨fun h => hl4 a h (mem_insert_self _ _), hl3⟩
    refine ⟨p :: Ls, List.Forall₂.cons ⟨List.Forall₂.cons ha hl1, by
        simpa [hp] using hl2⟩ hL1, ?_, ?_⟩
    · rw [List.flatten_cons, List.nodup_append]
      refine ⟨hpnd, hL2, fun x hx y hy hxy => ?_⟩
      subst hxy
      exact hL3 x hy (mem_union_right _ (List.mem_toFinset.2 hx))
    · intro v hv
      rw [List.flatten_cons, List.mem_append] at hv
      rcases hv with hv | hv
      · rw [hp, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact haF
        · exact fun h => hl4 v hv (mem_insert_of_mem h)
      · exact fun h => hL3 v hv (mem_union_left _ h)

theorem length_flatMap_two {α β : Type*} (f g : α → β) :
    ∀ E : List α, (E.flatMap fun e => [f e, g e]).length = 2 * E.length
  | [] => rfl
  | e :: E => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_two f g E]
    simp; ring

/-- The path `z w₁ x₁ y₁ z₁ w₂ … x_k y_k z_k` of `P*₁,dir` followed by a zigzag path `l` through
`Zs`, built backwards: `z ∈ cl (true, t0)` (after `st`, if given), `w = w₁`, the segments
`⟨x_r, y_r, [z_r, w_{r+1}]⟩` and `⟨x_k, y_k, z_k :: l⟩`. Every pair `z_r w_{r+1}` (and `z w₁`) is
chosen *jointly* as an arc from `N⁺(y_r) ∩ A ∖ F` to `N⁻(x_{r+1}) ∩ B ∖ F` (instead of (BSch4');
the memoir picks `w_{r+1}` first and then `z_r` in a common neighbourhood, which needs
(BSch4')). -/
theorem exists_segs (hG : GHyp G cl AS BS len Th Ar) (tx ty : V × V → ℕ) (Zs : List (ℕ × ℕ))
    (hZs : ∀ q ∈ Zs, q.1 < len ∧ q.2 ≤ len) :
    ∀ (E : List (V × V)) (st : Option V) (t0 : ℕ) (F : Finset V), E ≠ [] → t0 ≤ len →
      (∀ b ∈ st, b ∈ BS ∧ b ∈ F) →
      (∀ e ∈ E, e.1 ∈ cl (true, tx e) ∧ e.2 ∈ cl (false, ty e) ∧ tx e < len ∧ ty e < len ∧
        e.1 ∈ F ∧ e.2 ∈ F) →
      (E.map Prod.fst).Nodup → (E.map Prod.snd).Nodup → (∀ e ∈ E, ∀ e' ∈ E, e.1 ≠ e'.2) →
      #F + 4 * E.length + 2 * Zs.length ≤ Th →
      ∃ (z w : V) (S : List (Seg V)) (pre l : List V),
        S.map Seg.pair = E ∧ w :: segL S = pre ++ l ∧
        List.Forall₂ (fun v p => v ∈ cl p) pre
          (prP (E.flatMap fun e => [(tx e, tx e), (ty e, ty e)])) ∧
        List.Forall₂ (fun v p => v ∈ cl p) l (prP Zs) ∧
        z ∈ cl (true, t0) ∧ z ∉ F ∧ (∀ b ∈ st, G b z) ∧ G z w ∧
        (∀ e ∈ E.head?, G w e.1) ∧ (∀ t ∈ S, t.tl.IsChain G) ∧
        S.IsChain (fun t t' => G t.last t'.x) ∧ (z :: (pre ++ l)).Nodup ∧
        ∀ v ∈ pre ++ l, (∃ e ∈ E, v = e.1 ∨ v = e.2) ∨ v ∉ F
  | [], _, _, _, h, _, _, _, _, _, _, _ => absurd rfl h
  | e :: E', st, t0, F, _, ht0, hst, hE, h1, h2, h12, hF => by
    obtain ⟨hx, hy, htx, hty, hxF, hyF⟩ := hE e List.mem_cons_self
    have hxA : e.1 ∈ AS := hG.subA _ htx.le hx
    have hyB : e.2 ∈ BS := hG.subB _ hty hy
    have hxy : e.1 ≠ e.2 := h12 e List.mem_cons_self e List.mem_cons_self
    rw [List.length_cons] at hF
    have hx1 : e.1 ∉ E'.map Prod.fst := (List.nodup_cons.1 (by simpa using h1)).1
    have hy2 : e.2 ∉ E'.map Prod.snd := (List.nodup_cons.1 (by simpa using h2)).1
    -- the joint choice of `z` and `w`
    have hzw : ∃ z ∈ cl (true, t0), z ∉ F ∧ (∀ b ∈ st, G b z) ∧
        ∃ w ∈ cl (false, tx e), w ∉ F ∧ G w e.1 ∧ G z w := by
      have hY : Ar < #(((cl (false, tx e)).filter fun b => G b e.1).filter fun v => v ∉ F) :=
        lt_card_filter_not_mem (by have := hG.inA e.1 hxA _ htx; omega)
      have hYs : (((cl (false, tx e)).filter fun b => G b e.1).filter fun v => v ∉ F) ⊆
          cl (false, tx e) := fun v hv => (mem_filter.1 (mem_filter.1 hv).1).1
      cases st with
      | none =>
        obtain ⟨z, hz, w, hw, hzw⟩ := hG.arcAB t0 ht0 (tx e) htx
          ((cl (true, t0)).filter fun v => v ∉ F) (filter_subset _ _) _ hYs
          (lt_card_filter_not_mem (by have := hG.free t0 ht0; omega)) hY
        rw [mem_filter] at hz
        rw [mem_filter, mem_filter] at hw
        exact ⟨z, hz.1, hz.2, by simp, w, hw.1.1, hw.2, hw.1.2, hzw⟩
      | some b₀ =>
        have h0 := hst b₀ rfl
        obtain ⟨z, hz, w, hw, hzw⟩ := hG.arcAB t0 ht0 (tx e) htx
          (((cl (true, t0)).filter fun a => G b₀ a).filter fun v => v ∉ F)
          (fun v hv => (mem_filter.1 (mem_filter.1 hv).1).1) _ hYs
          (lt_card_filter_not_mem (by have := hG.outB b₀ h0.1 t0 ht0; omega)) hY
        rw [mem_filter, mem_filter] at hz hw
        refine ⟨z, hz.1.1, hz.2, ?_, w, hw.1.1, hw.2, hw.1.2, hzw⟩
        intro b hb
        cases hb
        exact hz.1.2
    obtain ⟨z, hz, hzF, hstz, w, hw, hwF, hwx, hzw⟩ := hzw
    have hzA : z ∈ AS := hG.subA _ ht0 hz
    have hwB : w ∈ BS := hG.subB _ htx hw
    have hzw' : z ≠ w := fun h => disjoint_left.1 hG.disj hzA (h ▸ hwB)
    have hF'c : #(insert z (insert w F)) ≤ #F + 2 := by
      have := card_insert_le z (insert w F)
      have := card_insert_le w F
      omega
    set F' := insert z (insert w F) with hF'
    have hFF' : F ⊆ F' := fun v hv => mem_insert_of_mem (mem_insert_of_mem hv)
    have hzF' : z ∈ F' := mem_insert_self _ _
    have hwF' : w ∈ F' := mem_insert_of_mem (mem_insert_self _ _)
    have hzx : z ≠ e.1 := fun h => hzF (h ▸ hxF)
    have hzy : z ≠ e.2 := fun h => hzF (h ▸ hyF)
    have hwx' : w ≠ e.1 := fun h => hwF (h ▸ hxF)
    have hwy : w ≠ e.2 := fun h => hwF (h ▸ hyF)
    have IH := fun (hne : E' ≠ []) => exists_segs hG tx ty Zs hZs E' (some e.2) (ty e) F' hne
      hty.le (by intro b hb; cases hb; exact ⟨hyB, hFF' hyF⟩)
      (fun e₀ he₀ => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hE e₀ (List.mem_cons_of_mem _ he₀)
        exact ⟨a1, a2, a3, a4, hFF' a5, hFF' a6⟩)
      (List.nodup_cons.1 (by simpa using h1)).2 (List.nodup_cons.1 (by simpa using h2)).2
      (fun a ha b hb => h12 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (by omega)
    rcases E' with _ | ⟨e', E''⟩
    · -- the last segment `⟨x_k, y_k, z_k :: l⟩`
      obtain ⟨zk, hzk, hzkF⟩ := exists_mem_not_mem_of_card_lt
        (X := (cl (true, ty e)).filter fun a => G e.2 a) (F := F')
        (by have := hG.outB e.2 hyB _ hty.le; simp only [List.length_nil] at hF; omega)
      rw [mem_filter] at hzk
      have hzkA : zk ∈ AS := hG.subA _ hty.le hzk.1
      have hins := card_insert_le zk F'
      obtain ⟨l, hl1, hl2, hl3, hl4⟩ := exists_zigzag hG Zs (some zk) (insert zk F') hZs
        (by intro a ha; cases ha; exact ⟨hzkA, mem_insert_self _ _⟩)
        (by simp only [List.length_nil] at hF; omega)
      simp only [Option.toList_some, List.singleton_append] at hl2
      have hlF : ∀ v ∈ l, v ∉ F := fun v hv h => hl4 v hv (mem_insert_of_mem (hFF' h))
      have hlz : z ∉ l := fun h => hl4 z h (mem_insert_of_mem hzF')
      have hlw : w ∉ l := fun h => hl4 w h (mem_insert_of_mem hwF')
      have hlx : e.1 ∉ l := fun h => hlF _ h hxF
      have hly : e.2 ∉ l := fun h => hlF _ h hyF
      have hlzk : zk ∉ l := fun h => hl4 zk h (mem_insert_self _ _)
      have hzkF0 : zk ∉ F := fun h => hzkF (hFF' h)
      refine ⟨z, w, [⟨e.1, e.2, zk :: l⟩], [w, e.1, e.2, zk], l, ?_, ?_, ?_, hl1, hz, hzF,
        hstz, hzw, ?_, ?_, List.isChain_singleton _, ?_, ?_⟩
      · simp [Seg.pair]
      · simp [segL, Seg.list]
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, prP_cons, prP_nil]
        exact List.Forall₂.cons hw (List.Forall₂.cons hx (List.Forall₂.cons hy
          (List.Forall₂.cons hzk.1 List.Forall₂.nil)))
      · intro e₀ he₀
        cases he₀
        exact hwx
      · intro t ht
        simp only [List.mem_singleton] at ht
        subst ht
        simp only [Seg.tl, List.isChain_cons_cons]
        exact ⟨hzk.2, hl2⟩
      · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
        refine ⟨⟨hzw', hzx, hzy, fun h => hzkF (h ▸ hzF'), hlz⟩, ⟨hwx', hwy,
          fun h => hzkF (h ▸ hwF'), hlw⟩, ⟨hxy, fun h => hzkF0 (h ▸ hxF), hlx⟩,
          ⟨fun h => hzkF0 (h ▸ hyF), hly⟩, hlzk, hl3⟩
      · intro v hv
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hv
        rcases hv with rfl | rfl | rfl | rfl | hv
        · exact Or.inr hwF
        · exact Or.inl ⟨_, List.mem_cons_self, Or.inl rfl⟩
        · exact Or.inl ⟨_, List.mem_cons_self, Or.inr rfl⟩
        · exact Or.inr hzkF0
        · exact Or.inr (hlF v hv)
    · -- the general step: recursion with `st = y_r`, `t0 = ty e`
      obtain ⟨z₂, w₂, S', pre', l, hS1, hS2, hS3, hl1, hz₂, hz₂F, hstz₂, hzw₂, hw₂x, hS4, hS5,
          hS6, hS7⟩ := IH (List.cons_ne_nil _ _)
      have hst2 : G e.2 z₂ := hstz₂ e.2 rfl
      obtain ⟨t', S'', rfl⟩ : ∃ t' S'', S' = t' :: S'' := by
        rcases S' with _ | ⟨t', S''⟩
        · simp at hS1
        · exact ⟨t', S'', rfl⟩
      have ht'x : t'.x = e'.1 := by
        simp only [List.map_cons, List.cons.injEq] at hS1
        rw [← hS1.1]; rfl
      -- vertices of the recursive part
      have hrec : ∀ v ∈ z₂ :: (pre' ++ l),
          (∃ e₀ ∈ e' :: E'', v = e₀.1 ∨ v = e₀.2) ∨ v ∉ F' := by
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inr hz₂F
        · exact hS7 v hv
      have hnz : z ∉ z₂ :: (pre' ++ l) := by
        intro h
        rcases hrec z h with ⟨e₀, he₀, h0 | h0⟩ | h0
        · exact hzF (h0 ▸ (hE e₀ (List.mem_cons_of_mem _ he₀)).2.2.2.2.1)
        · exact hzF (h0 ▸ (hE e₀ (List.mem_cons_of_mem _ he₀)).2.2.2.2.2)
        · exact h0 hzF'
      have hnw : w ∉ z₂ :: (pre' ++ l) := by
        intro h
        rcases hrec w h with ⟨e₀, he₀, h0 | h0⟩ | h0
        · exact hwF (h0 ▸ (hE e₀ (List.mem_cons_of_mem _ he₀)).2.2.2.2.1)
        · exact hwF (h0 ▸ (hE e₀ (List.mem_cons_of_mem _ he₀)).2.2.2.2.2)
        · exact h0 hwF'
      have hnx : e.1 ∉ z₂ :: (pre' ++ l) := by
        intro h
        rcases hrec e.1 h with ⟨e₀, he₀, h0 | h0⟩ | h0
        · exact hx1 (List.mem_map.2 ⟨e₀, he₀, h0.symm⟩)
        · exact h12 e List.mem_cons_self e₀ (List.mem_cons_of_mem _ he₀) h0
        · exact h0 (hFF' hxF)
      have hny : e.2 ∉ z₂ :: (pre' ++ l) := by
        intro h
        rcases hrec e.2 h with ⟨e₀, he₀, h0 | h0⟩ | h0
        · exact h12 e₀ (List.mem_cons_of_mem _ he₀) e List.mem_cons_self h0.symm
        · exact hy2 (List.mem_map.2 ⟨e₀, he₀, h0.symm⟩)
        · exact h0 (hFF' hyF)
      refine ⟨z, w, ⟨e.1, e.2, [z₂, w₂]⟩ :: t' :: S'', w :: e.1 :: e.2 :: z₂ :: pre', l, ?_, ?_,
        ?_, hl1, hz, hzF, hstz, hzw, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, hS1]; simp [Seg.pair]
      · have : segL (⟨e.1, e.2, [z₂, w₂]⟩ :: t' :: S'') =
            e.1 :: e.2 :: z₂ :: (w₂ :: segL (t' :: S'')) := by
          simp [segL, Seg.list]
        rw [this, hS2]; simp
      · rw [List.flatMap_cons, prP_append]
        simp only [prP_cons, prP_nil, List.cons_append, List.nil_append]
        exact List.Forall₂.cons hw (List.Forall₂.cons hx (List.Forall₂.cons hy
          (List.Forall₂.cons hz₂ hS3)))
      · intro e₀ he₀
        cases he₀
        exact hwx
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · simp only [Seg.tl, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hst2, hzw₂⟩
        · exact hS4 t ht
      · rw [List.isChain_cons_cons]
        refine ⟨?_, hS5⟩
        have hl : Seg.last ⟨e.1, e.2, [z₂, w₂]⟩ = w₂ := by simp [Seg.last, Seg.tl]
        rw [hl, ht'x]
        exact hw₂x e' rfl
      · rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append]
        refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_,
          List.nodup_cons.2 ⟨hny, hS6⟩⟩⟩⟩
        · intro h
          rcases List.mem_cons.1 h with h | h
          · exact hzw' h
          rcases List.mem_cons.1 h with h | h
          · exact hzx h
          rcases List.mem_cons.1 h with h | h
          · exact hzy h
          · exact hnz h
        · intro h
          rcases List.mem_cons.1 h with h | h
          · exact hwx' h
          rcases List.mem_cons.1 h with h | h
          · exact hwy h
          · exact hnw h
        · intro h
          rcases List.mem_cons.1 h with h | h
          · exact hxy h
          · exact hnx h
      · intro v hv
        simp only [List.cons_append, List.mem_cons] at hv
        rcases hv with rfl | rfl | rfl | hv
        · exact Or.inr hwF
        · exact Or.inl ⟨_, List.mem_cons_self, Or.inl rfl⟩
        · exact Or.inl ⟨_, List.mem_cons_self, Or.inr rfl⟩
        · rcases hrec v (List.mem_cons.2 hv) with ⟨e₀, he₀, h0⟩ | h0
          · exact Or.inl ⟨e₀, List.mem_cons_of_mem _ he₀, h0⟩
          · exact Or.inr fun h => h0 (hFF' h)

end CKLOT
