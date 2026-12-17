/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipLemma443
public import CKLOTMain.Bipartite.BipProp471
public import CKLOTMain.Bipartite.BipAlphaNum
public import CKLOTMain.Bipartite.BipSub

@[expose] public section

/-!
# Bi-schemes and special factors in the format of the robust decomposition lemma

The clusters `A₁ B₁ A₂ … A_K B_K` are listed by their position `x < 2K` (`csub`, one style at a
time). The vertex type of the robust decomposition lemma is `↥B` with `B = A ∪ B` the set of
clustered vertices.

* `exists_fam_of_sps`: special factors (`IsSPS` for every interval and style) are a `Fam`.
* `exists_clusterData`: an oriented bi-scheme gives `ClusterData` (the six walk cells of a cluster
  are unions of subclusters).
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
  OverfullWork.ChenShan OverfullWork.ChenShan.ExpandedCycleVisit
open scoped Classical

attribute [-instance] Subtype.instDecidableEq

variable {V : Type*} [Fintype V] [DecidableEq V] {K L : ℕ} [NeZero K]

/-- The style-`h` subcluster at position `x` of the cycle `A₁ B₁ … A_K B_K`. -/
def csub (Asub Bsub : Fin K → Fin L → Finset V) (h : Fin L) (x : ℕ) : Finset V :=
  if x % 2 = 0 then Asub (cyc K (x / 2)) h else Bsub (cyc K (x / 2)) h

omit [Fintype V] in
theorem csub_even (Asub Bsub : Fin K → Fin L → Finset V) (h : Fin L) (t : ℕ) :
    csub Asub Bsub h (2 * t) = Asub (cyc K t) h := by
  unfold csub
  rw [if_pos (by omega), show 2 * t / 2 = t by omega]

omit [Fintype V] in
theorem csub_odd (Asub Bsub : Fin K → Fin L → Finset V) (h : Fin L) (t : ℕ) :
    csub Asub Bsub h (2 * t + 1) = Bsub (cyc K t) h := by
  unfold csub
  rw [if_neg (by omega), show (2 * t + 1) / 2 = t by omega]

theorem FixSys.exists_cast {α : Type*} {Gd : Digraph α} {A S E A' S' E' : Finset α}
    (X : FixSys Gd A S E) (hA : A = A') (hS : S = S') (hE : E = E') :
    ∃ Y : FixSys Gd A' S' E', Y.P = X.P ∧ Y.Fict = X.Fict := by
  subst hA hS hE
  exact ⟨X, rfl, rfl⟩

/-- The cells of the robust decomposition lemma. -/
noncomputable def cellB (B : Finset V) (Asub Bsub : Fin K → Fin L → Finset V) (k : ℕ)
    (i : Fin L × Fin k) : Finset ↥B := (csub Asub Bsub i.1 i.2.val).subtype (· ∈ B)

/-- Special factors as a family of fixed special path systems. -/
theorem exists_fam_of_sps {G : V → V → Prop} {B : Finset V} {Acl : Fin K → Finset V}
    {Asub Bsub : Fin K → Fin L → Finset V} {r f n len N : ℕ} (hK : K = f * len) (hn : n = 2 * len)
    (hn0 : 0 < n) (hAB : ∀ i h, Asub i h ⊆ B) (hBB : ∀ i h, Bsub i h ⊆ B)
    (hcA : ∀ i h, #(Asub i h) = N) (hAcl : ∀ i h, Asub i h ⊆ Acl i)
    {P : Fin r → Fin f → Fin L → Finset (List V)} {F : Fin r → Fin f → Fin L → Finset (V × V)}
    (hP : ∀ a j h, IsSPS G Acl Asub Bsub h (j.val * len) len N (P a j h) (F a j h)) :
    ∃ X : Fam (subD B G) (cellB B Asub Bsub (f * n)) hn0 r, ∀ a h j,
      (∀ x y, (X a (h, j)).cons x y ↔ ∃ p ∈ P a j h, [x.val, y.val] <:+: p) ∧
      (∀ x y, (x, y) ∈ (X a (h, j)).Fict ↔ (x.val, y.val) ∈ F a j h) ∧
      #(X a (h, j)).Fict ≤ #(F a j h) := by
  have hcycE (j : Fin f) : cyc K (len * (finRotate f j).val) = cyc K (j.val * len + len) := by
    apply Fin.ext
    change _ % K = _ % K
    rw [finRotate_val_modulo, hK, Nat.mul_comm f len, ← Nat.mul_mod_mul_left,
      Nat.mod_mod]
    congr 1
    ring
  have hS (h : Fin L) (j : Fin f) : famS (cellB B Asub Bsub (f * n)) hn0 (h, j) =
      (Asub (cyc K (j.val * len)) h).subtype (· ∈ B) := by
    change (csub Asub Bsub h (0 + n * j.val)).subtype _ = _
    rw [hn, show 0 + 2 * len * j.val = 2 * (j.val * len) by ring, csub_even]
  have hE (h : Fin L) (j : Fin f) : famS (cellB B Asub Bsub (f * n)) hn0 (famNext (Fin L) f (h, j)) =
      (Asub (cyc K (j.val * len + len)) h).subtype (· ∈ B) := by
    change (csub Asub Bsub h (0 + n * (finRotate f j).val)).subtype _ = _
    rw [hn, show 0 + 2 * len * (finRotate f j).val = 2 * (len * (finRotate f j).val) by ring,
      csub_even, hcycE]
  have hA (h : Fin L) (j : Fin f) : famA (cellB B Asub Bsub (f * n)) hn0 (h, j) =
      (intervalVerts Asub Bsub h (j.val * len) len).subtype (· ∈ B) := by
    rw [famA, hE]
    ext v
    simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_subtype, intervalVerts, mem_range]
    have hcell (p : Fin n) : v ∈ cellB B Asub Bsub (f * n) (h, intervalPosition j p) ↔
        v.val ∈ csub Asub Bsub h (p.val + n * j.val) := mem_subtype
    constructor
    · rintro (⟨p, hp⟩ | hv)
      · rw [hcell] at hp
        rcases Nat.even_or_odd' p.val with ⟨t, ht | ht⟩
        · left
          refine ⟨t, by have := p.isLt; omega, ?_⟩
          rw [ht, hn, show 2 * t + 2 * len * j.val = 2 * (j.val * len + t) by ring, csub_even] at hp
          exact hp
        · right
          refine ⟨t, by have := p.isLt; omega, ?_⟩
          rw [ht, hn, show 2 * t + 1 + 2 * len * j.val = 2 * (j.val * len + t) + 1 by ring,
            csub_odd] at hp
          exact hp
      · exact Or.inl ⟨len, by omega, hv⟩
    · rintro (⟨t, ht, hv⟩ | ⟨t, ht, hv⟩)
      · rcases Nat.lt_or_ge t len with h₁ | h₁
        · refine Or.inl ⟨⟨2 * t, by omega⟩, ?_⟩
          rw [hcell]
          change v.val ∈ csub Asub Bsub h (2 * t + n * j.val)
          rw [hn, show 2 * t + 2 * len * j.val = 2 * (j.val * len + t) by ring, csub_even]
          exact hv
        · have h₂ : t = len := by omega
          exact Or.inr (h₂ ▸ hv)
      · refine Or.inl ⟨⟨2 * t + 1, by omega⟩, ?_⟩
        rw [hcell]
        change v.val ∈ csub Asub Bsub h (2 * t + 1 + n * j.val)
        rw [hn, show 2 * t + 1 + 2 * len * j.val = 2 * (j.val * len + t) + 1 by ring, csub_odd]
        exact hv
  have hex (a : Fin r) (i : Fin L × Fin f) :
      ∃ X : FixSys (subD B G) (famA (cellB B Asub Bsub (f * n)) hn0 i)
        (famS (cellB B Asub Bsub (f * n)) hn0 i)
        (famS (cellB B Asub Bsub (f * n)) hn0 (famNext (Fin L) f i)),
      (∀ x y, X.cons x y ↔ ∃ p ∈ P a i.2 i.1, [x.val, y.val] <:+: p) ∧
      (∀ x y, (x, y) ∈ X.Fict ↔ (x.val, y.val) ∈ F a i.2 i.1) ∧ #X.Fict ≤ #(F a i.2 i.1) := by
    obtain ⟨h, j⟩ := i
    have hp := hP a j h
    have hI : intervalVerts Asub Bsub h (j.val * len) len ⊆ B := by
      intro v hv
      rcases mem_union.mp hv with hv | hv <;> obtain ⟨t, _, hv⟩ := mem_biUnion.mp hv
      · exact hAB _ _ hv
      · exact hBB _ _ hv
    obtain ⟨X, h₁, h₂, h₃⟩ := exists_fixSys B G hp.sys hI hp.head hp.last (hAB _ _) (hAB _ _)
      ((hcA _ _).trans hp.card.symm) ((hcA _ _).trans hp.card.symm) hp.verts hp.fict_in hp.fict_match
      (fun e he => by
        obtain ⟨a₁, a₂⟩ := hp.fict_avoid e he
        simp only [mem_union, not_or] at a₁ a₂
        exact ⟨⟨fun h' => a₁.1 (hAcl _ _ h'), fun h' => a₁.2 (hAcl _ _ h')⟩,
          fun h' => a₂.1 (hAcl _ _ h'), fun h' => a₂.2 (hAcl _ _ h')⟩)
    obtain ⟨Y, hY₁, hY₂⟩ := X.exists_cast
      (A' := famA (cellB B Asub Bsub (f * n)) hn0 (h, j))
      (S' := famS (cellB B Asub Bsub (f * n)) hn0 (h, j))
      (E' := famS (cellB B Asub Bsub (f * n)) hn0 (famNext (Fin L) f (h, j)))
      (by rw [hA h j]; ext v; simp only [mem_subtype])
      (by rw [hS h j]; ext v; simp only [mem_subtype])
      (by rw [hE h j]; ext v; simp only [mem_subtype])
    refine ⟨Y, fun x y => ?_, fun x y => ?_, ?_⟩
    · rw [← h₁]
      unfold FixSys.cons
      rw [hY₁]
    · rw [hY₂]
      exact h₂ x y
    · rw [hY₂]
      exact h₃
  choose X hX using hex
  exact ⟨fun a i => X a i, fun a h j => hX a (h, j)⟩

/-- The position of a clustered vertex. -/
theorem exists_position {m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) {k : ℕ} (hk : k = 2 * K) :
    ∃ c : ↥(clusterUnion Acl ∪ clusterUnion Bcl) → Fin k, ∀ v x, c v = x ↔
      v.val ∈ csub (L := 1) (fun i _ => Acl i) (fun i _ => Bcl i) 0 x.val := by
  have hcyc (x : Fin k) : (cyc K (x.val / 2)).val = x.val / 2 :=
    Nat.mod_eq_of_lt (by have := x.isLt; omega)
  have hmem (v : V) (x : Fin k) : v ∈ csub (L := 1) (fun i _ => Acl i) (fun i _ => Bcl i) 0 x.val ↔
      (x.val % 2 = 0 ∧ v ∈ Acl (cyc K (x.val / 2))) ∨
      (x.val % 2 = 1 ∧ v ∈ Bcl (cyc K (x.val / 2))) := by
    unfold csub
    split_ifs with h
    · simp [h]
    · simp [show x.val % 2 = 1 by omega]
  have hex (v : ↥(clusterUnion Acl ∪ clusterUnion Bcl)) :
      ∃ x : Fin k, v.val ∈ csub (L := 1) (fun i _ => Acl i) (fun i _ => Bcl i) 0 x.val := by
    rcases mem_union.mp v.prop with h | h <;> obtain ⟨i, hi⟩ := mem_clusterUnion.mp h
    · refine ⟨⟨2 * i.val, by have := i.isLt; omega⟩, ?_⟩
      rw [csub_even, show cyc K i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
      exact hi
    · refine ⟨⟨2 * i.val + 1, by have := i.isLt; omega⟩, ?_⟩
      rw [csub_odd, show cyc K i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
      exact hi
  choose c hc using hex
  refine ⟨c, fun v x => ⟨fun h => h ▸ hc v, fun h => ?_⟩⟩
  have h₁ := (hmem v.val (c v)).mp (hc v)
  have h₂ := (hmem v.val x).mp h
  have key : ∀ C : Fin K → Finset V, (Pairwise fun i j => Disjoint (C i) (C j)) →
      v.val ∈ C (cyc K ((c v).val / 2)) → v.val ∈ C (cyc K (x.val / 2)) →
      (c v).val / 2 = x.val / 2 := by
    intro C hC a₁ a₂
    by_contra hne
    refine disjoint_left.mp (hC (fun he => hne ?_)) a₁ a₂
    exact (hcyc _).symm.trans ((congrArg Fin.val he).trans (hcyc _))
  apply Fin.ext
  rcases h₁ with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;> rcases h₂ with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
  · have := key Acl hP.disj_A a₂ b₂
    omega
  · exact (disjoint_left.mp (hP.disj_AB _ _) a₂ b₂).elim
  · exact (disjoint_left.mp (hP.disj_AB _ _) b₂ a₂).elim
  · have := key Bcl hP.disj_B a₂ b₂
    omega

/-- The six blocks of styles used by the bi-universal walk. -/
noncomputable def blk (L : ℕ) (b : Bool × Fin 3) : Finset (Fin L) :=
  univ.filter fun h => h.val % 6 = (if b.1 then 3 else 0) + b.2.val

theorem card_blk {L : ℕ} (hL : 6 ∣ L) (b : Bool × Fin 3) : #(blk L b) = L / 6 := by
  obtain ⟨l, rfl⟩ := hL
  have hb : (if b.1 then 3 else 0) + b.2.val < 6 := by
    have := b.2.isLt
    split_ifs <;> omega
  rw [show 6 * l / 6 = l by omega]
  let g : Fin l → Fin (6 * l) := fun i => ⟨6 * i.val + ((if b.1 then 3 else 0) + b.2.val), by
    have := i.isLt
    omega⟩
  have hg : blk (6 * l) b = univ.image g := by
    ext h
    simp only [blk, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hh
      refine ⟨⟨h.val / 6, by have := h.isLt; omega⟩, Fin.ext ?_⟩
      change 6 * (h.val / 6) + _ = h.val
      omega
    · rintro ⟨i, rfl⟩
      change (6 * i.val + _) % 6 = _
      omega
  rw [hg, card_image_of_injective _ (fun i j h => Fin.ext (by
    have := congrArg Fin.val h
    change 6 * i.val + _ = 6 * j.val + _ at this
    omega)), card_univ, Fintype.card_fin]

theorem exists_blk {L : ℕ} (h : Fin L) : ∃ b, h ∈ blk L b := by
  have h6 : h.val % 6 < 6 := Nat.mod_lt _ (by norm_num)
  by_cases h3 : h.val % 6 < 3
  · exact ⟨(false, ⟨h.val % 6, h3⟩), by simp [blk]⟩
  · exact ⟨(true, ⟨h.val % 6 - 3, by omega⟩), by simp [blk]; omega⟩

theorem blk_unique {L : ℕ} {h : Fin L} {b b' : Bool × Fin 3} (hb : h ∈ blk L b) (hb' : h ∈ blk L b') :
    b = b' := by
  have h₁ := (mem_filter.mp hb).2
  have h₂ := (mem_filter.mp hb').2
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨b₁', b₂'⟩ := b'
  have := b₂.isLt
  have := b₂'.isLt
  cases b₁ <;> cases b₁' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h₁ h₂ <;>
    first
      | exact Prod.ext rfl (Fin.ext (by change b₂.val = b₂'.val; omega))
      | omega

end CKLOT
