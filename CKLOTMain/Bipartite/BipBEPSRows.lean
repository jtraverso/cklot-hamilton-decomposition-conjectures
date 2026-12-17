/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipBEPSGreedy
public import OverfullWork.KuhnOsthusExceptionalPairStability

/-!
# Lemma 4.4.3: filling the residual subclusters by perfect matchings

* `exists_residual_matching`: a superregular pair `(A, B)` (PALOMAR-2026-11-22-000032's `IsSuperregularPair`) minus at
  most `N` vertices on each side, with equal residual sizes, has a perfect matching (Hall via
  PALOMAR-2026-11-22-000032's `exists_matching_on_of_rectangle_threshold`; the memoir uses Proposition 1.4.1 and the
  superregular perfect matching).
* `exists_rows`: perfect matchings `A'_j → B'_j` (`φ j`) and `B'_j → A'_{j+1}` (`ψ j`) give
  `|A'_0|` vertex-disjoint directed paths `a, φ₀ a, ψ₀ φ₀ a, …` from `A'_0` to `A'_len` covering
  all residual vertices (`rowL`).
* `pathSys_of_flatten`: a list of lists with duplicate-free concatenation is a path system.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Perfect matching in a superregular pair after deleting at most `N` vertices per side. -/
theorem exists_residual_matching (G : Digraph V) {A B A' B' : Finset V} {ε d : ℝ} {N r : ℕ}
    (hpair : IsSuperregularPair G ε d A B) (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hcard : #A' = #B')
    (hdA : #A ≤ #A' + N) (hdB : #B ≤ #B' + N) (hgap : 2 * ε < d) (hr : 0 < r)
    (hrA : (#A : ℝ) * ε ≤ r) (hrB : (#B : ℝ) * ε ≤ r)
    (hdegA : (r : ℝ) + N ≤ (d - ε) * #A) (hdegB : (r : ℝ) + N ≤ (d - ε) * #B) :
    ∃ φ : V → V, (∀ a ∈ A', φ a ∈ B' ∧ G.Adj a (φ a)) ∧ Set.InjOn φ A' ∧
      ∀ b ∈ B', ∃ a ∈ A', φ a = b := by
  obtain ⟨hOut, hIn, hRect⟩ := IsSuperregularPair.physical_lower_bounds G A B d ε hpair
  have hsdB := card_sdiff_add_card_eq_card hB'
  have hsdA := card_sdiff_add_card_eq_card hA'
  obtain ⟨f, hf⟩ := exists_matching_on_of_rectangle_threshold G A' B' r hcard
    (by
      intro x hx
      have h1 := hOut x (hA' hx)
      have h2 : r + N ≤ #(B.filter (G.Adj x)) := by exact_mod_cast hdegB.trans h1
      have h3 : B.filter (G.Adj x) ⊆ B'.filter (G.Adj x) ∪ (B \ B') := by
        intro y hy
        rw [mem_filter] at hy
        by_cases hyB : y ∈ B'
        · exact mem_union_left _ (mem_filter.2 ⟨hyB, hy.2⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨hy.1, hyB⟩)
      have h4 := (card_le_card h3).trans (card_union_le _ _)
      omega)
    (by
      intro y hy
      have h1 := hIn y (hB' hy)
      unfold inNeighbours at h1 ⊢
      have h2 : r + N ≤ #(A.filter fun x => G.Adj x y) := by exact_mod_cast hdegA.trans h1
      have h3 : A.filter (fun x => G.Adj x y) ⊆ A'.filter (fun x => G.Adj x y) ∪ (A \ A') := by
        intro x hx
        rw [mem_filter] at hx
        by_cases hxA : x ∈ A'
        · exact mem_union_left _ (mem_filter.2 ⟨hxA, hx.2⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨hx.1, hxA⟩)
      have h4 := (card_le_card h3).trans (card_union_le _ _)
      omega)
    (by
      intro X hX Y hY hXr hYr
      have hXr' : (r : ℝ) ≤ #X := by exact_mod_cast hXr
      have hYr' : (r : ℝ) ≤ #Y := by exact_mod_cast hYr
      have h := hRect X (hX.trans hA') Y (hY.trans hB') (hrA.trans hXr') (hrB.trans hYr')
      have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      have hpos : (0 : ℝ) < (d - 2 * ε) * #X * #Y :=
        mul_pos (mul_pos (by linarith) (hr'.trans_le hXr')) (hr'.trans_le hYr')
      exact_mod_cast hpos.trans_le h)
  refine ⟨fun a => if h : a ∈ A' then (f ⟨a, h⟩ : V) else a, ?_, ?_, ?_⟩
  · intro a ha
    simp only [ha, dite_true]
    exact ⟨(f ⟨a, ha⟩).2, hf ⟨a, ha⟩⟩
  · intro a ha a' ha' h
    have ha2 : a ∈ A' := ha
    have ha3 : a' ∈ A' := ha'
    simp only [ha2, ha3, dite_true] at h
    have := f.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  · intro b hb
    refine ⟨(f.symm ⟨b, hb⟩ : V), (f.symm ⟨b, hb⟩).2, ?_⟩
    simp only [(f.symm ⟨b, hb⟩).2, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- A list of lists whose concatenation is duplicate-free is a path system. -/
theorem pathSys_of_flatten {R : V → V → Prop} {LL : List (List V)} (hnd : LL.flatten.Nodup)
    (hL : ∀ p ∈ LL, 2 ≤ p.length ∧ p.IsChain R) :
    IsPathSys R LL.toFinset ∧ #LL.toFinset = LL.length ∧ LL.Nodup := by
  rw [List.nodup_flatten] at hnd
  obtain ⟨h1, h2⟩ := hnd
  have hLnd : LL.Nodup := by
    refine h2.imp_of_mem fun {p q} hp _ hpq heq => ?_
    subst heq
    obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (l := p) (by have := (hL p hp).1; omega)
    exact hpq ha ha
  refine ⟨⟨fun p hp => (hL p (List.mem_toFinset.1 hp)).1,
    fun p hp => h1 p (List.mem_toFinset.1 hp), ?_,
    fun p hp => (hL p (List.mem_toFinset.1 hp)).2⟩, List.toFinset_card_of_nodup hLnd, hLnd⟩
  intro p hp q hq hpq v hvp hvq
  exact h2.forall (List.mem_toFinset.1 hp) (List.mem_toFinset.1 hq) hpq hvp hvq

section Rows

variable (φ ψ : ℕ → V → V)

/-- The `A`-vertex at step `j` of the row starting at `a`. -/
def ptR : ℕ → V → V
  | 0, a => a
  | j + 1, a => ψ j (φ j (ptR j a))

/-- The `k`-th vertex of the row starting at `a`. -/
def rowF (len : ℕ) (a : V) (k : Fin (2 * len + 1)) : V :=
  if (k : ℕ) % 2 = 0 then ptR φ ψ ((k : ℕ) / 2) a else φ ((k : ℕ) / 2) (ptR φ ψ ((k : ℕ) / 2) a)

/-- The row starting at `a`. -/
def rowL (len : ℕ) (a : V) : List V := List.ofFn (rowF φ ψ len a)

variable {φ ψ} {G : V → V → Prop} {len : ℕ} {Ar Br : ℕ → Finset V}

theorem ptR_mem (hψ : ∀ j < len, ∀ b ∈ Br j, ψ j b ∈ Ar (j + 1) ∧ G b (ψ j b))
    (hφ : ∀ j < len, ∀ a ∈ Ar j, φ j a ∈ Br j ∧ G a (φ j a)) {a : V} (ha : a ∈ Ar 0) :
    ∀ j ≤ len, ptR φ ψ j a ∈ Ar j
  | 0, _ => ha
  | j + 1, hj => (hψ j (by omega) _ (hφ j (by omega) _ (ptR_mem hψ hφ ha j (by omega))).1).1

theorem ptR_inj (hψ : ∀ j < len, ∀ b ∈ Br j, ψ j b ∈ Ar (j + 1) ∧ G b (ψ j b))
    (hφ : ∀ j < len, ∀ a ∈ Ar j, φ j a ∈ Br j ∧ G a (φ j a))
    (hφi : ∀ j < len, Set.InjOn (φ j) (Ar j)) (hψi : ∀ j < len, Set.InjOn (ψ j) (Br j))
    {a a' : V} (ha : a ∈ Ar 0) (ha' : a' ∈ Ar 0) :
    ∀ j ≤ len, ptR φ ψ j a = ptR φ ψ j a' → a = a'
  | 0, _, h => h
  | j + 1, hj, h => by
    have m := ptR_mem hψ hφ ha j (by omega)
    have m' := ptR_mem hψ hφ ha' j (by omega)
    have e1 := hψi j (by omega) (hφ j (by omega) _ m).1 (hφ j (by omega) _ m').1 h
    exact ptR_inj hψ hφ hφi hψi ha ha' j (by omega) (hφi j (by omega) m m' e1)

theorem ptR_surj (hψs : ∀ j < len, ∀ v ∈ Ar (j + 1), ∃ b ∈ Br j, ψ j b = v)
    (hφs : ∀ j < len, ∀ b ∈ Br j, ∃ a ∈ Ar j, φ j a = b) :
    ∀ j ≤ len, ∀ v ∈ Ar j, ∃ a ∈ Ar 0, ptR φ ψ j a = v
  | 0, _, v, hv => ⟨v, hv, rfl⟩
  | j + 1, hj, v, hv => by
    obtain ⟨b, hb, rfl⟩ := hψs j (by omega) v hv
    obtain ⟨u, hu, rfl⟩ := hφs j (by omega) b hb
    obtain ⟨a, ha, rfl⟩ := ptR_surj hψs hφs j (by omega) u hu
    exact ⟨a, ha, rfl⟩

/-- **Rows.** Perfect matchings between consecutive residual subclusters give vertex-disjoint
paths from `A'_0` to `A'_len` covering every residual vertex. -/
theorem exists_rows (hlen : 1 ≤ len)
    (hφ : ∀ j < len, ∀ a ∈ Ar j, φ j a ∈ Br j ∧ G a (φ j a))
    (hφi : ∀ j < len, Set.InjOn (φ j) (Ar j)) (hφs : ∀ j < len, ∀ b ∈ Br j, ∃ a ∈ Ar j, φ j a = b)
    (hψ : ∀ j < len, ∀ b ∈ Br j, ψ j b ∈ Ar (j + 1) ∧ G b (ψ j b))
    (hψi : ∀ j < len, Set.InjOn (ψ j) (Br j))
    (hψs : ∀ j < len, ∀ v ∈ Ar (j + 1), ∃ b ∈ Br j, ψ j b = v)
    (hdA : ∀ j ≤ len, ∀ j' ≤ len, j ≠ j' → Disjoint (Ar j) (Ar j'))
    (hdB : ∀ j < len, ∀ j' < len, j ≠ j' → Disjoint (Br j) (Br j'))
    (hdAB : ∀ j ≤ len, ∀ j' < len, Disjoint (Ar j) (Br j')) :
    ∃ R : List (List V), R.length = #(Ar 0) ∧ R.flatten.Nodup ∧
      (∀ p ∈ R, p.IsChain G ∧ 2 ≤ p.length ∧ (∀ a ∈ p.head?, a ∈ Ar 0) ∧
        ∀ b ∈ p.getLast?, b ∈ Ar len) ∧
      ∀ v, v ∈ R.flatten ↔ (∃ j ≤ len, v ∈ Ar j) ∨ ∃ j < len, v ∈ Br j := by
  -- position facts
  have hmem : ∀ a ∈ Ar 0, ∀ k : Fin (2 * len + 1),
      ((k : ℕ) % 2 = 0 → rowF φ ψ len a k ∈ Ar ((k : ℕ) / 2)) ∧
      ((k : ℕ) % 2 ≠ 0 → rowF φ ψ len a k ∈ Br ((k : ℕ) / 2)) := by
    intro a ha k
    have hk := k.2
    constructor
    · intro he
      simp only [rowF, he, if_true]
      exact ptR_mem hψ hφ ha _ (by omega)
    · intro ho
      simp only [rowF, ho, if_false]
      exact (hφ _ (by omega) _ (ptR_mem hψ hφ ha _ (by omega))).1
  have hkey : ∀ a ∈ Ar 0, ∀ a' ∈ Ar 0, ∀ k k' : Fin (2 * len + 1),
      rowF φ ψ len a k = rowF φ ψ len a' k' → (k : ℕ) = k' ∧ a = a' := by
    intro a ha a' ha' k k' h
    have hk := k.2
    have hk' := k'.2
    by_cases he : (k : ℕ) % 2 = 0 <;> by_cases he' : (k' : ℕ) % 2 = 0
    · have m := (hmem a ha k).1 he
      have m' := (hmem a' ha' k').1 he'
      rw [h] at m
      have hj : (k : ℕ) / 2 = (k' : ℕ) / 2 := by
        by_contra hne
        exact disjoint_left.1 (hdA _ (by omega) _ (by omega) hne) m m'
      refine ⟨by omega, ?_⟩
      simp only [rowF, he, he', if_true, hj] at h
      exact ptR_inj hψ hφ hφi hψi ha ha' _ (by omega) h
    · have m := (hmem a ha k).1 he
      have m' := (hmem a' ha' k').2 he'
      rw [h] at m
      exact absurd m' (disjoint_left.1 (hdAB _ (by omega) _ (by omega)) m)
    · have m := (hmem a ha k).2 he
      have m' := (hmem a' ha' k').1 he'
      rw [h] at m
      exact absurd m (disjoint_left.1 (hdAB _ (by omega) _ (by omega)) m')
    · have m := (hmem a ha k).2 he
      have m' := (hmem a' ha' k').2 he'
      rw [h] at m
      have hj : (k : ℕ) / 2 = (k' : ℕ) / 2 := by
        by_contra hne
        exact disjoint_left.1 (hdB _ (by omega) _ (by omega) hne) m m'
      refine ⟨by omega, ?_⟩
      simp only [rowF, he, he', if_false, hj] at h
      have p1 := ptR_mem hψ hφ ha ((k' : ℕ) / 2) (by omega)
      have p2 := ptR_mem hψ hφ ha' ((k' : ℕ) / 2) (by omega)
      exact ptR_inj hψ hφ hφi hψi ha ha' _ (by omega) (hφi _ (by omega) p1 p2 h)
  have hrowmem : ∀ a v, v ∈ rowL φ ψ len a ↔ ∃ k, rowF φ ψ len a k = v := by
    intro a v; rw [rowL, List.mem_ofFn]
  refine ⟨(Ar 0).toList.map (rowL φ ψ len), by simp, ?_, ?_, ?_⟩
  · rw [List.nodup_flatten]
    constructor
    · intro p hp
      rw [List.mem_map] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      rw [mem_toList] at ha
      exact List.nodup_ofFn.2 fun k k' h => Fin.ext (hkey a ha a ha k k' h).1
    · rw [List.pairwise_map]
      refine (nodup_toList (Ar 0)).imp_of_mem fun {a a'} ha ha' hne v hv hv' => ?_
      rw [mem_toList] at ha ha'
      obtain ⟨k, rfl⟩ := (hrowmem a v).1 hv
      obtain ⟨k', hk'⟩ := (hrowmem a' _).1 hv'
      exact hne (hkey a ha a' ha' k k' hk'.symm).2
  · intro p hp
    rw [List.mem_map] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    rw [mem_toList] at ha
    refine ⟨?_, by simp [rowL]; omega, ?_, ?_⟩
    · rw [rowL, List.isChain_ofFn]
      intro i hi
      by_cases he : i % 2 = 0
      · have he' : ¬ (i + 1) % 2 = 0 := by omega
        have hd : (i + 1) / 2 = i / 2 := by omega
        simp only [rowF, he, he', if_true, if_false, hd]
        exact (hφ _ (by omega) _ (ptR_mem hψ hφ ha _ (by omega))).2
      · have he' : (i + 1) % 2 = 0 := by omega
        have hd : (i + 1) / 2 = i / 2 + 1 := by omega
        simp only [rowF, he, he', if_true, if_false, hd, ptR]
        exact (hψ _ (by omega) _ (hφ _ (by omega) _ (ptR_mem hψ hφ ha _ (by omega))).1).2
    · intro x hx
      rw [rowL, List.ofFn_succ, List.head?_cons] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx
      simpa [rowF, ptR] using ha
    · intro x hx
      rw [rowL, List.getLast?_eq_getElem?, List.length_ofFn, List.getElem?_ofFn] at hx
      simp only [Nat.add_sub_cancel, Nat.lt_add_one, dite_true, Option.mem_def,
        Option.some.injEq] at hx
      subst hx
      have h2 : (2 * len) % 2 = 0 := by omega
      have h3 : (2 * len) / 2 = len := by omega
      simp only [rowF, h2, if_true, h3]
      exact ptR_mem hψ hφ ha len le_rfl
  · intro v
    simp only [List.mem_flatten, List.mem_map, mem_toList]
    constructor
    · rintro ⟨p, ⟨a, ha, rfl⟩, hv⟩
      obtain ⟨k, rfl⟩ := (hrowmem a v).1 hv
      have hk := k.2
      by_cases he : (k : ℕ) % 2 = 0
      · exact Or.inl ⟨_, by omega, (hmem a ha k).1 he⟩
      · exact Or.inr ⟨_, by omega, (hmem a ha k).2 he⟩
    · rintro (⟨j, hj, hv⟩ | ⟨j, hj, hv⟩)
      · obtain ⟨a, ha, rfl⟩ := ptR_surj hψs hφs j hj v hv
        refine ⟨_, ⟨a, ha, rfl⟩, (hrowmem a _).2 ⟨⟨2 * j, by omega⟩, ?_⟩⟩
        have h2 : (2 * j) % 2 = 0 := by omega
        have h3 : (2 * j) / 2 = j := by omega
        simp only [rowF, h2, if_true, h3]
      · obtain ⟨u, hu, rfl⟩ := hφs j hj v hv
        obtain ⟨a, ha, rfl⟩ := ptR_surj hψs hφs j hj.le u hu
        refine ⟨_, ⟨a, ha, rfl⟩, (hrowmem a _).2 ⟨⟨2 * j + 1, by omega⟩, ?_⟩⟩
        have h2 : ¬ (2 * j + 1) % 2 = 0 := by omega
        have h3 : (2 * j + 1) / 2 = j := by omega
        simp only [rowF, h2, if_false, h3]

end Rows

end CKLOT
