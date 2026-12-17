/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipGrobRob

@[expose] public section

/-!
# Choosing the exceptional systems of the robustly decomposable graph (memoir §4.7, Step 3)

The balanced exceptional systems `J τ z` are localized with respect to a partition into `K f`
clusters. `exists_selection` chooses among them, without repetition,

* `r₃` systems for every interval `i < f` and style `h < f` (`JF`, all four clusters of style `h`);
* `sC` systems for every interval `i < 7` (`JC`, clusters of styles `0, 1, 0, 0`, so that they are
  different from those of `JF`).
-/

namespace CKLOT

open Finset
open scoped Classical

attribute [-instance] Subtype.instDecidableEq

universe u

theorem IsBES.mono_cl {V : Type*} [Fintype V] [DecidableEq V] {A A₀ B B₀ : Finset V} {K K' : ℕ}
    {Acl Bcl : Fin K → Finset V} {Acl' Bcl' : Fin K' → Finset V} {i₁ i₂ i₃ i₄ : Fin K}
    {j₁ j₂ j₃ j₄ : Fin K'} {ε₀ : ℝ} {J : Finset (List V)}
    (h : IsBES A A₀ B B₀ Acl Bcl i₁ i₂ i₃ i₄ ε₀ J) (h₁ : Acl i₁ ⊆ Acl' j₁) (h₂ : Acl i₂ ⊆ Acl' j₂)
    (h₃ : Bcl i₃ ⊆ Bcl' j₃) (h₄ : Bcl i₄ ⊆ Bcl' j₄) :
    IsBES A A₀ B B₀ Acl' Bcl' j₁ j₂ j₃ j₄ ε₀ J := by
  refine ⟨fun p hp v hv => ?_, h.inner, h.cover, fun u v huv hu hv => ?_, h.bal, h.small⟩
  · have := h.sub p hp v hv
    simp only [mem_union] at this ⊢
    rcases this with ((((a | a) | a) | a) | a) | a
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl a))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr a))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (h₁ a))))
    · exact Or.inl (Or.inl (Or.inr (h₂ a)))
    · exact Or.inl (Or.inr (h₃ a))
    · exact Or.inr (h₄ a)
  · rcases h.edgesAB u v huv hu hv with a | a | a | a
    · exact Or.inl ⟨h₁ a.1, h₂ a.2⟩
    · exact Or.inr (Or.inl ⟨h₂ a.1, h₁ a.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h₃ a.1, h₄ a.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h₄ a.1, h₃ a.2⟩))

/-- The cluster at position `t + 1` of the interval `i`. -/
def icl (K len : ℕ) [NeZero K] (i t : ℕ) : Fin K := cyc K (i * len + (t + 1))

theorem icl_inj {K len g : ℕ} [NeZero K] (hK : g * len = K) {i i' t t' : ℕ} (hi : i < g)
    (hi' : i' < g) (ht : t < len - 1) (ht' : t' < len - 1) (h : icl K len i t = icl K len i' t') :
    i = i' ∧ t = t' := by
  have key {i t : ℕ} (hi : i < g) (ht : t < len - 1) : (i * len + (t + 1)) % K = i * len + (t + 1) := by
    apply Nat.mod_eq_of_lt
    calc i * len + (t + 1) < i * len + len := by omega
      _ = (i + 1) * len := by ring
      _ ≤ g * len := Nat.mul_le_mul_right _ hi
      _ = K := hK
  have h₁ : i * len + (t + 1) = i' * len + (t' + 1) := by
    have := congrArg Fin.val h
    change (i * len + (t + 1)) % K = (i' * len + (t' + 1)) % K at this
    rwa [key hi ht, key hi' ht'] at this
  have h₂ : i = i' := by
    have := congrArg (· / len) h₁
    rwa [mul_comm i, mul_comm i', Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), add_zero, add_zero] at this
  subst h₂
  exact ⟨rfl, by omega⟩

abbrev Quad (n : ℕ) := Fin n × Fin n × Fin n × Fin n

theorem exists_selection {V : Type u} [Fintype V] [DecidableEq V] {K f r₃ sC tK : ℕ} [NeZero K]
    (hf : f ∣ K) (h7 : 7 ∣ K) (hf2 : 2 ≤ f) (hF : r₃ ≤ (K / f - 1) ^ 4 * tK)
    (hC : sC ≤ (K / 7 - 1) ^ 4 * tK) {Gu : SimpleGraph V} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} {Asub Bsub : Fin K → Fin f → Finset V} {ε₀ : ℝ}
    {A' B' : Fin (K * f) → Finset V} (hAs : ∀ i h, A' (finProdFinEquiv (i, h)) = Asub i h)
    (hBs : ∀ i h, B' (finProdFinEquiv (i, h)) = Bsub i h) (hAcl : ∀ i h, Asub i h ⊆ Acl i)
    (hBcl : ∀ i h, Bsub i h ⊆ Bcl i)
    (J : Quad (K * f) → Fin tK → Finset (List V))
    (hJ : ∀ τ z, IsPathSys Gu.Adj (J τ z) ∧ IsBES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ A' B'
      τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 ε₀ (J τ z))
    (hJd : ∀ τ z τ' z', (τ, z) ≠ (τ', z') → ∀ u v, psAdj (J τ z) u v → ¬ psAdj (J τ' z') u v) :
    ∃ (JF : Fin r₃ → Fin f → Fin f → Finset (List V)) (JC : Fin sC → Fin 7 → Fin 1 → Finset (List V)),
      BESFam Gu A₀ B₀ Acl Bcl Asub Bsub ε₀ r₃ f JF ∧
      BESFam Gu A₀ B₀ Acl Bcl (fun i (_ : Fin 1) => Acl i) (fun i _ => Bcl i) ε₀ sC 7 JC ∧
      ∀ i j, i ≠ j → ∀ u v, psAdj (allJ JF JC i) u v → ¬ psAdj (allJ JF JC j) u v := by
  have hfK : f * (K / f) = K := Nat.mul_div_cancel' hf
  have h7K : 7 * (K / 7) = K := Nat.mul_div_cancel' h7
  have cardQ (n : ℕ) : Fintype.card (Quad n × Fin tK) = n ^ 4 * tK := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  obtain ⟨φ⟩ : Nonempty (Fin r₃ ↪ Quad (K / f - 1) × Fin tK) :=
    Function.Embedding.nonempty_of_card_le (by rw [cardQ, Fintype.card_fin]; exact hF)
  obtain ⟨ψ⟩ : Nonempty (Fin sC ↪ Quad (K / 7 - 1) × Fin tK) :=
    Function.Embedding.nonempty_of_card_le (by rw [cardQ, Fintype.card_fin]; exact hC)
  let o : Fin f := ⟨0, by omega⟩
  let o' : Fin f := ⟨1, by omega⟩
  have hoo : o ≠ o' := fun h => absurd (congrArg Fin.val h) (by simp [o, o'])
  let e : Fin K × Fin f ≃ Fin (K * f) := finProdFinEquiv
  let τF (i : Fin f) (h : Fin f) (s : Quad (K / f - 1)) : Quad (K * f) :=
    (e (icl K (K / f) i s.1, h), e (icl K (K / f) i s.2.1, h), e (icl K (K / f) i s.2.2.1, h),
      e (icl K (K / f) i s.2.2.2, h))
  let τC (i : Fin 7) (s : Quad (K / 7 - 1)) : Quad (K * f) :=
    (e (icl K (K / 7) i s.1, o), e (icl K (K / 7) i s.2.1, o'), e (icl K (K / 7) i s.2.2.1, o),
      e (icl K (K / 7) i s.2.2.2, o))
  let key : (Fin r₃ × (Fin f × Fin f)) ⊕ (Fin sC × (Fin 1 × Fin 7)) → Quad (K * f) × Fin tK :=
    fun i => match i with
    | .inl i => (τF i.2.2 i.2.1 (φ i.1).1, (φ i.1).2)
    | .inr i => (τC i.2.2 (ψ i.1).1, (ψ i.1).2)
  have hkey : Function.Injective key := by
    rintro (⟨a, h, i⟩ | ⟨a, h, i⟩) (⟨a', h', i'⟩ | ⟨a', h', i'⟩) he
    · obtain ⟨⟨p₁, p₂, p₃, p₄⟩, pz⟩ : (e _ = e _ ∧ e _ = e _ ∧ e _ = e _ ∧ e _ = e _) ∧ _ = _ := by
        simpa only [key, τF, Prod.mk.injEq] using he
      obtain ⟨q₁, q₁'⟩ := Prod.mk.inj (e.injective p₁)
      obtain ⟨q₂, -⟩ := Prod.mk.inj (e.injective p₂)
      obtain ⟨q₃, -⟩ := Prod.mk.inj (e.injective p₃)
      obtain ⟨q₄, -⟩ := Prod.mk.inj (e.injective p₄)
      obtain ⟨s₁, t₁⟩ := icl_inj hfK i.2 i'.2 (φ a).1.1.2 (φ a').1.1.2 q₁
      obtain ⟨-, t₂⟩ := icl_inj hfK i.2 i'.2 (φ a).1.2.1.2 (φ a').1.2.1.2 q₂
      obtain ⟨-, t₃⟩ := icl_inj hfK i.2 i'.2 (φ a).1.2.2.1.2 (φ a').1.2.2.1.2 q₃
      obtain ⟨-, t₄⟩ := icl_inj hfK i.2 i'.2 (φ a).1.2.2.2.2 (φ a').1.2.2.2.2 q₄
      have ha : a = a' := φ.injective (Prod.ext (Prod.ext (Fin.ext t₁) (Prod.ext (Fin.ext t₂)
        (Prod.ext (Fin.ext t₃) (Fin.ext t₄)))) pz)
      rw [ha, q₁', Fin.ext s₁]
    · obtain ⟨⟨p₁, p₂, -, -⟩, -⟩ : (e _ = e _ ∧ e _ = e _ ∧ e _ = e _ ∧ e _ = e _) ∧ _ = _ := by
        simpa only [key, τF, τC, Prod.mk.injEq] using he
      exact (hoo ((Prod.mk.inj (e.injective p₁)).2.symm.trans (Prod.mk.inj (e.injective p₂)).2)).elim
    · obtain ⟨⟨p₁, p₂, -, -⟩, -⟩ : (e _ = e _ ∧ e _ = e _ ∧ e _ = e _ ∧ e _ = e _) ∧ _ = _ := by
        simpa only [key, τF, τC, Prod.mk.injEq] using he
      exact (hoo ((Prod.mk.inj (e.injective p₁)).2.trans (Prod.mk.inj (e.injective p₂)).2.symm)).elim
    · obtain ⟨⟨p₁, p₂, p₃, p₄⟩, pz⟩ : (e _ = e _ ∧ e _ = e _ ∧ e _ = e _ ∧ e _ = e _) ∧ _ = _ := by
        simpa only [key, τC, Prod.mk.injEq] using he
      obtain ⟨q₁, -⟩ := Prod.mk.inj (e.injective p₁)
      obtain ⟨q₂, -⟩ := Prod.mk.inj (e.injective p₂)
      obtain ⟨q₃, -⟩ := Prod.mk.inj (e.injective p₃)
      obtain ⟨q₄, -⟩ := Prod.mk.inj (e.injective p₄)
      obtain ⟨s₁, t₁⟩ := icl_inj h7K i.2 i'.2 (ψ a).1.1.2 (ψ a').1.1.2 q₁
      obtain ⟨-, t₂⟩ := icl_inj h7K i.2 i'.2 (ψ a).1.2.1.2 (ψ a').1.2.1.2 q₂
      obtain ⟨-, t₃⟩ := icl_inj h7K i.2 i'.2 (ψ a).1.2.2.1.2 (ψ a').1.2.2.1.2 q₃
      obtain ⟨-, t₄⟩ := icl_inj h7K i.2 i'.2 (ψ a).1.2.2.2.2 (ψ a').1.2.2.2.2 q₄
      have ha : a = a' := ψ.injective (Prod.ext (Prod.ext (Fin.ext t₁) (Prod.ext (Fin.ext t₂)
        (Prod.ext (Fin.ext t₃) (Fin.ext t₄)))) pz)
      rw [ha, Subsingleton.elim h h', Fin.ext s₁]
  have hA (i h) : A' (e (i, h)) = Asub i h := hAs i h
  have hB (i h) : B' (e (i, h)) = Bsub i h := hBs i h
  have hpos {len i t : ℕ} (ht : t < len - 1) :
      ∃ t', 1 ≤ t' ∧ t' < len ∧ icl K len i t = cyc K (i * len + t') :=
    ⟨t + 1, by omega, by omega, rfl⟩
  refine ⟨fun a i h => J (τF i h (φ a).1) (φ a).2, fun a i _ => J (τC i (ψ a).1) (ψ a).2,
    ⟨fun a i h => (hJ _ _).1, ⟨fun a i h => (icl K (K / f) i (φ a).1.1, icl K (K / f) i (φ a).1.2.1,
      icl K (K / f) i (φ a).1.2.2.1, icl K (K / f) i (φ a).1.2.2.2), fun a i h => ⟨?_, ?_, ?_⟩⟩⟩,
    ⟨fun a i h => (hJ _ _).1, ⟨fun a i h => (icl K (K / 7) i (ψ a).1.1, icl K (K / 7) i (ψ a).1.2.1,
      icl K (K / 7) i (ψ a).1.2.2.1, icl K (K / 7) i (ψ a).1.2.2.2), fun a i h => ⟨?_, ?_, ?_⟩⟩⟩, ?_⟩
  · refine (hJ (τF i h (φ a).1) (φ a).2).2.mono_cl ?_ ?_ ?_ ?_
    · exact (hA _ _).trans_subset (hAcl _ _)
    · exact (hA _ _).trans_subset (hAcl _ _)
    · exact (hB _ _).trans_subset (hBcl _ _)
    · exact (hB _ _).trans_subset (hBcl _ _)
  · intro p hp v hv
    have := (hJ (τF i h (φ a).1) (φ a).2).2.sub p hp v hv
    simp only [τF, hA, hB] at this
    exact this
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact hpos (φ a).1.1.2
    · exact hpos (φ a).1.2.1.2
    · exact hpos (φ a).1.2.2.1.2
    · exact hpos (φ a).1.2.2.2.2
  · refine (hJ (τC i (ψ a).1) (ψ a).2).2.mono_cl ?_ ?_ ?_ ?_
    · exact (hA _ _).trans_subset (hAcl _ _)
    · exact (hA _ _).trans_subset (hAcl _ _)
    · exact (hB _ _).trans_subset (hBcl _ _)
    · exact (hB _ _).trans_subset (hBcl _ _)
  · refine (((hJ (τC i (ψ a).1) (ψ a).2).2.mono_cl (Acl' := Acl) (Bcl' := Bcl) ?_ ?_ ?_ ?_).sub)
    · exact (hA _ _).trans_subset (hAcl _ _)
    · exact (hA _ _).trans_subset (hAcl _ _)
    · exact (hB _ _).trans_subset (hBcl _ _)
    · exact (hB _ _).trans_subset (hBcl _ _)
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact hpos (ψ a).1.1.2
    · exact hpos (ψ a).1.2.1.2
    · exact hpos (ψ a).1.2.2.1.2
    · exact hpos (ψ a).1.2.2.2.2
  · intro i j hij u v h h'
    have hne : key i ≠ key j := hkey.ne hij
    refine hJd (key i).1 (key i).2 (key j).1 (key j).2 hne u v ?_ ?_
    · rcases i with i | i <;> exact h
    · rcases j with j | j <;> exact h'

end CKLOT
