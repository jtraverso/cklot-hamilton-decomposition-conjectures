/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma461

/-!
# Lemma 4.6.1 with the density defect `μ`

`bip_cyclic_core` and `lemma_4_6_1` of PALOMAR-2026-12-11-000031 treat the memoir's Lemma 4.6.1 with
`μ = 0` and lower degree bounds only. Step 7 of §4.7 (Theorem 1.3.5) needs `μ > 0`, where the degrees
between the clusters are close to `(1 - μ) m` from both sides.

* `bip_cyclic_core_mu`: the cluster-level statement with degrees in `[δ, Δ]`,
  `(1 - μ - η) m ≤ δ - 2r` and `Δ ≤ (1 - μ + η) m`.
* `lemma_4_6_1_mu`: the approximate decomposition lemma with the same bounds.

The proofs follow those of the two theorems of that entry; what changes is the treatment of the upper
degree bounds. All auxiliary lemmas are imported.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

universe u

variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 8000000 in
/-- **Lemma 4.6.1 at cluster level**, with the density defect `μ`. -/
theorem bip_cyclic_core_mu (K n : ℕ) (hK : 0 < K) (hKe : Even K) (hn : n + 1 = 2 * K)
    (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 16) (hε : 0 < ε) (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (c m r δ Δ ℓ U₁ : ℕ) (μ η ρ : ℝ)
      (Acl Bcl : Fin K → Finset X) (R : X → X → Prop)
      (F : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → List (X × X)),
      N ≤ m → (∀ i, #(Acl i) = m) → (∀ i, #(Bcl i) = m) →
      (Pairwise fun i j => Disjoint (Acl i) (Acl j)) →
      (Pairwise fun i j => Disjoint (Bcl i) (Bcl j)) → (∀ i j, Disjoint (Acl i) (Bcl j)) →
      (∀ x, (∃ a, x ∈ Acl a) ∨ ∃ b, x ∈ Bcl b) → (∀ u w, R u w → R w u) →
      (∀ a b, ∀ u ∈ Acl a, δ ≤ #((Bcl b).filter (R u ·))) →
      (∀ a b, ∀ w ∈ Bcl b, δ ≤ #((Acl a).filter (R · w))) →
      (∀ a b, ∀ u ∈ Acl a, #((Bcl b).filter (R u ·)) ≤ Δ) →
      (∀ a b, ∀ w ∈ Bcl b, #((Acl a).filter (R · w)) ≤ Δ) →
      (∀ s, (F s).Nodup) →
      (∀ s, ∀ e ∈ F s, ∀ e' ∈ F s, (e.1 = e'.1 ∨ e.2 = e'.2) → e = e') →
      (∀ s, ∀ e ∈ F s, (e.1 ∈ Acl s.2.1.1 ∨ e.1 ∈ Acl s.2.1.2.1) ∧
        (e.2 ∈ Bcl s.2.1.2.2.1 ∨ e.2 ∈ Bcl s.2.1.2.2.2)) →
      (∀ s, (F s).length ≤ ℓ) →
      (∀ y, #(univ.filter fun s => ∃ e ∈ F s, e.2 = y) ≤ U₁) →
      m + 4 * r ≤ 2 * δ → U₁ + 3 * ℓ < r →
      2 * r * (4 * (2 * ℓ)) + 2 * (2 * (K / 2 * (K ^ 4 * c)) * (2 * ℓ)) < r * m →
      2 * r ≤ δ → 0 ≤ μ → 0 ≤ η → (1 - μ - η) * m ≤ ((δ - 2 * r : ℕ) : ℝ) →
      (Δ : ℝ) ≤ (1 - μ + η) * m → μ + η ≤ ε ^ 2 / 16 →
      ((12 * K ^ 3 * c : ℕ) : ℝ) ≤ ε ^ 2 * p * m / 16 → ((4 * ℓ : ℕ) : ℝ) ≤ p * m / 16 →
      η + 2 * p + (2 * ((12 * K ^ 3 * c : ℕ) : ℝ) + 2) / m ≤ ρ / 8 → ρ ≤ 1 / 8 →
      ((K ^ 4 * c : ℕ) : ℝ) ≤ (1 - μ - ρ) * m → 1024 / p ^ 2 ≤ m →
      (ℓ : ℝ) ≤ (p ^ 3 * ε / 32768) ^ 3 * (m / 2) →
      ∃ (σ : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → Equiv.Perm X)
        (T : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → List X)
        (a : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → X → X),
        (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (fun u w => σ s u = w) (T s) ∧
          ((F s).map fun e => a s e.2).Sublist (T s)) ∧
        (∀ s, ∀ e ∈ F s, σ s e.1 = e.2 ∧ σ s e.2 = a s e.2 ∧ (∃ i, a s e.2 ∈ Acl i) ∧
          ∀ e' ∈ F s, a s e.2 ≠ e'.1) ∧
        (∀ s, ∀ e ∈ F s, ∀ e' ∈ F s, a s e.2 = a s e'.2 → e = e') ∧
        (∀ s u, (∀ e ∈ F s, e.1 ≠ u) → R u (σ s u) ∧
          (((∃ i, u ∈ Acl i) ∧ ∃ i, σ s u ∈ Bcl i) ∨ ((∃ i, u ∈ Bcl i) ∧ ∃ i, σ s u ∈ Acl i))) ∧
        (∀ s s' u u', s ≠ s' → (∀ e ∈ F s, e.1 ≠ u) → (∀ e ∈ F s', e.1 ≠ u') →
          ¬ (u' = u ∧ σ s' u' = σ s u) ∧ ¬ (u' = σ s u ∧ σ s' u' = u)) := by
  obtain ⟨N, hN⟩ := exists_gen_cyclic_hamilton.{u} n p ε hp hp1 hε hε'
  refine ⟨N, ?_⟩
  intro X _ _ c m r δ Δ ℓ U₁ μ η ρ Acl Bcl R F hNm hA hB hAA hBB hAB hcov hRs hδA hδB hΔA hΔB hFnd hFinj hFcl
    hFℓ hFU hres hUr havail h2r hμ0 hη0 hηδ hΔ hηε hPε he₀ hρ hρ8 hq hm hℓ
  -- reserves
  obtain ⟨E1, E2, hE1, hE2, h1U, h1W, h2U, h2W, h12⟩ :=
    exists_bip_reserves R Acl Bcl hA hB hδA hδB hres
  have hE1' : ∀ a b, ∀ p ∈ E1 a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b :=
    fun a b p hp => ⟨(hE1 a b p hp).1, (hE1 a b p hp).2.1⟩
  have hE2' : ∀ a b, ∀ p ∈ E2 a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b :=
    fun a b p hp => ⟨(hE2 a b p hp).1, (hE2 a b p hp).2.1⟩
  have hresR : ∀ (E : Fin K → Fin K → Finset (X × X)),
      (∀ a b, ∀ p ∈ E a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b ∧ R p.1 p.2) →
      ∀ u w, resRel E u w → R u w := by
    intro E hE u w h
    obtain ⟨a, b, h | h⟩ := h
    · exact (hE a b _ h).2.2
    · exact hRs _ _ (hE a b _ h).2.2
  -- index sets
  set eQ := Fintype.equivFin (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c) with heQ
  have hQv : Fintype.card (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c) =
      K / 2 * (K ^ 4 * c) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  set SA : Finset X := univ.filter fun x => ∃ a, x ∈ Acl a with hSA
  -- hypotheses of Lemma 5.5.3
  have hEside : ∀ g, ∀ e ∈ (F (eQ.symm g)).toFinset, e.1 ∈ SA ∧ e.2 ∉ SA := by
    intro g e he
    rw [List.mem_toFinset] at he
    obtain ⟨h1, h2⟩ := hFcl _ e he
    refine ⟨mem_filter.2 ⟨mem_univ _, h1.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)⟩, ?_⟩
    rw [mem_filter]
    rintro ⟨-, a', ha'⟩
    rcases h2 with h | h
    · exact disjoint_left.1 (hAB a' _) ha' h
    · exact disjoint_left.1 (hAB a' _) ha' h
  have hU : ∀ y, #(univ.filter fun g => ∃ e ∈ (F (eQ.symm g)).toFinset, e.2 = y) ≤ U₁ := by
    intro y
    have : #(univ.filter fun g => ∃ e ∈ (F (eQ.symm g)).toFinset, e.2 = y) =
        #(univ.filter fun s => ∃ e ∈ F s, e.2 = y) := by
      refine card_equiv eQ.symm fun g => ?_
      simp
    rw [this]; exact hFU y
  have hcand : ∀ g (t₁ t₂ : Fin (n + 1)),
      ((∃ a, labN hn (eQ.symm g).1 t₁ = Sum.inl a) ↔ ¬ ∃ a, labN hn (eQ.symm g).1 t₂ = Sum.inl a) →
      ∀ W : Finset X, #W ≤ 4 * (2 * ℓ) → ∀ U : Finset (X × X),
        #U ≤ 2 * Fintype.card (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c) * (2 * ℓ) →
      ∃ f : X × X, f.1 ∈ clN hn Acl Bcl (eQ.symm g).1 t₁ ∧ f.2 ∈ clN hn Acl Bcl (eQ.symm g).1 t₂ ∧
        resRel E2 f.1 f.2 ∧ f.1 ∉ W ∧ f.2 ∉ W ∧ f ∉ U := by
    intro g t₁ t₂ hs W hW U hU'
    rw [hQv] at hU'
    rcases opp_labels hs with ⟨a, b, h2, h1⟩ | ⟨a, b, h2, h1⟩
    · obtain ⟨q, hq, k1, k2, k3, k4⟩ :=
        exists_avail_pair (hA a) (hE2' a b) (h2U a b) (h2W a b) havail W hW U hU'
      refine ⟨q.swap, ?_, ?_, ⟨a, b, Or.inr (by simpa using hq)⟩, k2, k1, k4⟩
      · show q.2 ∈ Sum.elim Acl Bcl (labN hn _ t₁)
        rw [h1]; exact (hE2' a b q hq).2
      · show q.1 ∈ Sum.elim Acl Bcl (labN hn _ t₂)
        rw [h2]; exact (hE2' a b q hq).1
    · obtain ⟨q, hq, k1, k2, k3, k4⟩ :=
        exists_avail_pair (hA a) (hE2' a b) (h2U a b) (h2W a b) havail W hW U hU'
      refine ⟨q, ?_, ?_, ⟨a, b, Or.inl hq⟩, k1, k2, k3⟩
      · show q.1 ∈ Sum.elim Acl Bcl (labN hn _ t₁)
        rw [h1]; exact (hE2' a b q hq).1
      · show q.2 ∈ Sum.elim Acl Bcl (labN hn _ t₂)
        rw [h2]; exact (hE2' a b q hq).2
  -- Lemma 5.5.3
  obtain ⟨a, bal, ha1, ha2, hb1, hb2, hq1, hq2, hq3, hq4, hrk, hnt, hclu⟩ :=
    exists_bal_ext (Q := Fintype.card (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c))
      (k := n + 1) (fun g => clN hn Acl Bcl (eQ.symm g).1)
      (fun g => posN hn Acl Bcl (eQ.symm g).1)
      (fun g v => mem_clN_posN hn (hcov v))
      (fun g => clN_disjoint hn hAA hBB hAB _) SA
      (fun g t => ∃ a, labN hn (eQ.symm g).1 t = Sum.inl a)
      (fun g t v hv => by
        rw [hSA, mem_filter]
        simp only [mem_univ, true_and]
        exact side_of_mem hn hAA hBB hAB hv)
      (fun g t => side_rot hn _ t)
      (fun g => (F (eQ.symm g)).toFinset) (fun g => Acl (eQ.symm g).2.1.1) (resRel E1) (resRel E2)
      ℓ U₁ r (2 * Fintype.card (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c) * (2 * ℓ))
      hEside
      (fun g e he e' he' h => hFinj _ e (List.mem_toFinset.1 he) e' (List.mem_toFinset.1 he')
        (Or.inl h))
      (fun g e he e' he' h => hFinj _ e (List.mem_toFinset.1 he) e' (List.mem_toFinset.1 he')
        (Or.inr h))
      (fun g x hx => mem_filter.2 ⟨mem_univ _, _, hx⟩)
      (fun g => (List.toFinset_card_le _).trans (hFℓ _))
      (fun g e he => by
        obtain ⟨-, h2⟩ := hFcl _ e (List.mem_toFinset.1 he)
        rcases h2 with h | h
        · exact (card_resRel_B hAA hBB hAB hE1' h1W _ h).ge
        · exact (card_resRel_B hAA hBB hAB hE1' h1W _ h).ge)
      hU hUr hcand le_rfl
  -- restatements for the indices `s`
  have sa1 : ∀ s, ∀ e ∈ F s, a (eQ s) e.2 ∈ Acl s.2.1.1 ∧ resRel E1 e.2 (a (eQ s) e.2) ∧
      ∀ e' ∈ F s, a (eQ s) e.2 ≠ e'.1 ∧ a (eQ s) e.2 ≠ e'.2 := by
    intro s e he
    have := ha1 (eQ s) e (by simpa using he)
    simp only [Equiv.symm_apply_apply, List.mem_toFinset] at this
    exact this
  have sa2 : ∀ s s', s ≠ s' → ∀ e ∈ F s, ∀ e' ∈ F s', e.2 = e'.2 →
      a (eQ s) e.2 ≠ a (eQ s') e'.2 := by
    intro s s' hss e he e' he' h
    exact ha2 (eQ s) (eQ s') (eQ.injective.ne hss) e (by simpa using he) e' (by simpa using he') h
  have sb1 : ∀ s, ∀ d ∈ headExt (F s).toFinset (a (eQ s)),
      resRel E2 (bal (eQ s) d).1 (bal (eQ s) d).2 := by
    intro s d hd
    exact hb1 (eQ s) d (by simpa using hd)
  have sb2 : ∀ s s', s ≠ s' → ∀ d ∈ headExt (F s).toFinset (a (eQ s)),
      ∀ d' ∈ headExt (F s').toFinset (a (eQ s')),
      bal (eQ s) d ≠ bal (eQ s') d' ∧ bal (eQ s) d ≠ (bal (eQ s') d').swap := by
    intro s s' hss d hd d' hd'
    exact hb2 (eQ s) (eQ s') (eQ.injective.ne hss) d (by simpa using hd) d' (by simpa using hd')
  have sq1 : ∀ s, ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)),
      ∀ q' ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.1 = q'.1 → q = q' := by
    intro s q hq q' hq'
    exact hq1 (eQ s) q (by simpa using hq) q' (by simpa using hq')
  have sq2 : ∀ s, ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)),
      ∀ q' ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.2 = q'.2 → q = q' := by
    intro s q hq q' hq'
    exact hq2 (eQ s) q (by simpa using hq) q' (by simpa using hq')
  have sq3 : ∀ s, ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.1 ≠ q.2 := by
    intro s q hq
    exact hq3 (eQ s) q (by simpa using hq)
  have sq4 : ∀ s t, #((balExt (F s).toFinset (a (eQ s)) (bal (eQ s))).filter
        (·.1 ∈ clN hn Acl Bcl s.1 t)) =
      #((balExt (F s).toFinset (a (eQ s)) (bal (eQ s))).filter
        (·.2 ∈ clN hn Acl Bcl s.1 (finRotate (n + 1) t))) := by
    intro s t
    simpa using hq4 (eQ s) t
  have srk : ∀ s, ∃ rk : X → ℕ, ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)),
      rk q.2 < rk q.1 := by
    intro s
    simpa using hrk (eQ s)
  have snt : ∀ s, ∀ e ∈ F s, ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)),
      q.1 ≠ a (eQ s) e.2 := by
    intro s e he q hq
    exact hnt (eQ s) e (by simpa using he) q (by simpa using hq)
  have sclu : ∀ s, ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), ∀ t,
      (q.1 ∈ clN hn Acl Bcl s.1 t ∨ q.2 ∈ clN hn Acl Bcl s.1 t) →
      ∃ v, (v ∈ Acl s.2.1.1 ∨ ∃ e ∈ F s, v = e.1 ∨ v = e.2) ∧
        nearR t (posN hn Acl Bcl s.1 v) := by
    intro s q hq t ht
    have := hclu (eQ s) q (by simpa using hq) t (by simpa using ht)
    simpa [nearR] using this
  -- head arcs are arcs of the balanced extension
  have hmemE : ∀ s, ∀ e ∈ F s, e ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)) :=
    fun s e he => mem_balExt.2 (Or.inl (mem_headExt.2 (Or.inl (List.mem_toFinset.2 he))))
  have hmemH : ∀ s, ∀ e ∈ F s, (e.2, a (eQ s) e.2) ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)) :=
    fun s e he => mem_balExt.2 (Or.inl (mem_headExt.2 (Or.inr ⟨e, List.mem_toFinset.2 he, rfl⟩)))
  have hainj : ∀ s, ∀ e ∈ F s, ∀ e' ∈ F s, a (eQ s) e.2 = a (eQ s) e'.2 → e = e' := by
    intro s e he e' he' h
    have := sq2 s _ (hmemH s e he) _ (hmemH s e' he') h
    exact hFinj s e he e' he' (Or.inr (Prod.ext_iff.1 this).1)
  -- position of a vertex of a labelled cluster
  have hposL : ∀ (j : ℕ) (v : X) (l : Fin K ⊕ Fin K), v ∈ Sum.elim Acl Bcl l →
      posN hn Acl Bcl j v = posL hn j l :=
    fun j v l h => posN_eq hn hAA hBB hAB ((mem_clN_posL hn).2 h)
  -- degrees between consecutive clusters
  set R' : X → X → Prop := fun x y => R x y ∧ ¬ resRel E1 x y ∧ ¬ resRel E2 x y with hR'
  have hR's : ∀ x y, R' x y → R' y x := fun x y h =>
    ⟨hRs _ _ h.1, fun h' => h.2.1 h'.symm, fun h' => h.2.2 h'.symm⟩
  have hdegcl : ∀ (j : ℕ) (t t' : Fin (n + 1)),
      ((∃ a, labN hn j t' = Sum.inl a) ↔ ¬ ∃ a, labN hn j t = Sum.inl a) →
      ∀ x ∈ clN hn Acl Bcl j t, (1 - μ - η) * m ≤ (#((clN hn Acl Bcl j t').filter (R' x ·)) : ℝ) ∧
        (#((clN hn Acl Bcl j t').filter (R' x ·)) : ℝ) ≤ (1 - μ + η) * m := by
    intro j t t' hs x hx
    have ho := opp_labels hs
    obtain ⟨d1, -⟩ := deg_opp hAA hBB hAB hRs hδA hδB hE1' h1U h1W ho hx
    obtain ⟨-, d2⟩ := deg_opp hAA hBB hAB hRs (δ := δ) hδA hδB hE1' h1U h1W ho hx
    obtain ⟨-, d3⟩ := deg_opp hAA hBB hAB hRs (δ := δ) hδA hδB hE2' h2U h2W ho hx
    have h3 := card_filter_le_three (Sum.elim Acl Bcl (labN hn j t')) (R x ·) (R' x ·)
      (resRel E1 x ·) (resRel E2 x ·) (fun w _ hw => by
        by_cases k1 : resRel E1 x w
        · exact Or.inr (Or.inl k1)
        by_cases k2 : resRel E2 x w
        · exact Or.inr (Or.inr k2)
        exact Or.inl ⟨hw, k1, k2⟩)
    constructor
    · have : δ - 2 * r ≤ #((Sum.elim Acl Bcl (labN hn j t')).filter (R' x ·)) := by
        omega
      exact hηδ.trans (by exact_mod_cast this)
    · have hup : #((Sum.elim Acl Bcl (labN hn j t')).filter (R x ·)) ≤ Δ := by
        have hx' : x ∈ Sum.elim Acl Bcl (labN hn j t) := hx
        rcases ho with ⟨a, b, e, e'⟩ | ⟨a, b, e, e'⟩
        · rw [e] at hx'
          rw [e']
          exact hΔA a b x hx'
        · rw [e] at hx'
          rw [e']
          refine (card_le_card fun w hw => ?_).trans (hΔB a b x hx')
          obtain ⟨h₁, h₂⟩ := mem_filter.1 hw
          exact mem_filter.2 ⟨h₁, hRs _ _ h₂⟩
      have h₄ : #((clN hn Acl Bcl j t').filter (R' x ·)) ≤ Δ :=
        (card_le_card fun w hw => mem_filter.2 ⟨(mem_filter.1 hw).1, (mem_filter.1 hw).2.1⟩).trans hup
      exact (Nat.cast_le.2 h₄).trans hΔ
  -- the groups
  set eqc := Fintype.equivFin ((Fin K × Fin K × Fin K × Fin K) × Fin c) with heqc
  have hqv : Fintype.card ((Fin K × Fin K × Fin K × Fin K) × Fin c) = K ^ 4 * c := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hgrp : ∀ j : Fin (K / 2), ∃ τ : Fin (Fintype.card ((Fin K × Fin K × Fin K × Fin K) × Fin c)) →
      Equiv.Perm X, ∃ T' : Fin (Fintype.card ((Fin K × Fin K × Fin K × Fin K) × Fin c)) → List X,
      (∀ i, (T' i).Nodup ∧ (∀ v, v ∈ T' i) ∧ CycChain (fun u w => τ i u = w) (T' i) ∧
        ((F (j, eqc.symm i)).map fun e => a (eQ (j, eqc.symm i)) e.2).Sublist (T' i)) ∧
      (∀ i x y, (τ i).SameCycle x y) ∧
      (∀ i, ∀ q ∈ balExt (F (j, eqc.symm i)).toFinset (a (eQ (j, eqc.symm i)))
        (bal (eQ (j, eqc.symm i))), τ i q.1 = q.2) ∧
      (∀ i x, (∀ q ∈ balExt (F (j, eqc.symm i)).toFinset (a (eQ (j, eqc.symm i)))
        (bal (eQ (j, eqc.symm i))), q.1 ≠ x) → grpN hn Acl Bcl j R' x (τ i x)) ∧
      (∀ i i' x, i ≠ i' → (∀ q ∈ balExt (F (j, eqc.symm i)).toFinset (a (eQ (j, eqc.symm i)))
        (bal (eQ (j, eqc.symm i))), q.1 ≠ x) →
        (∀ q ∈ balExt (F (j, eqc.symm i')).toFinset (a (eQ (j, eqc.symm i')))
        (bal (eQ (j, eqc.symm i'))), q.1 ≠ x) → τ i x ≠ τ i' x) := by
    intro j
    refine hN m _ (12 * K ^ 3 * c) (4 * ℓ) μ η ρ (clN hn Acl Bcl j) (grpN hn Acl Bcl j R')
      (fun i => balExt (F (j, eqc.symm i)).toFinset (a (eQ (j, eqc.symm i)))
        (bal (eQ (j, eqc.symm i))))
      (fun i => MsN hn j (eqc.symm i).1) (fun i => posL hn j (Sum.inl (eqc.symm i).1.1))
      hNm ?_ (clN_disjoint hn hAA hBB hAB j) (fun x => exists_clN hn (hcov x))
      (fun x y h => h.2) ?_ ?_ ?_ (fun i => srk _) ?_ ?_ ?_ ?_ ?_ hμ0 hη0 hηε hPε
      he₀ (by simpa using hρ) hρ8 ?_ hm _ ?_ ?_ ?_
    · intro t
      unfold clN
      rcases labN hn j t with a | b
      · exact hA a
      · exact hB b
    · -- out-degrees
      intro t x hx
      have hc : (clN hn Acl Bcl j (finRotate (n + 1) t)).filter (grpN hn Acl Bcl j R' x ·) =
          (clN hn Acl Bcl j (finRotate (n + 1) t)).filter (R' x ·) :=
        filter_congr fun w hw => ⟨fun h => h.1, fun h => ⟨h, t, hx, hw⟩⟩
      rw [hc]
      obtain ⟨k1, k2⟩ := hdegcl j t _ (side_rot hn j t) x hx
      exact ⟨k1, k2⟩
    · -- in-degrees
      intro t y hy
      have hc : (clN hn Acl Bcl j t).filter (grpN hn Acl Bcl j R' · y) =
          (clN hn Acl Bcl j t).filter (R' y ·) :=
        filter_congr fun w hw => ⟨fun h => hR's _ _ h.1, fun h => ⟨hR's _ _ h, t, hw, hy⟩⟩
      rw [hc]
      have hs : (∃ a, labN hn j t = Sum.inl a) ↔
          ¬ ∃ a, labN hn j (finRotate (n + 1) t) = Sum.inl a := by
        exact ⟨fun h h' => (side_rot hn j t).1 h' h,
          fun h => by_contra fun hX => h ((side_rot hn j t).2 hX)⟩
      obtain ⟨k1, k2⟩ := hdegcl j _ t hs y hy
      exact ⟨k1, k2⟩
    · exact ⟨fun i => sq1 _, fun i => sq2 _, fun i => sq3 _, fun i t => sq4 _ t⟩
    · intro i
      exact mem_filter.2 ⟨mem_univ _, Sum.inl (eqc.symm i).1.1, by simp [quadLabs], Or.inl rfl⟩
    · -- tails of the path sequences
      intro i q hq t ht
      obtain ⟨v, hv, hnr⟩ := sclu _ q hq t (Or.inl ht)
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have hF := hFcl (j, eqc.symm i)
      rcases hv with hv | ⟨e, he, rfl | rfl⟩
      · exact ⟨Sum.inl (eqc.symm i).1.1, by simp [quadLabs], by rwa [← hposL j v (Sum.inl (eqc.symm i).1.1) hv]⟩
      · rcases (hF e he).1 with h | h
        · exact ⟨Sum.inl (eqc.symm i).1.1, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
        · exact ⟨Sum.inl (eqc.symm i).1.2.1, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
      · rcases (hF e he).2 with h | h
        · exact ⟨Sum.inr (eqc.symm i).1.2.2.1, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
        · exact ⟨Sum.inr (eqc.symm i).1.2.2.2, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
    · -- heads of the path sequences
      intro i q hq t ht
      obtain ⟨v, hv, hnr⟩ := sclu _ q hq t (Or.inr ht)
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have hF := hFcl (j, eqc.symm i)
      rcases hv with hv | ⟨e, he, rfl | rfl⟩
      · exact ⟨Sum.inl (eqc.symm i).1.1, by simp [quadLabs], by rwa [← hposL j v (Sum.inl (eqc.symm i).1.1) hv]⟩
      · rcases (hF e he).1 with h | h
        · exact ⟨Sum.inl (eqc.symm i).1.1, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
        · exact ⟨Sum.inl (eqc.symm i).1.2.1, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
      · rcases (hF e he).2 with h | h
        · exact ⟨Sum.inr (eqc.symm i).1.2.2.1, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
        · exact ⟨Sum.inr (eqc.symm i).1.2.2.2, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
    · -- at most `12 K³ c` path sequences near any cluster
      intro t
      have : #(univ.filter fun i : Fin (Fintype.card ((Fin K × Fin K × Fin K × Fin K) × Fin c)) =>
          t ∈ MsN hn j (eqc.symm i).1) =
          #(univ.filter fun s : (Fin K × Fin K × Fin K × Fin K) × Fin c => t ∈ MsN hn j s.1) := by
        refine card_equiv eqc.symm fun i => ?_
        simp
      rw [this]
      exact card_filter_MsN_le hn j t
    · intro i t
      refine (card_filter_le _ _).trans ((card_balExt_le _ _ _).trans ?_)
      have := (List.toFinset_card_le (F (j, eqc.symm i))).trans (hFℓ (j, eqc.symm i))
      omega
    · rw [hqv]; exact hq
    · intro i
      refine List.Nodup.map_on (fun e he e' he' h => hainj _ e he e' he' h) (hFnd _)
    · intro i x hx
      rw [List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      refine ⟨(mem_clN_posL hn).2 (sa1 _ e he).1, fun q hq => snt _ e he q hq⟩
    · intro i
      rw [List.length_map]
      exact (Nat.cast_le.2 (hFℓ _)).trans hℓ
  choose τ T' hT1 hT2 hT3 hT4 hT5 using hgrp
  -- the final data
  have hs_eq : ∀ s : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c,
      (s.1, eqc.symm (eqc s.2)) = s := fun s => by simp
  -- arcs along `C_j` cross the sides
  have hcross : ∀ (j : ℕ) u w, grpN hn Acl Bcl j R' u w →
      ((∃ i, u ∈ Acl i) ∧ ∃ i, w ∈ Bcl i) ∨ ((∃ i, u ∈ Bcl i) ∧ ∃ i, w ∈ Acl i) := by
    intro j u w h
    obtain ⟨-, t, h1, h2⟩ := h
    unfold clN at h1 h2
    rcases opp_labels (side_rot hn j t) with ⟨a, b, e1, e2⟩ | ⟨a, b, e1, e2⟩
    · rw [e1] at h1; rw [e2] at h2
      exact Or.inl ⟨⟨a, h1⟩, ⟨b, h2⟩⟩
    · rw [e1] at h1; rw [e2] at h2
      exact Or.inr ⟨⟨b, h1⟩, ⟨a, h2⟩⟩
  -- the three kinds of non-fictive arcs
  have hkind : ∀ s u y, (∀ e ∈ F s, e.1 ≠ u) → τ s.1 (eqc s.2) u = y →
      (resRel E1 u y ∧ ∃ e ∈ F s, u = e.2 ∧ y = a (eQ s) e.2) ∨
      (resRel E2 u y ∧ ∃ d ∈ headExt (F s).toFinset (a (eQ s)),
        (u, y) = bal (eQ s) d) ∨
      (grpN hn Acl Bcl s.1 R' u y ∧ τ s.1 (eqc s.2) u = y ∧
        ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.1 ≠ u) := by
    intro s u y hu hy
    subst hy
    have k3 := hT3 s.1 (eqc s.2)
    rw [hs_eq] at k3
    have k4 := hT4 s.1 (eqc s.2)
    rw [hs_eq] at k4
    by_cases ht : ∃ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.1 = u
    · obtain ⟨q, hq, rfl⟩ := ht
      have hτ := k3 q hq
      rcases mem_balExt.1 hq with hq' | ⟨d, hd, rfl⟩
      · rcases mem_headExt.1 hq' with hq'' | ⟨e, he, rfl⟩
        · exact absurd rfl (hu q (List.mem_toFinset.1 hq''))
        · left
          have he' := List.mem_toFinset.1 he
          rw [hτ]
          exact ⟨(sa1 s e he').2.1, e, he', rfl, rfl⟩
      · right; left
        rw [hτ]
        exact ⟨sb1 s d hd, d, hd, rfl⟩
    · push Not at ht
      right; right
      exact ⟨k4 u ht, rfl, ht⟩
  -- same orientation
  have hdis : ∀ s s' x y, s ≠ s' →
      ((resRel E1 x y ∧ ∃ e ∈ F s, x = e.2 ∧ y = a (eQ s) e.2) ∨
        (resRel E2 x y ∧ ∃ d ∈ headExt (F s).toFinset (a (eQ s)), (x, y) = bal (eQ s) d) ∨
        (grpN hn Acl Bcl s.1 R' x y ∧ τ s.1 (eqc s.2) x = y ∧
          ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.1 ≠ x)) →
      ((resRel E1 x y ∧ ∃ e ∈ F s', x = e.2 ∧ y = a (eQ s') e.2) ∨
        (resRel E2 x y ∧ ∃ d ∈ headExt (F s').toFinset (a (eQ s')), (x, y) = bal (eQ s') d) ∨
        (grpN hn Acl Bcl s'.1 R' x y ∧ τ s'.1 (eqc s'.2) x = y ∧
          ∀ q ∈ balExt (F s').toFinset (a (eQ s')) (bal (eQ s')), q.1 ≠ x)) → False := by
    intro s s' x y hss k k'
    rcases k with ⟨r1, e, he, hx, hy⟩ | ⟨r2, d, hd, hb⟩ | ⟨g, hτ, hnt⟩ <;>
      rcases k' with ⟨r1', e', he', hx', hy'⟩ | ⟨r2', d', hd', hb'⟩ | ⟨g', hτ', hnt'⟩
    · exact sa2 s s' hss e he e' he' (hx.symm.trans hx') (hy.symm.trans hy')
    · exact resRel_disjoint hAA hBB hAB hE1' hE2' h12 r1 r2'
    · exact g'.1.2.1 r1
    · exact resRel_disjoint hAA hBB hAB hE1' hE2' h12 r1' r2
    · exact (sb2 s s' hss d hd d' hd').1 (hb.symm.trans hb')
    · exact g'.1.2.2 r2
    · exact g.1.2.1 r1'
    · exact g.1.2.2 r2'
    · obtain ⟨j, w⟩ := s
      obtain ⟨j', w'⟩ := s'
      by_cases hj : j = j'
      · subst hj
        have hw : w ≠ w' := fun h => hss (by rw [h])
        have := hT5 j (eqc w) (eqc w') x (eqc.injective.ne hw) (by simpa using hnt)
          (by simpa using hnt')
        exact this (hτ.trans hτ'.symm)
      · have hj1 := j.2
        have hj2 := j'.2
        have := grpRel_unique hAA hBB hAB (j := (j : ℕ)) (j' := (j' : ℕ)) (by omega) (by omega)
          (grpRel_of_grpN hn hAA hBB hAB g) (grpRel_of_grpN hn hAA hBB hAB g')
        exact hj (Fin.ext this)
  -- opposite orientation
  have hdis' : ∀ s s' x y, s ≠ s' →
      ((resRel E1 x y ∧ ∃ e ∈ F s, x = e.2 ∧ y = a (eQ s) e.2) ∨
        (resRel E2 x y ∧ ∃ d ∈ headExt (F s).toFinset (a (eQ s)), (x, y) = bal (eQ s) d) ∨
        (grpN hn Acl Bcl s.1 R' x y ∧ τ s.1 (eqc s.2) x = y ∧
          ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.1 ≠ x)) →
      ((resRel E1 y x ∧ ∃ e ∈ F s', y = e.2 ∧ x = a (eQ s') e.2) ∨
        (resRel E2 y x ∧ ∃ d ∈ headExt (F s').toFinset (a (eQ s')), (y, x) = bal (eQ s') d) ∨
        (grpN hn Acl Bcl s'.1 R' y x ∧ τ s'.1 (eqc s'.2) y = x ∧
          ∀ q ∈ balExt (F s').toFinset (a (eQ s')) (bal (eQ s')), q.1 ≠ y)) → False := by
    intro s s' x y hss k k'
    rcases k with ⟨r1, e, he, hx, hy⟩ | ⟨r2, d, hd, hb⟩ | ⟨g, hτ, hnt⟩ <;>
      rcases k' with ⟨r1', e', he', hx', hy'⟩ | ⟨r2', d', hd', hb'⟩ | ⟨g', hτ', hnt'⟩
    · have k1 : y ∈ Acl s.2.1.1 := by rw [hy]; exact (sa1 s e he).1
      rcases (hFcl s' e' he').2 with h | h
      · exact disjoint_left.1 (hAB _ _) k1 (hx' ▸ h)
      · exact disjoint_left.1 (hAB _ _) k1 (hx' ▸ h)
    · exact resRel_disjoint hAA hBB hAB hE1' hE2' h12 r1 r2'.symm
    · exact g'.1.2.1 r1.symm
    · exact resRel_disjoint hAA hBB hAB hE1' hE2' h12 r1'.symm r2
    · refine (sb2 s s' hss d hd d' hd').2 ?_
      rw [← hb, ← hb']; rfl
    · exact g'.1.2.2 r2.symm
    · exact g.1.2.1 r1'.symm
    · exact g.1.2.2 r2'.symm
    · exact grpRel_antisymm hKe hAA hBB hAB (grpRel_of_grpN hn hAA hBB hAB g)
        (grpRel_of_grpN hn hAA hBB hAB g')
  -- conclusions
  refine ⟨fun s => τ s.1 (eqc s.2), fun s => T' s.1 (eqc s.2), fun s => a (eQ s), ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    have := hT1 s.1 (eqc s.2)
    rw [hs_eq] at this
    exact this
  · intro s e he
    have k1 := hT3 s.1 (eqc s.2)
    rw [hs_eq] at k1
    exact ⟨k1 _ (hmemE s e he), k1 _ (hmemH s e he), ⟨_, (sa1 s e he).1⟩,
      fun e' he' => ((sa1 s e he).2.2 e' he').1⟩
  · exact hainj
  · intro s u hu
    rcases hkind s u _ hu rfl with ⟨r1, e, he, hx, hy⟩ | ⟨r2, -⟩ | ⟨g, -, -⟩
    · refine ⟨hresR E1 hE1 _ _ r1, Or.inr ⟨?_, ?_⟩⟩
      · rw [hx]; exact (hFcl s e he).2.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
      · rw [hy]; exact ⟨_, (sa1 s e he).1⟩
    · exact ⟨hresR E2 hE2 _ _ r2, resRel_sides hE2' r2⟩
    · exact ⟨g.1.1, hcross _ _ _ g⟩
  · intro s s' u u' hss hu hu'
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, h2⟩
      exact hdis s s' u' _ hss (hkind s u' _ hu rfl) (hkind s' u' _ hu' h2)
    · rintro ⟨rfl, h2⟩
      exact hdis' s s' u _ hss (hkind s u _ hu rfl) (hkind s' _ _ hu' h2)

set_option maxHeartbeats 8000000 in
/-- **Lemma 4.6.1**, with the density defect `μ`. -/
theorem lemma_4_6_1_mu (K n : ℕ) (hK : 0 < K) (hKe : Even K) (hn : n + 1 = 2 * K)
    (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 16) (hε : 0 < ε) (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c m r δ Δ ℓ U₁ : ℕ) (μ η ρ ε₀ εP : ℝ) (A A₀ B B₀ : Finset V) (Acl Bcl : Fin K → Finset V)
      (J : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → Finset (List V)),
      IsPart4 A A₀ B B₀ → #A = #B → IsKMPartition K m εP A₀ B₀ Acl Bcl →
      clusterUnion Acl = A → clusterUnion Bcl = B → N ≤ m →
      (∀ a b, ∀ u ∈ Acl a, δ ≤ #((Bcl b).filter (G.Adj u ·))) →
      (∀ a b, ∀ w ∈ Bcl b, δ ≤ #((Acl a).filter (G.Adj · w))) →
      (∀ a b, ∀ u ∈ Acl a, #((Bcl b).filter (G.Adj u ·)) ≤ Δ) →
      (∀ a b, ∀ w ∈ Bcl b, #((Acl a).filter (G.Adj · w)) ≤ Δ) →
      (∀ s, IsPathSys G.Adj (J s) ∧
        IsBES A A₀ B B₀ Acl Bcl s.2.1.1 s.2.1.2.1 s.2.1.2.2.1 s.2.1.2.2.2 ε₀ (J s)) →
      (∀ s s', s ≠ s' → ∀ u v, psAdj (J s) u v → ¬ psAdj (J s') u v) →
      (∀ v ∈ A ∪ B, #(univ.filter fun s => ∃ w, psAdj (J s) v w) ≤ U₁) →
      (∀ s, #(univ.filter fun v => ∃ w, psAdj (J s) v w) ≤ ℓ) →
      m + 4 * r ≤ 2 * δ → U₁ + 3 * ℓ < r →
      2 * r * (4 * (2 * ℓ)) + 2 * (2 * (K / 2 * (K ^ 4 * c)) * (2 * ℓ)) < r * m →
      2 * r ≤ δ → 0 ≤ μ → 0 ≤ η → (1 - μ - η) * m ≤ ((δ - 2 * r : ℕ) : ℝ) →
      (Δ : ℝ) ≤ (1 - μ + η) * m → μ + η ≤ ε ^ 2 / 16 →
      ((12 * K ^ 3 * c : ℕ) : ℝ) ≤ ε ^ 2 * p * m / 16 → ((4 * ℓ : ℕ) : ℝ) ≤ p * m / 16 →
      η + 2 * p + (2 * ((12 * K ^ 3 * c : ℕ) : ℝ) + 2) / m ≤ ρ / 8 → ρ ≤ 1 / 8 →
      ((K ^ 4 * c : ℕ) : ℝ) ≤ (1 - μ - ρ) * m → 1024 / p ^ 2 ≤ m →
      (ℓ : ℝ) ≤ (p ^ 3 * ε / 32768) ^ 3 * (m / 2) →
      ∃ T : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → List V,
        (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain G.Adj (T s) ∧
          ∀ q ∈ J s, q <:+: T s ∨ q.reverse <:+: T s) ∧
        (∀ s s', s ≠ s' → ∀ u v, CycAdj (T s) u v → ¬ CycAdj (T s') u v) := by
  obtain ⟨N, hN⟩ := bip_cyclic_core_mu.{u} K n hK hKe hn p ε hp hp1 hε hε'
  refine ⟨N, ?_⟩
  intro V _ _ G _ c m r δ Δ ℓ U₁ μ η ρ ε₀ εP A A₀ B B₀ Acl Bcl J hpart hAB hP hAU hBU hNm hδA hδB hΔA hΔB hJ hJd
    hU hℓ hres hUr havail h2r hμ0 hη0 hηδ hΔ hηε hPε he₀ hρ hρ8 hq hm hℓm
  -- basic facts
  have hAcl : ∀ i, Acl i ⊆ A := fun i v hv => by
    rw [← hAU]; exact mem_biUnion.2 ⟨i, mem_univ _, hv⟩
  have hBcl : ∀ i, Bcl i ⊆ B := fun i v hv => by
    rw [← hBU]; exact mem_biUnion.2 ⟨i, mem_univ _, hv⟩
  have hBnA : ∀ v ∈ B, v ∉ A := by
    intro v hv hvA
    have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.2.2]; exact mem_union_left _ hv
    exact (mem_compl.1 this) (mem_union_left _ hvA)
  have hB0nA : ∀ v ∈ B₀, v ∉ A := by
    intro v hv hvA
    have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.2.2]; exact mem_union_right _ hv
    exact (mem_compl.1 this) (mem_union_left _ hvA)
  have hA0nB : ∀ v ∈ A₀, v ∉ B := by
    intro v hv hvB
    have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.2.2]; exact mem_union_left _ hvB
    exact (mem_compl.1 this) (mem_union_right _ hv)
  have hAA := hP.disj_A
  have hBB := hP.disj_B
  have hABc := hP.disj_AB
  -- labels
  choose Lab hLab using fun s => exists_jLabel_of_bes hpart hAB (hJ s).1 (hJ s).2 hAcl hBcl
  -- vertices of `J s` in `A` lie in `A_{i₁} ∪ A_{i₂}`, in `B` in `B_{i₃} ∪ B_{i₄}`
  have hloc : ∀ s v, (∃ w, psAdj (J s) v w) →
      (v ∈ A → v ∈ Acl s.2.1.1 ∨ v ∈ Acl s.2.1.2.1) ∧
      (v ∈ B → v ∈ Bcl s.2.1.2.2.1 ∨ v ∈ Bcl s.2.1.2.2.2) := by
    intro s v ⟨w, q, hq, hvw⟩
    have hvq : v ∈ q := by
      rcases hvw with h | h
      · exact (mem_of_pair_infix h).1
      · exact (mem_of_pair_infix h).2
    have hsub := (hJ s).2.sub q hq v hvq
    simp only [mem_union] at hsub
    constructor
    · intro hvA
      rcases hsub with ((((h | h) | h) | h) | h) | h
      · exact absurd h (disjoint_left.1 hpart.1 hvA)
      · exact absurd hvA (hB0nA v h)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hvA (hBnA v (hBcl _ h))
      · exact absurd hvA (hBnA v (hBcl _ h))
    · intro hvB
      rcases hsub with ((((h | h) | h) | h) | h) | h
      · exact absurd hvB (hA0nB v h)
      · exact absurd h (disjoint_left.1 hpart.2.1 hvB)
      · exact absurd (hAcl _ h) (hBnA v hvB)
      · exact absurd (hAcl _ h) (hBnA v hvB)
      · exact Or.inl h
      · exact Or.inr h
  -- the cluster-level data on `X = A ∪ B`
  have hjAB : ∀ s, ∀ e ∈ jstar (Lab s), e.1 ∈ A ∪ B ∧ e.2 ∈ A ∪ B := fun s e he =>
    ⟨mem_union_left _ ((hLab s).jstar_mem he).1, mem_union_right _ ((hLab s).jstar_mem he).2.1⟩
  have hmapF : ∀ s, (liftP (A ∪ B) (jstar (Lab s))).map (fun x => ((x.1 : V), (x.2 : V))) =
      jstar (Lab s) := fun s => map_liftP _ _ (hjAB s)
  obtain ⟨σ, T, a, hT1, hT2, hT3, hT4, hT5⟩ := hN (X := {v // v ∈ A ∪ B}) c m r δ Δ ℓ U₁ μ η ρ
    (fun i => (Acl i).subtype (· ∈ A ∪ B)) (fun i => (Bcl i).subtype (· ∈ A ∪ B))
    (fun x y => G.Adj x.1 y.1) (fun s => liftP (A ∪ B) (jstar (Lab s))) hNm
    (fun i => by
      rw [card_subtype, filter_true_of_mem fun v hv => mem_union_left _ (hAcl i hv)]
      exact hP.card_A i)
    (fun i => by
      rw [card_subtype, filter_true_of_mem fun v hv => mem_union_right _ (hBcl i hv)]
      exact hP.card_B i)
    (fun i j hij => disjoint_left.2 fun x h h' =>
      disjoint_left.1 (hAA hij) (mem_subtype.1 h) (mem_subtype.1 h'))
    (fun i j hij => disjoint_left.2 fun x h h' =>
      disjoint_left.1 (hBB hij) (mem_subtype.1 h) (mem_subtype.1 h'))
    (fun i j => disjoint_left.2 fun x h h' =>
      disjoint_left.1 (hABc i j) (mem_subtype.1 h) (mem_subtype.1 h'))
    (fun x => by
      rcases mem_union.1 x.2 with h | h
      · have h' : (x : V) ∈ clusterUnion Acl := by rw [hAU]; exact h
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 h'
        exact Or.inl ⟨i, mem_subtype.2 hi⟩
      · have h' : (x : V) ∈ clusterUnion Bcl := by rw [hBU]; exact h
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 h'
        exact Or.inr ⟨i, mem_subtype.2 hi⟩)
    (fun x y h => h.symm)
    (fun a b x hx => by
      rw [card_subtype_filter _ _ (fun v hv => mem_union_right _ (hBcl b hv))]
      convert hδA a b x.1 (mem_subtype.1 hx) using 3)
    (fun a b y hy => by
      rw [card_subtype_filter _ _ (fun v hv => mem_union_left _ (hAcl a hv))
        (fun v => G.Adj v y.1)]
      convert hδB a b y.1 (mem_subtype.1 hy) using 3)
    (fun a b x hx => by
      rw [card_subtype_filter _ _ (fun v hv => mem_union_right _ (hBcl b hv))]
      convert hΔA a b x.1 (mem_subtype.1 hx) using 3)
    (fun a b y hy => by
      rw [card_subtype_filter _ _ (fun v hv => mem_union_left _ (hAcl a hv))
        (fun v => G.Adj v y.1)]
      convert hΔB a b y.1 (mem_subtype.1 hy) using 3)
    (fun s => by
      have := jstar_nodup (hLab s).nodup
      rw [← hmapF s] at this
      exact this.of_map _)
    (fun s e he e' he' h => by
      have k := jstar_inj (hLab s).nodup _ (mem_liftP.1 he) _ (mem_liftP.1 he')
        (h.imp (congrArg Subtype.val) (congrArg Subtype.val))
      simp only [Prod.mk.injEq] at k
      exact Prod.ext (Subtype.ext k.1) (Subtype.ext k.2))
    (fun s e he => by
      have k := (hLab s).jstar_mem (mem_liftP.1 he)
      have k1 := (hloc s _ k.2.2.1).1 k.1
      have k2 := (hloc s _ k.2.2.2).2 k.2.1
      exact ⟨k1.imp (fun h => mem_subtype.2 h) (fun h => mem_subtype.2 h),
        k2.imp (fun h => mem_subtype.2 h) (fun h => mem_subtype.2 h)⟩)
    (fun s => by
      refine (List.length_filterMap_le _ _).trans ?_
      exact (hLab s).length_jstar_le.trans (hℓ s))
    (fun y => by
      refine le_trans (card_le_card fun s hs => ?_) (hU y.1 y.2)
      rw [mem_filter] at hs ⊢
      obtain ⟨e, he, rfl⟩ := hs.2
      exact ⟨mem_univ _, ((hLab s).jstar_mem (mem_liftP.1 he)).2.2.2⟩)
    hres hUr havail h2r hμ0 hη0 hηδ hΔ hηε hPε he₀ hρ hρ8 hq hm hℓm
  -- the arcs of the cycles in `V`
  have hcrossV : ∀ s (x : {v // v ∈ A ∪ B}), (∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ x) →
      ((∃ i, x.1 ∈ Acl i) ∧ ∃ i, (σ s x).1 ∈ Bcl i) ∨
        ((∃ i, x.1 ∈ Bcl i) ∧ ∃ i, (σ s x).1 ∈ Acl i) := by
    intro s x hx
    rcases (hT4 s x hx).2 with ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ | ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩
    · exact Or.inl ⟨⟨i, mem_subtype.1 hi⟩, ⟨i', mem_subtype.1 hi'⟩⟩
    · exact Or.inr ⟨⟨i, mem_subtype.1 hi⟩, ⟨i', mem_subtype.1 hi'⟩⟩
  have hout : ∀ s, ∃ D : List V, D.Nodup ∧ (∀ v, v ∈ D) ∧ CycChain G.Adj D ∧
      (∀ q ∈ J s, q <:+: D ∨ q.reverse <:+: D) ∧
      ∀ u v, CycAdj D u v →
        (∃ x : {v // v ∈ A ∪ B}, x.1 = u ∧ (σ s x).1 = v ∧
          ∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ x) ∨
        (∃ x : {v // v ∈ A ∪ B}, x.1 = v ∧ (σ s x).1 = u ∧
          ∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ x) ∨ psAdj (J s) u v := by
    intro s
    set σV : V → V := fun v => if h : v ∈ A ∪ B then (σ s ⟨v, h⟩).1 else v with hσVdef
    have hσV : ∀ x : {v // v ∈ A ∪ B}, σV x.1 = (σ s x).1 := by
      intro x; simp only [hσVdef, dif_pos x.2]
    have hσV' : ∀ v, v ∉ A ∪ B → σV v = v := fun v hv => by simp only [hσVdef, dif_neg hv]
    have hσinj : Function.Injective σV := by
      intro u w h
      by_cases hu : u ∈ A ∪ B <;> by_cases hw : w ∈ A ∪ B
      · have k : (σ s ⟨u, hu⟩).1 = (σ s ⟨w, hw⟩).1 := by
          rw [← hσV ⟨u, hu⟩, ← hσV ⟨w, hw⟩]; exact h
        have := (σ s).injective (Subtype.ext k)
        exact congrArg Subtype.val this
      · exfalso
        have k : (σ s ⟨u, hu⟩).1 = w := (hσV ⟨u, hu⟩).symm.trans (h.trans (hσV' w hw))
        exact hw (k ▸ (σ s ⟨u, hu⟩).2)
      · exfalso
        have k : (σ s ⟨w, hw⟩).1 = u := (hσV ⟨w, hw⟩).symm.trans (h.symm.trans (hσV' u hu))
        exact hu (k ▸ (σ s ⟨w, hw⟩).2)
      · exact (hσV' u hu).symm.trans (h.trans (hσV' w hw))
    set TV := (T s).map Subtype.val with hTVdef
    have hTVnd : TV.Nodup := (hT1 s).1.map Subtype.val_injective
    have hTVall : ∀ v, v ∈ TV ↔ v ∈ A ∪ B := by
      intro v
      rw [hTVdef, List.mem_map]
      exact ⟨fun ⟨x, _, hx⟩ => hx ▸ x.2, fun h => ⟨⟨v, h⟩, (hT1 s).2.1 _, rfl⟩⟩
    have hTVch : CycChain (fun u w => σV u = w) TV := by
      have := (hT1 s).2.2.1
      unfold CycChain at this ⊢
      rw [hTVdef, ← List.map_take, ← List.map_append, List.isChain_map]
      exact this.imp fun x y h => by rw [hσV, h]
    -- a non-fictive arc of `σV`
    have harc : ∀ u v, σV u = v → u ∈ A ∪ B → (∀ e ∈ jstar (Lab s), e.1 ≠ u) →
        G.Adj u v ∧ ∃ x : {v // v ∈ A ∪ B}, x.1 = u ∧ (σ s x).1 = v ∧
          ∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ x := by
      intro u v h hu hne
      have hx : ∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ ⟨u, hu⟩ := by
        intro e he h'
        exact hne _ (mem_liftP.1 he) (by rw [h'])
      have k := (hT4 s ⟨u, hu⟩ hx).1
      rw [← hσV ⟨u, hu⟩] at k
      simp only at k
      rw [h] at k
      refine ⟨k, ⟨u, hu⟩, rfl, ?_, hx⟩
      rw [← hσV ⟨u, hu⟩]; exact h
    by_cases hnil : jstar (Lab s) = []
    · -- `J s = ∅` and `V₀ = ∅`
      have hJe : ∀ q, q ∉ J s := fun q hq => jstar_ne_nil (hLab s) hq hnil
      have hall : ∀ v, v ∈ A ∪ B := by
        intro v
        by_cases h0 : v ∈ A₀ ∪ B₀
        · obtain ⟨q, hq, -⟩ := (hJ s).2.cover v h0
          exact absurd hq (hJe q)
        · by_cases hA' : v ∈ A ∪ A₀
          · rcases mem_union.1 hA' with h | h
            · exact mem_union_left _ h
            · exact absurd (mem_union_left _ h) h0
          · have : v ∈ B ∪ B₀ := by rw [← hpart.2.2]; exact mem_compl.2 hA'
            rcases mem_union.1 this with h | h
            · exact mem_union_right _ h
            · exact absurd (mem_union_right _ h) h0
      have hnt : ∀ u, ∀ e ∈ jstar (Lab s), e.1 ≠ u := by
        intro u e he; rw [hnil] at he; simp at he
      refine ⟨TV, hTVnd, fun v => (hTVall v).2 (hall v), ?_, fun q hq => absurd hq (hJe q), ?_⟩
      · unfold CycChain at hTVch ⊢
        exact hTVch.imp fun u w h => (harc u w h (hall u) (hnt u)).1
      · intro u v huv
        have hsym : CycChain (fun u w => σV u = w ∨ σV w = u) TV := by
          unfold CycChain at hTVch ⊢
          exact hTVch.imp fun u w h => Or.inl h
        rcases hsym.cycAdj_le (fun u w h => h.symm) huv with h | h
        · exact Or.inl (harc u v h (hall u) (hnt u)).2
        · exact Or.inr (Or.inl (harc v u h (hall v) (hnt v)).2)
    · -- the triples `x_r → y_r → a_r`
      set aV : V → V := fun v => if h : v ∈ A ∪ B then (a s ⟨v, h⟩).1 else v with haVdef
      set tr : List (V × V × V) := (jstar (Lab s)).map fun e => (e.1, e.2, aV e.2) with htrdef
      have hmemF : ∀ e (he : e ∈ jstar (Lab s)), ((⟨e.1, (hjAB s e he).1⟩ : {v // v ∈ A ∪ B}),
          (⟨e.2, (hjAB s e he).2⟩ : {v // v ∈ A ∪ B})) ∈ liftP (A ∪ B) (jstar (Lab s)) :=
        fun e he => mem_liftP.2 he
      have haV : ∀ e (he : e ∈ jstar (Lab s)), aV e.2 = (a s ⟨e.2, (hjAB s e he).2⟩).1 := by
        intro e he; simp only [haVdef, dif_pos (hjAB s e he).2]
      have htr_ne : tr ≠ [] := by
        rw [htrdef]; exact fun h => hnil (List.map_eq_nil_iff.1 h)
      have hσt : ∀ t ∈ tr, σV t.1 = t.2.1 ∧ σV t.2.1 = t.2.2 := by
        intro t ht
        rw [htrdef, List.mem_map] at ht
        obtain ⟨e, he, rfl⟩ := ht
        have k := hT2 s _ (hmemF e he)
        refine ⟨?_, ?_⟩
        · show σV e.1 = e.2
          have := hσV ⟨e.1, (hjAB s e he).1⟩
          simp only at this
          rw [this, k.1]
        · show σV e.2 = aV e.2
          have := hσV ⟨e.2, (hjAB s e he).2⟩
          simp only at this
          rw [this, haV e he, k.2.1]
      have hd : TripDistinct tr := by
        refine ⟨?_, ?_⟩
        · rw [htrdef]
          refine List.Nodup.map_on (fun e he e' he' h => ?_) (jstar_nodup (hLab s).nodup)
          simp only [Prod.mk.injEq] at h
          exact jstar_inj (hLab s).nodup e he e' he' (Or.inl h.1)
        · intro t ht t' ht'
          rw [htrdef, List.mem_map] at ht ht'
          obtain ⟨e, he, rfl⟩ := ht
          obtain ⟨e', he', rfl⟩ := ht'
          have ke := (hLab s).jstar_mem he
          have ke' := (hLab s).jstar_mem he'
          have k := hT2 s _ (hmemF e he)
          have k' := hT2 s _ (hmemF e' he')
          obtain ⟨i', hi'⟩ := k'.2.2.1
          have haA : aV e'.2 ∈ A := by rw [haV e' he']; exact hAcl i' (mem_subtype.1 hi')
          refine ⟨fun h => ?_, ?_, ?_, ?_⟩
          · simp only at h
            rw [haV e he, haV e' he'] at h
            have := hT3 s _ (hmemF e he) _ (hmemF e' he') (Subtype.ext h)
            simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
            have : e = e' := Prod.ext this.1 this.2
            rw [this]
          · simp only
            intro h
            have := k'.2.2.2 _ (hmemF e he)
            apply this
            apply Subtype.ext
            rw [← haV e' he']
            exact h.symm
          · simp only
            intro h
            exact hBnA _ ke.2.1 (h ▸ haA)
          · simp only
            intro h
            exact hBnA _ ke.2.1 (h ▸ ke'.1)
      have hmemT : ∀ t ∈ tr, t.1 ∈ TV ∧ t.2.1 ∈ TV := by
        intro t ht
        rw [htrdef, List.mem_map] at ht
        obtain ⟨e, he, rfl⟩ := ht
        exact ⟨(hTVall _).2 (hjAB s e he).1, (hTVall _).2 (hjAB s e he).2⟩
      have hsub : (tr.map (·.2.2)).Sublist TV := by
        have k := (hT1 s).2.2.2
        have e1 : tr.map (·.2.2) = ((liftP (A ∪ B) (jstar (Lab s))).map
            fun e => a s e.2).map Subtype.val := by
          rw [htrdef, List.map_map]
          conv_lhs => rw [← hmapF s]
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun x hx => ?_
          simp only [Function.comp_apply, haVdef, dif_pos x.2.2]
        rw [e1, hTVdef]
        exact k.map _
      obtain ⟨Sg, hS1, hS2, hS3, hS4⟩ :=
        exists_consistent_segs hσinj hTVnd hTVch htr_ne hd hσt hmemT hsub
      have hS1' : Sg.map Seg.pair = jstar (Lab s) := by
        rw [hS1, htrdef, List.map_map]
        exact List.map_id'' (fun e => rfl) _
      have hnf : ∀ u v, nfPair Sg u v → G.Adj u v ∧ ∃ x : {v // v ∈ A ∪ B}, x.1 = u ∧
          (σ s x).1 = v ∧ ∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ x := by
        intro u v h
        obtain ⟨h1, h2⟩ := hS4 u v h
        have hu : u ∈ A ∪ B := (hTVall u).1 ((hS3 u).1 (nfPair_mem h).1)
        refine harc u v h1 hu fun e he h' => h2 ?_
        rw [htrdef, List.map_map, List.mem_map]
        exact ⟨e, he, h'⟩
      have hDV : ∀ v, v ∈ segL Sg ↔ v ∈ A ∪ B := fun v => (hS3 v).trans (hTVall v)
      obtain ⟨D', hD1, hD2, hD3, hD4, hD5⟩ := prop_5_5_1 hpart (hJ s).1 (hJ s).2 hAcl hBcl
        (hLab s) hS1' hS2 hDV
        (fun g hg => chain_of_pairs fun u v huv => (hnf u v (Or.inl ⟨g, hg, huv⟩)).1)
        (by
          unfold CycChain
          exact chain_of_pairs fun g g' hgg => (hnf _ _ (Or.inr ⟨g, g', hgg, rfl, rfl⟩)).1)
      refine ⟨D', hD1, hD2, hD3, hD5, ?_⟩
      intro u v huv
      have := hD4.cycAdj_le (fun u v h => by
        rcases h with ⟨hg, hn | hn⟩ | hp
        · exact Or.inl ⟨hg.symm, Or.inr hn⟩
        · exact Or.inl ⟨hg.symm, Or.inl hn⟩
        · exact Or.inr hp.symm) huv
      rcases this with ⟨-, hn | hn⟩ | hp
      · exact Or.inl (hnf u v hn).2
      · exact Or.inr (Or.inl (hnf v u hn).2)
      · exact Or.inr (Or.inr hp)
  choose D hD1 hD2 hD3 hD4 hD5 using hout
  -- `J`-edges stay inside `A'` or `B'`
  have hsame : ∀ s u v, psAdj (J s) u v → u ∈ A ∪ B → v ∈ A ∪ B →
      ((∃ i, u ∈ Acl i) ∧ ∃ i, v ∈ Acl i) ∨ ((∃ i, u ∈ Bcl i) ∧ ∃ i, v ∈ Bcl i) := by
    intro s u v h hu hv
    rcases (hJ s).2.edgesAB u v h hu hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    · exact Or.inl ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    · exact Or.inr ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    · exact Or.inr ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  have hAxB : ∀ v i j, v ∈ Acl i → v ∈ Bcl j → False :=
    fun v i j h h' => disjoint_left.1 (hABc i j) h h'
  -- an arc and a `J`-edge are different
  have harcJ : ∀ s s' (x : {v // v ∈ A ∪ B}), (∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ x) →
      ¬ psAdj (J s') x.1 (σ s x).1 := by
    intro s s' x hx hp
    rcases hsame s' _ _ hp x.2 (σ s x).2 with ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ | ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ <;>
      rcases hcrossV s x hx with ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ | ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩
    · exact hAxB _ _ _ hi' hk'
    · exact hAxB _ _ _ hi hk
    · exact hAxB _ _ _ hk hi
    · exact hAxB _ _ _ hk' hi'
  refine ⟨D, fun s => ⟨hD1 s, hD2 s, hD3 s, hD4 s⟩, ?_⟩
  intro s s' hss u v h h'
  rcases hD5 s u v h with ⟨x, rfl, hx2, hx3⟩ | ⟨x, rfl, hx2, hx3⟩ | k <;>
    rcases hD5 s' _ _ h' with ⟨x', hx1', hx2', hx3'⟩ | ⟨x', hx1', hx2', hx3'⟩ | k'
  · obtain rfl := Subtype.ext hx1'
    exact (hT5 s s' _ _ hss hx3 hx3').1 ⟨rfl, Subtype.ext (hx2'.trans hx2.symm)⟩
  · have e1 : x' = σ s x := Subtype.ext (hx1'.trans hx2.symm)
    exact (hT5 s s' x x' hss hx3 hx3').2 ⟨e1, Subtype.ext hx2'⟩
  · exact harcJ s s' x hx3 (by rw [hx2]; exact k')
  · have e1 : x' = σ s x := Subtype.ext (hx1'.trans hx2.symm)
    exact (hT5 s s' x x' hss hx3 hx3').2 ⟨e1, Subtype.ext hx2'⟩
  · obtain rfl := Subtype.ext hx1'
    exact (hT5 s s' _ _ hss hx3 hx3').1 ⟨rfl, Subtype.ext (hx2'.trans hx2.symm)⟩
  · exact harcJ s s' x hx3 (by rw [hx2]; exact k'.symm)
  · exact harcJ s' s x' hx3' (by rw [hx1', hx2']; exact k)
  · exact harcJ s' s x' hx3' (by rw [hx1', hx2']; exact k.symm)
  · exact hJd s s' hss u v k k'

end CKLOT
