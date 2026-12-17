/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipDecode
public import CKLOTMain.Bipartite.BipPairs
public import OverfullWork.KuhnOsthusParityPacketKeep
public import OverfullWork.ChenShanFixedParityCycles
public import OverfullWork.ChenShanFixedChordReserve

@[expose] public section

/-!
# The bipartite robust decomposition lemma with fixed special factors, without dummies

`fixed_alpha_decomposition` is CKLOT Lemma 4.5.3 on a vertex type `α` that is partitioned into the
cyclic clusters `X`. The special factors are given beforehand (`Fam`), fictive pairs included. All
dummy vertices of the encoding are internal to the proof.

1. Fine special factors give a chord absorber `CA`.
2. For all coarse special factors avoiding `CA` there is a parity reserve `Pa`.
3. For every `r`-regular `J` crossing the shores and avoiding everything, the arcs of
   `J ⊔ CA ⊔ Pa` and the real arcs of all special path systems are partitioned by the non-fictive
   arcs of Hamilton cycles, each following its own special path system.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
  OverfullWork.InducedDigraphSampling OverfullWork.DirectedSpanningConfiguration
  OverfullWork.ChenShan OverfullWork.ChenShan.ExpandedCycleVisit
open scoped Classical

attribute [-instance] instDecidableEqSum

universe u

/-- Parity packets of `1 × 7` winding factors given on cells equal to the required ones. -/
theorem coarse_packets {V : Type*} [Fintype V] {G : Digraph V} {q r m : ℕ} (Z : Finset V)
    [Nonempty ↥Zᶜ] (X : Fin (14 * q) → Finset ↥Zᶜ) (hq : 0 < q) (hq' : 0 < 2 * q)
    (hk : 0 < 14 * q) (hidx : 7 * (2 * q) = 14 * q)
    (hCover : ∀ x, ∃ i, x ∈ X i) (hApart : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hSize : ∀ i, #(X i) = m) (C : Fin 1 × Fin (7 * (2 * q)) → Finset V)
    (hC : C = fun i => (X (finCongr hidx i.2)).map (Function.Embedding.subtype _)) :
    let U (j : Fin 1 × Fin 7) := univ.biUnion (fun i : Fin (2 * q) => C (j.1, intervalPosition j.2 i))
    let S (j : Fin 1 × Fin 7) := C (j.1, intervalPosition j.2 ⟨0, hq'⟩)
    let next := (Equiv.refl (Fin 1)).prodCongr (finRotate 7)
    let e := (exceptionalCoordinates Z).toEmbedding
    ∀ F : Fin r → ∀ j, OriginalInterval G Z (U j ∪ S (next j)) (S j) (S (next j)),
      Pairwise (fun i j => Disjoint (⨆ l, (F i l).digraph) (⨆ l, (F j l).digraph)) →
      ∃ P : Fin r → ParityExceptionalPacket (pullDirectedPair e e G) (cyclicCluster X hk) q,
        (⨆ i, (P i).original) = pullDirectedPair e e (⨆ i, ⨆ l, (F i l).digraph) ∧
        Pairwise (fun i j => Disjoint (P i).original (P j).original) ∧
        (∀ x : ↥Zᶜ ⊕ ↥Z, let d := match x with | .inl _ => r | .inr _ => 7 * r
          inDegree (⨆ i, (P i).original) x = d ∧ outDegree (⨆ i, (P i).original) x = d) ∧
        ∀ i k, (P i).absorptionOrder k =
          pullDirectedPair e e (F i (0, parityPieceOrder k)).digraph := by
  subst hC
  exact parity_packets_of_original_winding_factors_keep (r := r) Z X hq hCover hApart hSize

theorem parityPieceOrder_bijective : Function.Bijective parityPieceOrder := by
  unfold parityPieceOrder
  decide

/-- Deleting one arc per vertex for each member of a disjoint family keeps lower superregularity. -/
theorem lower_after_rout {α I : Type*} [Fintype α] [Fintype I] {D : Digraph α} (R : I → Digraph α)
    (hR : ∀ i, R i ≤ D) (hdis : Pairwise fun i j => Disjoint (R i) (R j))
    (hdeg : ∀ i v, inDegree (R i) v ≤ 1 ∧ outDegree (R i) v ≤ 1) {A B : Finset α} {m : ℕ}
    (hm : 0 < m) (hA : #A = m) (hB : #B = m) {η d : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hd : 0 ≤ d)
    (hb : (Fintype.card I : ℝ) ≤ η ^ 2 / 4 * m)
    (h : IsLowerSuperregularPair D (η / 4) d A B) :
    IsLowerSuperregularPair (D \ ⨆ i, R i) η d A B := by
  refine IsLowerSuperregularPair.after_bounded_arc_deletion (iSup_le hR) (Fintype.card I)
    (fun v => ?_) A B (card_pos.mp (hA ▸ hm)) (card_pos.mp (hB ▸ hm)) m hA hB (η / 4) η d (η / 4)
    hη hη₁ (by positivity) hd (by linarith) (by nlinarith) h
  rw [inDegree_iSup_of_disjoint R hdis, outDegree_iSup_of_disjoint R hdis]
  constructor
  · exact (sum_le_sum fun i _ => (hdeg i v).1).trans (by simp)
  · exact (sum_le_sum fun i _ => (hdeg i v).2).trans (by simp)

set_option maxHeartbeats 16000000 in
/-- **CKLOT Lemma 4.5.3 for fixed special factors.** -/
theorem fixed_alpha_decomposition (ρ : ℝ) (hρ : 0 < ρ) (hρOne : ρ ≤ 1)
    (q : ℕ) (hq : 15 ≤ q) (dP : ℝ) (hdP : 0 < dP) (hdPOne : dP ≤ 1)
    (dW : ℝ) (hdW : 0 < dW) (P : ChordReserveParameters dW) (hε₀ : P.ε₀ ≤ 1) (hεW : P.εW ≤ 1)
    (Cw : ℝ) (hCw : 0 < Cw) :
    let aP := parityRoutingTolerance dP / 256
    ∃ N : ℕ, ∀ {α : Type u} [Fintype α] {r g u n p t d w a m b dCount r₁ sC mP nF rDiamond T t₀ : ℕ}
      {γ : ℝ} (Gd : Digraph α)
      (hg : 802 ≤ g) (hu : 0 < u) (ha : 0 < a) (hd : 0 < d)
      (hm : m = 4*(2*d)*a) (hLarge : 24*(g*u) ≤ 8*g^2*m)
      (hFine : 4*(2*d)*390*(8*g^2) ≤ g*u)
      (hBC : b*10 = (g*u)*((g*u)*(n+1))) (hCount : b*10 = dCount*3*g.choose 2)
      (hCountPos : 0 < dCount) (hSize : 3*dCount ≤ Fintype.card α)
      (hPC : p*t = (g*u)*(n+1)) (hSlotsMin : 300 ≤ (g*u)*p) (hWalkSize : 2 ≤ w)
      (hk : (g*u)*(n+1) = 14*q) (hk7 : 7*(2*q) = (g*u)*(n+1)) (hmP : m = 2*mP) (hmP0 : 0 < mP),
      let f := g*u
      let k := f*(n+1)
      let s := finRotate k
      let r₂ := r*(96*(2*d)*g^2*k)
      let scale := (8*g^2*m)/f
      let K := scale+2*((2*d)*(13*scale))
      ∀ (c : α → Fin k) (parent : Fin w → Fin k) (colour : Fin w → Bool)
        (Wl : BiWalkOccurrenceLayout s parent colour d)
        (Y : Fin w → Finset α)
        (Ce : Fin p × Fin k → Finset α) (mStyle : ℕ) (hTouch : mStyle*(g*u) ≤ 2*g^2*m)
        (hn : 0 < n+1) (hq2 : 0 < 2*q),
      let X (i : Fin k) := (univ : Finset α).filter (fun v => c v = i)
      let Cc (i : Fin 1 × Fin (7*(2*q))) : Finset α := X (finCongr hk7 i.2)
      (∀ j, (Y j).card = 4*a) → (∀ j v, v ∈ Y j → c v = parent j) →
      (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) → (∀ v, ∃ j, v ∈ Y j) →
      (∀ j, (Ce j).card = mStyle) →
      (∀ i j, i ≠ j → Disjoint (Ce i) (Ce j)) →
      (∀ x, ∃ j, x ∈ Ce j) → (∀ j v, v ∈ Ce j → c v = j.2) →
      (∀ j, (X j).card = m) →
      ∀ (Xf : Fam Gd Ce hn (r*t)) (ε : ℝ),
      (∀ a b j j', (a, j) ≠ (b, j') → Disjoint (Xf a j).realD (Xf b j').realD) →
      (∀ a j, #(Xf a j).Fict ≤ t₀) →
      t₀ + 2*(r*t*(p*f) + sC*7) ≤ T →
      (∀ j, 2*(2*T+2*(r*t*(p*f))) + 4*mStyle + t₀ < #(famA Ce hn j)) →
      (∀ j, 2*(2*T+2*(r*t*(p*f)+sC*7)) + 4*m + t₀ < #(famA Cc hq2 j)) →
      N ≤ m → N ≤ 4*a → 0 ≤ ε → ε ≤ ρ/512 → (K:ℝ) ≤ (ρ/512)*(m:ℝ) →
      r*k*f^2 ≤ m → (16:ℝ) ≤ (ρ/128)^2*(f:ℝ) → 2*(w:ℝ) ≤ Cw →
      (∀ j, IsLowerSuperregularPair Gd (P.ε₀/4) P.dB (X j) (X (s j))) →
      (∀ j, IsLowerSuperregularPair Gd (P.εW/4) dW (Y j) (Y (finRotate w j))) →
      (∀ j, IsLowerSuperregularPair Gd (aP/4) dP (X j) (X (s j))) →
      ((r*t*(p*f):ℕ):ℝ) ≤ P.ε₀^2/4*m → ((r*t*(p*f):ℕ):ℝ) ≤ P.εW^2/4*(4*a:ℕ) →
      ((r*t*(p*f)+sC*7:ℕ):ℝ) ≤ aP^2/4*m →
      ChordReserveRoundMargins P m a nF r₁ r₂ (r*t) r rDiamond γ →
      0 ≤ ε-P.ηB → |(r₁:ℝ)/m-ρ| ≤ ε-P.ηB →
      sC+(p*f-1)*(r*t) = r₁+r₂+r →
      (((r₁+r₂+r*t:ℕ)):ℝ) ≤ aP*((2*mP:ℕ)*(4*aP)) →
      (sC:ℝ) ≤ aP*((2*mP:ℕ)*(10*aP)) →
      ((6*sC:ℕ):ℝ) ≤ aP*((2*mP:ℕ)*(22*aP)) → 3 ≤ aP^2*(2*mP:ℕ) →
      ∃ CA : Digraph α, CA ≤ Gd ∧ (∀ v, inDegree CA v = r₁+r₂ ∧ outDegree CA v = r₁+r₂) ∧
        (∀ a j, Disjoint CA (Xf a j).realD) ∧
        ∀ Xc : Fam Gd Cc hq2 sC,
        (∀ a b j j', (a, j) ≠ (b, j') → Disjoint (Xc a j).realD (Xc b j').realD) →
        (∀ a b j j', Disjoint (Xf a j).realD (Xc b j').realD) →
        (∀ a j, Disjoint CA (Xc a j).realD) → (∀ a j, #(Xc a j).Fict ≤ t₀) →
        ∃ Pa : Digraph α, Pa ≤ Gd ∧ (∀ v, inDegree Pa v = 5*sC ∧ outDegree Pa v = 5*sC) ∧
          Disjoint Pa CA ∧ (∀ a j, Disjoint Pa (Xf a j).realD) ∧
          (∀ a j, Disjoint Pa (Xc a j).realD) ∧
          ∀ J : Digraph α, (∀ v, inDegree J v = r ∧ outDegree J v = r) →
            (∀ x y, J.Adj x y → Wl.shore (c y) = !Wl.shore (c x)) →
            Disjoint J CA → Disjoint J Pa → (∀ a j, Disjoint J (Xf a j).realD) →
            (∀ a j, Disjoint J (Xc a j).realD) →
            let I := (Fin (r*t) × (Fin p × Fin f)) ⊕ (Fin sC × (Fin 1 × Fin 7))
            let cns (i : I) (x y : α) : Prop := match i with
              | .inl i => (Xf i.1 i.2).cons x y
              | .inr i => (Xc i.1 i.2).cons x y
            let Fi (i : I) : Finset (α × α) := match i with
              | .inl i => (Xf i.1 i.2).Fict
              | .inr i => (Xc i.1 i.2).Fict
            ∃ τ : I → Equiv.Perm α, (∀ i x y, (τ i).SameCycle x y) ∧
              (∀ i x y, cns i x y → τ i x = y) ∧
              (∀ i i' x, i ≠ i' → (x, τ i x) ∉ Fi i → (x, τ i' x) ∉ Fi i' → τ i x ≠ τ i' x) ∧
              ∀ x y, (∃ i, τ i x = y ∧ (x, y) ∉ Fi i) ↔
                (J.Adj x y ∨ CA.Adj x y ∨ Pa.Adj x y) ∨
                  ∃ i, cns i x y ∧ (x, y) ∉ Fi i := by
  intro aP
  have haP : 0 < aP := by
    have := (parityRoutingTolerance_bounds dP hdP hdPOne).1
    positivity
  have haP₁ : aP ≤ 1 := by
    have h₁ := (parityRoutingTolerance_bounds dP hdP hdPOne)
    have h₂ : aP = parityRoutingTolerance dP / 256 := rfl
    linarith [h₁.1, h₁.2.1]
  obtain ⟨N₀, hMain⟩ := exists_fixed_system_parity_cycles.{u} ρ hρ hρOne q hq dP hdP hdPOne
  obtain ⟨N₁, N₂, hReserve⟩ := exists_fixed_chord_reserve.{u} dW P Cw hCw
  refine ⟨max N₀ (max N₁ N₂), ?_⟩
  intro α _ r g u n p t d w a m b dCount r₁ sC mP nF rDiamond T t₀ γ Gd hg hu ha hd hm hLarge hFine
    hBC hCount hCountPos hSize hPC hSlotsMin hWalkSize hk hk7 hmP hmP0 f k s r₂ scale K
    c parent colour Wl Y Ce mStyle hTouch hn hq2 X Cc hYCard hYParent hYDis hYCover hCeS hCeD hCeC
    hCeL hX Xf ε hrealF hFictF hT hbigF hbigC hN hN4 hε hεMax hK hRoundSize hWinding hLen hXP hYP hPP
    hb₁ hb₂ hb₃ bounds hεη hCentre hCountSC hLoss hPack hSix hInt
  have hm0 : 0 < m := by omega
  let Z := dummies α T
  let un := unE α T
  let W := α ⊕ Fin T
  -- rows of the fine systems
  have hPf (a : Fin (r*t)) (j : Fin p × Fin f) : #(Xf a j).P = mStyle :=
    (Xf a j).cardS.symm.trans (hCeS _)
  have hf2 : 2 ≤ f := by
    have : 802 * 1 ≤ g * u := Nat.mul_le_mul hg hu
    change 2 ≤ g * u
    omega
  obtain ⟨rowF, hrF, hsF, -⟩ := exists_fam_rows (T := T) (R₀ := 0) (O₀ := 0) (t₀ := t₀) Xf
    (fun _ => ∅) (fun _ => ∅) (by simp) (by simp) (by simp) (by simp) hFictF
    (by simp only [Fintype.card_fin]; omega)
    (fun a j => by
      have := hbigF j
      rw [hPf]
      simp only [Fintype.card_fin]
      omega)
  let IF := Fin (r*t) × (Fin p × Fin f)
  let realF (i : IF) := (Xf i.1 i.2).realD
  let routF (i : IF) := (Xf i.1 i.2).routD (rowF i.1 i.2)
  have hroutF (i : IF) : routF i ≤ realF i := fun _ _ h => h.1
  have hrealF' : Pairwise fun i j => Disjoint (realF i) (realF j) :=
    fun i j hij => hrealF i.1 j.1 i.2 j.2 hij
  have hroutFD : Pairwise fun i j => Disjoint (routF i) (routF j) :=
    fun i j hij => (hrealF' hij).mono (hroutF i) (hroutF j)
  let RF := ⨆ i, routF i
  have hcIF : Fintype.card IF = r*t*(p*f) := by simp [IF]
  let H₁ : Digraph W := hostD T (Gd \ RF)
  have hencF (a : Fin (r*t)) (j : Fin p × Fin f) : (Xf a j).encD (rowF a j) ≤ H₁ := by
    rintro (x | l) (y | l') h
    · obtain ⟨h₁, h₂⟩ := (FixSys.encD_inl (hrF a j) x y).mp h
      refine (⟨(Xf a j).realD_le h₁, fun h₃ => ?_⟩ : (Gd \ RF).Adj x y)
      obtain ⟨i, hi⟩ := Digraph.iSup_adj.mp h₃
      by_cases he : i = (a, j)
      · subst he
        exact h₂ hi
      · exact disjoint_iff_inf_le.mp (hrealF' he) ⟨hroutF i hi, h₁⟩
    · trivial
    · trivial
    · exact h
  obtain ⟨F, hFd, hFp⟩ := exists_fam_intervals Xf rowF hrF hrealF hsF hencF
  let E : Digraph W := ⨆ i, ⨆ j, (F i j).digraph
  have hE (x y : W) : E.Adj x y ↔ ∃ i : IF, ((Xf i.1 i.2).encD (rowF i.1 i.2)).Adj x y := by
    simp only [E, Digraph.iSup_adj, hFd]
    exact ⟨fun ⟨i, j, h⟩ => ⟨(i, j), h⟩, fun ⟨i, h⟩ => ⟨i.1, i.2, h⟩⟩
  have hEH : E ≤ H₁ := fun x y h => by
    obtain ⟨i, hi⟩ := (hE x y).mp h
    exact hencF i.1 i.2 hi
  let CW (i : Fin p × Fin k) : Finset W := (Ce i).map .inl
  have hCWS (i) : #(CW i) = mStyle := (card_map _).trans (hCeS i)
  have hCWD (i j : Fin p × Fin k) (hij : i ≠ j) : Disjoint (CW i) (CW j) :=
    (disjoint_map _).mpr (hCeD i j hij)
  have hCWC (x : W) (hx : x ∉ Z) : ∃ i, x ∈ CW i := by
    rcases x with x | l
    · obtain ⟨i, hi⟩ := hCeC x
      exact ⟨i, mem_map_of_mem _ hi⟩
    · exact (hx (inr_mem_dummies l)).elim
  have hEdeg (x : W) : let δ := if x ∈ Z then (p*f)*(r*t) else r*t
      inDegree E x = δ ∧ outDegree E x = δ := by
    have h := winding_exceptional_reserve_exact_semidegrees CW hn hf2 mStyle hCWS hCWD hCWC F hFp x
    simpa only [Fintype.card_fin] using h
  -- ordinary data in the coordinates of the robust decomposition lemma
  let c' (v : ↥Zᶜ) := c (un.symm v)
  let X' (i : Fin k) := (univ : Finset ↥Zᶜ).filter fun v => c' v = i
  let Y' (j : Fin w) := (Y j).map un.toEmbedding
  have hX' (i : Fin k) : X' i = (X i).map un.toEmbedding := by
    ext v
    obtain ⟨x, rfl⟩ := un.surjective v
    simp only [X', X, c', mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
    constructor
    · intro h
      exact mem_map_of_mem un.toEmbedding (mem_filter.mpr ⟨mem_univ _, h⟩)
    · intro h
      obtain ⟨y, hy, he⟩ := mem_map.mp h
      rw [← un.injective he]
      exact (mem_filter.mp hy).2
  have hYmem (j : Fin w) (v : ↥Zᶜ) : v ∈ Y' j ↔ un.symm v ∈ Y j := by
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := mem_map.mp h
      change un.symm (un y) ∈ _
      rwa [Equiv.symm_apply_apply]
    · intro h
      exact mem_map.mpr ⟨_, h, un.apply_symm_apply v⟩
  have hX'S (i : Fin k) : #(X' i) = m := by rw [hX', card_map]; exact hX i
  have hY'S (j : Fin w) : #(Y' j) = 4*a := (card_map _).trans (hYCard j)
  have hcardZ : Fintype.card ↥Zᶜ = Fintype.card α := (Fintype.card_congr un).symm
  have hLow (D : Digraph α) {ε' d' : ℝ} {A B : Finset α} (h : IsLowerSuperregularPair D ε' d' A B) :
      IsLowerSuperregularPair (induced (hostD T D) Zᶜ) ε' d' (A.map un.toEmbedding)
        (B.map un.toEmbedding) := by
    have h₁ := lower_pull (T := T) h
    rw [← induced_hostD] at h₁
    exact h₁
  have hroutFle (i : IF) : routF i ≤ Gd := (hroutF i).trans (Xf i.1 i.2).realD_le
  have hdegF (i : IF) (v : α) := (Xf i.1 i.2).routD_degree (rowF i.1 i.2) v
  have hXP₁ (j : Fin k) : IsLowerSuperregularPair (induced H₁ Zᶜ) P.ε₀ P.dB (X' j) (X' (s j)) := by
    rw [hX', hX']
    apply hLow
    exact lower_after_rout routF hroutFle hroutFD hdegF hm0 (hX j) (hX _) P.initial_pos hε₀
      P.base_density_pos.le (by rw [hcIF]; exact hb₁) (hXP j)
  have hYP₁ (j : Fin w) :
      IsLowerSuperregularPair (induced H₁ Zᶜ) P.εW dW (Y' j) (Y' (finRotate w j)) := by
    apply hLow
    exact lower_after_rout routF hroutFle hroutFD hdegF (by omega) (hYCard j) (hYCard _)
      P.walk_sample_pos hεW hdW.le (by rw [hcIF]; exact hb₂) (hYP j)
  have hCoverX (v : ↥Zᶜ) : ∃ i, v ∈ X' i := ⟨c' v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hDisX (i j : Fin k) (hij : i ≠ j) : Disjoint (X' i) (X' j) := by
    apply disjoint_filter.mpr
    intro v _ h₁ h₂
    exact hij (h₁.symm.trans h₂)
  have hDisY (i j : Fin w) (hij : i ≠ j) : Disjoint (Y' i) (Y' j) :=
    (disjoint_map _).mpr (hYDis i j hij)
  have hCoverY (v : ↥Zᶜ) : ∃ j, v ∈ Y' j := by
    obtain ⟨j, hj⟩ := hYCover (un.symm v)
    exact ⟨j, (hYmem j v).mpr hj⟩
  obtain ⟨B, Q, M, hCA, hLU, hCAE, hBP, hBN, hQY, hQS, hQD, hMD, hDeg⟩ :=
    hReserve Z H₁ E X' Y' m a nF (p*f) r₁ r₂ (r*t) r rDiamond γ hEH hEdeg
      ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hN4))
      hm0 ha hLen hCoverX hDisX hX'S hCoverY hDisY hY'S hXP₁ hYP₁ bounds
  let e : ↥Zᶜ ↪ W := Function.Embedding.subtype _
  let Base := liftDirectedPair e e B
  let U := liftDirectedPair e e
    (successorCellMatchingUnion Q ((finRotate w).prodCongr (Equiv.refl (Fin 4))) M)
  let CAw : Digraph W := Base ⊔ U
  let CA : Digraph α := ⟨fun x y => CAw.Adj (.inl x) (.inl y)⟩
  have hCAs (x y : W) (h : CAw.Adj x y) : x ∉ Z ∧ y ∉ Z := by
    rcases h with ⟨x', y', rfl, rfl, _⟩ | ⟨x', y', rfl, rfl, _⟩ <;>
      exact ⟨mem_compl.mp x'.prop, mem_compl.mp y'.prop⟩
  have hCAo : CAw = ordD T CA := by
    ext x y
    constructor
    · intro h
      rcases x with x | l
      · rcases y with y | l
        · exact h
        · exact ((hCAs _ _ h).2 (inr_mem_dummies l)).elim
      · exact ((hCAs _ _ h).1 (inr_mem_dummies l)).elim
    · intro h
      obtain ⟨x, y, rfl, rfl, h⟩ := ordD_supp h
      exact h
  have hCAH (x y : α) (h : CA.Adj x y) : Gd.Adj x y ∧ ¬ RF.Adj x y := (hCA h).1
  have hCAF (i : IF) : Disjoint CA (realF i) := by
    rw [disjoint_iff_inf_le]
    rintro x y ⟨h, h'⟩
    by_cases hrt : (routF i).Adj x y
    · exact (hCAH x y h).2 (Digraph.iSup_adj.mpr ⟨i, hrt⟩)
    · exact dg_false (x := .inl x) (y := .inl y) hCAE
        h ((hE _ _).mpr ⟨i, (FixSys.encD_inl (hrF i.1 i.2) x y).mpr ⟨h', hrt⟩⟩)
  have hinl (x : α) : (Sum.inl x : W) ∉ Z := mem_compl.mp (inl_mem_ord x)
  have hCAd (v : α) : inDegree CA v = r₁+r₂ ∧ outDegree CA v = r₁+r₂ := by
    obtain ⟨ho, hi⟩ := degrees_sup_of_disjoint CAw E (disjoint_iff_inf_le.mp hCAE) (.inl v)
    have h₁ := hDeg (.inl v)
    have h₂ := hEdeg (.inl v)
    simp only [hinl v, ite_false] at h₁ h₂
    have h₃ := degrees_ordD (T := T) CA v
    rw [← hCAo] at h₃
    have h₄ : inDegree (CAw ⊔ E) (.inl v) = r₁+r₂+r*t := h₁.1
    have h₅ : outDegree (CAw ⊔ E) (.inl v) = r₁+r₂+r*t := h₁.2
    omega
  refine ⟨CA, fun x y h => (hCAH x y h).1, hCAd, fun a j => hCAF (a, j), ?_⟩
  intro Xc hrealC hrealFC hCAC hFictC
  -- rows of the coarse systems
  have hPc (a : Fin sC) (j : Fin 1 × Fin 7) : #(Xc a j).P = m :=
    (Xc a j).cardS.symm.trans (hX _)
  have hmemF (i : IF) (l : Fin T) : (rowF i.1 i.2 l).1 ∈ famA Ce hn i.2 ∧
      (rowF i.1 i.2 l).2 ∈ famA Ce hn i.2 := (Xf i.1 i.2).cons_mem ((hrF i.1 i.2).cons l)
  have hinj₁ (i : IF) : Function.Injective fun l => (rowF i.1 i.2 l).1 := by
    intro l l' h
    by_contra hne
    exact disjoint_left.mp ((hrF i.1 i.2).disj l l' hne) (mem_pairEnds.mpr (Or.inl rfl))
      (mem_pairEnds.mpr (Or.inl h))
  have hinj₂ (i : IF) : Function.Injective fun l => (rowF i.1 i.2 l).2 := by
    intro l l' h
    by_contra hne
    exact disjoint_left.mp ((hrF i.1 i.2).disj l l' hne) (mem_pairEnds.mpr (Or.inr rfl))
      (mem_pairEnds.mpr (Or.inr h))
  have hIFc (s : Finset IF) : #s ≤ r*t*(p*f) := (card_le_univ s).trans_eq hcIF
  obtain ⟨rowC, hrC, hsC, hav⟩ := exists_fam_rows (T := T) (R₀ := r*t*(p*f)) (O₀ := r*t*(p*f))
    (t₀ := t₀) Xc (fun l => univ.image fun i : IF => (rowF i.1 i.2 l).1)
    (fun l => univ.image fun i : IF => (rowF i.1 i.2 l).2)
    (fun x => (card_slots_le (fun (i : IF) l => (rowF i.1 i.2 l).1) (fun i => famA Ce hn i.2) hinj₁
      (fun i l => (hmemF i l).1) x).trans (hIFc _))
    (fun x => (card_slots_le (fun (i : IF) l => (rowF i.1 i.2 l).2) (fun i => famA Ce hn i.2) hinj₂
      (fun i l => (hmemF i l).2) x).trans (hIFc _))
    (fun l => card_image_le.trans (hIFc _)) (fun l => card_image_le.trans (hIFc _)) hFictC
    (by simp only [Fintype.card_fin]; omega)
    (fun a j => by
      have := hbigC j
      rw [hPc]
      simp only [Fintype.card_fin]
      omega)
  let IC := Fin sC × (Fin 1 × Fin 7)
  let realC (i : IC) := (Xc i.1 i.2).realD
  let routC (i : IC) := (Xc i.1 i.2).routD (rowC i.1 i.2)
  let real (i : IF ⊕ IC) : Digraph α := match i with
    | .inl i => realF i
    | .inr i => realC i
  let rout (i : IF ⊕ IC) : Digraph α := match i with
    | .inl i => routF i
    | .inr i => routC i
  have hrout (i : IF ⊕ IC) : rout i ≤ real i := by
    rcases i with i | i
    · exact hroutF i
    · exact fun _ _ h => h.1
  have hreal : Pairwise fun i j => Disjoint (real i) (real j) := by
    rintro (i | i) (j | j) hij
    · exact hrealF' (fun h => hij (congrArg _ h))
    · exact hrealFC _ _ _ _
    · exact (hrealFC _ _ _ _).symm
    · exact hrealC i.1 j.1 i.2 j.2 (fun h => hij (congrArg _ h))
  have hroutD : Pairwise fun i j => Disjoint (rout i) (rout j) :=
    fun i j hij => (hreal hij).mono (hrout i) (hrout j)
  have hrealle (i : IF ⊕ IC) : real i ≤ Gd := by
    rcases i with i | i
    · exact (Xf i.1 i.2).realD_le
    · exact (Xc i.1 i.2).realD_le
  let RA := ⨆ i, rout i
  let H₂ : Digraph W := hostD T (Gd \ RA)
  have hcI : Fintype.card (IF ⊕ IC) = r*t*(p*f)+sC*7 := by
    rw [Fintype.card_sum, hcIF]
    simp [IC]
  have hunr (i : IF ⊕ IC) (x y : α) (h : (real i).Adj x y) (hn' : ¬ (rout i).Adj x y) :
      (Gd \ RA).Adj x y := by
    refine ⟨hrealle i h, fun h₃ => ?_⟩
    obtain ⟨i', hi'⟩ := Digraph.iSup_adj.mp h₃
    by_cases he : i' = i
    · exact hn' (he ▸ hi')
    · exact disjoint_iff_inf_le.mp (hreal he) ⟨hrout i' hi', h⟩
  have hCAreal (i : IF ⊕ IC) : Disjoint CA (real i) := by
    rcases i with i | i
    · exact hCAF i
    · exact hCAC i.1 i.2
  have hFixLe : CAw ⊔ E ≤ H₂ := by
    rintro x y (h | h)
    · rw [hCAo] at h
      obtain ⟨x, y, rfl, rfl, h⟩ := ordD_supp h
      refine (⟨(hCAH x y h).1, fun h₃ => ?_⟩ : (Gd \ RA).Adj x y)
      obtain ⟨i, hi⟩ := Digraph.iSup_adj.mp h₃
      exact disjoint_iff_inf_le.mp (hCAreal i) ⟨h, hrout i hi⟩
    · obtain ⟨i, hi⟩ := (hE x y).mp h
      rcases x with x | l <;> rcases y with y | l'
      · obtain ⟨h₁, h₂⟩ := (FixSys.encD_inl (hrF i.1 i.2) x y).mp hi
        exact hunr (.inl i) x y h₁ h₂
      · trivial
      · trivial
      · exact hi
  let G₂ : Digraph W := H₂ \ (CAw ⊔ E)
  have hencC (a : Fin sC) (j : Fin 1 × Fin 7) : (Xc a j).encD (rowC a j) ≤ G₂ := by
    have hdE (x y : W) (h : ((Xc a j).encD (rowC a j)).Adj x y) : ¬ E.Adj x y := by
      intro h'
      obtain ⟨i, hi⟩ := (hE x y).mp h'
      exact disjoint_iff_inf_le.mp (FixSys.encD_disjoint (hrF i.1 i.2) (hrC a j)
        (hrealFC i.1 a i.2 j) (fun l => ⟨fun he => (hav a j l).1 (mem_image.mpr ⟨i, mem_univ _, he⟩),
          fun he => (hav a j l).2 (mem_image.mpr ⟨i, mem_univ _, he⟩)⟩)) ⟨hi, h⟩
    have hdC (x y : W) (h : ((Xc a j).encD (rowC a j)).Adj x y) : ¬ CAw.Adj x y := by
      intro h'
      rw [hCAo] at h'
      obtain ⟨x, y, rfl, rfl, h'⟩ := ordD_supp h'
      exact disjoint_iff_inf_le.mp (hCAC a j)
        ⟨h', ((FixSys.encD_inl (hrC a j) x y).mp h).1⟩
    intro x y h
    refine ⟨?_, fun h' => h'.elim (hdC x y h) (hdE x y h)⟩
    rcases x with x | l <;> rcases y with y | l'
    · obtain ⟨h₁, h₂⟩ := (FixSys.encD_inl (hrC a j) x y).mp h
      exact hunr (.inr (a, j)) x y h₁ h₂
    · trivial
    · trivial
    · exact h
  obtain ⟨F', hF'd, hF'p⟩ := exists_fam_intervals Xc rowC hrC hrealC hsC hencC
  let Xp (i : Fin (14*q)) : Finset ↥Zᶜ := X' (finCongr hk.symm i)
  have hk' : 0 < 14*q := by omega
  have hidx : 7*(2*q) = 14*q := by omega
  have hCcW : (fun i : Fin 1 × Fin (7*(2*q)) => ((Cc i).map .inl : Finset W)) =
      fun i => (Xp (finCongr hidx i.2)).map (Function.Embedding.subtype _) := by
    funext i
    have he : finCongr hk.symm (finCongr hidx i.2) = finCongr hk7 i.2 := Fin.ext rfl
    simp only [Xp, hX', he, Cc, map_map]
    rfl
  have hne : Nonempty ↥Zᶜ := by
    have h0 : 0 < k := by change 0 < g*u*(n+1); omega
    obtain ⟨v, _⟩ := card_pos.mp (lt_of_lt_of_eq hm0 (hX'S ⟨0, h0⟩).symm)
    exact ⟨v⟩
  have hXpC (x : ↥Zᶜ) : ∃ i, x ∈ Xp i := by
    refine ⟨finCongr hk (c' x), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact Fin.ext rfl
  have hXpD (i j : Fin (14*q)) (hij : i ≠ j) : Disjoint (Xp i) (Xp j) :=
    hDisX _ _ fun h => hij ((finCongr hk.symm).injective h)
  obtain ⟨Epk, hEpkU, hEpkD, hEpkDeg, hEpkO⟩ := coarse_packets Z Xp (by omega) hq2 hk' hidx hXpC hXpD
    (fun i => hX'S _) _ hCcW F' hF'p
  have hPairs (j : Fin k) : IsSuperregularPair (induced Base Zᶜ) ε ρ (X' j) (X' (s j)) := by
    have hInd : induced Base Zᶜ = B := by
      ext x y
      exact liftDirectedPair_adj e e B x y
    rw [hInd]
    exact superregular_recentre (hBP j) hεη hCentre
  have hBaseSupp (x y : W) (h : Base.Adj x y) :
      ∃ a b : ↥Zᶜ, a.val = x ∧ b.val = y ∧ c' b = s (c' a) := by
    obtain ⟨a', b', rfl, rfl, hab⟩ := h
    obtain ⟨i, ha', hb'⟩ := hBN a' b' hab
    exact ⟨a', b', rfl, rfl, by rw [(mem_filter.mp hb').2, (mem_filter.mp ha').2]⟩
  have hParent (j : Fin w × Fin 4) (v : ↥Zᶜ) (hv : v ∈ Q j) : c' v = parent j.1 :=
    hYParent j.1 _ ((hYmem j.1 v).mp ((hQY j.1 v).mp ⟨j.2, hv⟩))
  have hQCover (v : ↥Zᶜ) : ∃ j, v ∈ Q j := by
    obtain ⟨j, hj⟩ := hCoverY v
    obtain ⟨z, hz⟩ := (hQY j v).mpr hj
    exact ⟨(j, z), hz⟩
  have hpfrt : (p*f)*(r*t) = r*(f*k) := by
    have hkpt : k = p*t := hPC.symm
    rw [hkpt]
    ring
  have hFixDeg (v : W) :
      let δ := if v ∈ Z then r*(f*k) else r₁+r₂+r*t
      inDegree (CAw ⊔ E) v = δ ∧ outDegree (CAw ⊔ E) v = δ := by
    have h := hDeg v
    rw [hpfrt] at h
    exact h
  have hPP₂ (i : Fin (14*q)) : IsLowerSuperregularPair (ordinaryCycleHost
      (pullDirectedPair (exceptionalCoordinates Z).toEmbedding (exceptionalCoordinates Z).toEmbedding
        H₂)) aP dP (Xp i) (Xp (finRotate _ i)) := by
    have hrot : finCongr hk.symm (finRotate _ i) = s (finCongr hk.symm i) := by
      apply Fin.ext
      simp only [s, finCongr_apply, Fin.val_cast, finRotate_val_modulo]
      congr 1
      exact hk.symm
    change IsLowerSuperregularPair (induced H₂ Zᶜ) aP dP (X' _) (X' _)
    rw [hrot, hX', hX']
    apply hLow
    refine lower_after_rout rout (fun i => (hrout i).trans (hrealle i)) hroutD ?_ hm0 (hX _) (hX _)
      haP haP₁ hdP.le (by rw [hcI]; exact hb₃) (hPP _)
    rintro (i | i) v
    · exact hdegF i v
    · exact (Xc i.1 i.2).routD_degree (rowC i.1 i.2) v
  have hCZ (j) : Disjoint (CW j) Z := by
    rw [disjoint_left]
    intro x hx hz
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact hinl y hz
  have hCL (j) (v : ↥Zᶜ) (hv : v.val ∈ CW j) : c' v = j.2 := by
    obtain ⟨y, hy, he⟩ := mem_map.mp hv
    have : un y = v := Subtype.ext he
    rw [← this]
    change c (un.symm (un y)) = _
    rw [Equiv.symm_apply_apply]
    exact hCeL j y hy
  obtain ⟨Tp, hTdeg, hTle, hFinal⟩ := hMain Z Base H₂ hg hu ha hd hm hLarge hFine hBC hCount
    hCountPos (hcardZ ▸ hSize) hPC hSlotsMin hWalkSize hk hmP hmP0 c' parent colour Wl Q M CW mStyle
    hTouch F hQS hParent (fun i j hij => hQD i j hij) hMD hQCover hCWS hCZ
    (fun i j hij => hCWD i j hij) hCWC hCL hFp Epk ε aP ((le_max_left _ _).trans hN) hε hεMax hK
    hRoundSize hWinding hCountSC hFixLe hLU hCAE hFixDeg hX'S hPairs hBaseSupp le_rfl hLoss hPack
    hSix hInt hPP₂ hEpkD hEpkDeg
  let Pa : Digraph α := ⟨fun x y => Tp.Adj (un x) (un y)⟩
  have hTp : Tp = pullDirectedPair un.symm.toEmbedding un.symm.toEmbedding Pa := by
    ext x y
    change Tp.Adj x y ↔ Tp.Adj (un (un.symm x)) (un (un.symm y))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let ec := exceptionalCoordinates Z
  have hecs (x : α) : ec.symm (.inl x) = .inl (un x) := by
    rw [Equiv.symm_apply_eq]
    rfl
  -- arcs of the parity reserve
  have hPaH (x y : α) (h : Pa.Adj x y) : (Gd \ RA).Adj x y ∧ ¬ CA.Adj x y ∧
      ¬ E.Adj (.inl x) (.inl y) ∧
      ¬ (⨆ i, (Epk i).original).Adj (.inl (un x)) (.inl (un y)) := by
    have h₁ := hTle (show (liftOrdinaryCycleArcs ↥Z Tp).Adj (.inl (un x)) (.inl (un y)) from h)
    exact ⟨h₁.1.1, fun h₂ => h₁.1.2 (Or.inl h₂), fun h₂ => h₁.1.2 (Or.inr h₂), h₁.2⟩
  have hE₀ (x y : W) : (⨆ i, (Epk i).original).Adj (ec.symm x) (ec.symm y) ↔
      ∃ i : IC, ((Xc i.1 i.2).encD (rowC i.1 i.2)).Adj x y := by
    rw [hEpkU]
    change (⨆ i, ⨆ l, (F' i l).digraph).Adj (ec (ec.symm x)) (ec (ec.symm y)) ↔ _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [Digraph.iSup_adj, hF'd]
    exact ⟨fun ⟨i, j, h⟩ => ⟨(i, j), h⟩, fun ⟨i, h⟩ => ⟨i.1, i.2, h⟩⟩
  have hPareal (i : IF ⊕ IC) : Disjoint Pa (real i) := by
    rw [disjoint_iff_inf_le]
    rintro x y ⟨h, h'⟩
    obtain ⟨h₁, _, h₃, h₄⟩ := hPaH x y h
    by_cases hrt : (rout i).Adj x y
    · exact h₁.2 (Digraph.iSup_adj.mpr ⟨i, hrt⟩)
    · rcases i with i | i
      · exact h₃ ((hE _ _).mpr ⟨i, (FixSys.encD_inl (hrF i.1 i.2) x y).mpr ⟨h', hrt⟩⟩)
      · apply h₄
        rw [← hecs, ← hecs]
        exact (hE₀ _ _).mpr ⟨i, (FixSys.encD_inl (hrC i.1 i.2) x y).mpr ⟨h', hrt⟩⟩
  refine ⟨Pa, fun x y h => (hPaH x y h).1.1, fun v => ?_, ?_, fun a j => hPareal (.inl (a, j)),
    fun a j => hPareal (.inr (a, j)), ?_⟩
  · have h₁ := hTdeg (un v)
    rw [hTp] at h₁
    have h₂ := degrees_pull_unE (T := T) Pa (un v)
    rw [show (unE α T).symm (un v) = v from Equiv.symm_apply_apply _ _] at h₂
    exact ⟨h₂.1.symm.trans h₁.1, h₂.2.symm.trans h₁.2⟩
  · rw [disjoint_iff_inf_le]
    rintro x y ⟨h, h'⟩
    exact (hPaH x y h).2.1 h'
  intro J hJreg hJcross hJCA hJPa hJF hJC I cns Fi
  have hJreal (i : IF ⊕ IC) : Disjoint J (real i) := by
    rcases i with i | i
    · exact hJF i.1 i.2
    · exact hJC i.1 i.2
  let Jw := ordD T J
  have hRob (x y : W) : (pushDigraph ec (liftOrdinaryCycleArcs ↥Z Tp ⊔ ⨆ i, (Epk i).original)).Adj
      x y ↔ (ordD T Pa).Adj x y ∨ ∃ i : IC, ((Xc i.1 i.2).encD (rowC i.1 i.2)).Adj x y := by
    change (liftOrdinaryCycleArcs ↥Z Tp).Adj (ec.symm x) (ec.symm y) ∨
      (⨆ i, (Epk i).original).Adj (ec.symm x) (ec.symm y) ↔ _
    rw [hE₀]
    apply or_congr_left
    have hr (l : Fin T) : ∃ z, ec.symm (.inr l) = .inr z :=
      ⟨⟨.inr l, inr_mem_dummies l⟩, by rw [Equiv.symm_apply_eq]; rfl⟩
    rcases x with x | l <;> rcases y with y | l'
    · rw [hecs, hecs]
      exact Iff.rfl
    · obtain ⟨z, hz⟩ := hr l'
      rw [hecs, hz]
      exact Iff.rfl
    · obtain ⟨z, hz⟩ := hr l
      rw [hecs, hz]
      exact Iff.rfl
    · obtain ⟨z, hz⟩ := hr l
      obtain ⟨z', hz'⟩ := hr l'
      rw [hz, hz']
      exact Iff.rfl
  obtain ⟨Fc, Qc, mark, hFc, hQc, hFcD, hQcD, hFQ, hFm, hQm, hAll⟩ := hFinal Jw
    (fun x y h => by
      obtain ⟨x, y, rfl, rfl, _⟩ := ordD_supp h
      exact ⟨hinl x, hinl y⟩)
    (fun v => by
      rw [show induced Jw Zᶜ = _ from induced_ordD J]
      obtain ⟨h₁, h₂⟩ := degrees_pull_unE (T := T) J v
      exact ⟨h₁.trans (hJreg _).1, h₂.trans (hJreg _).2⟩)
    (fun x y h => by
      rw [show induced Jw Zᶜ = _ from induced_ordD J] at h
      exact hJcross _ _ h)
    (by
      rw [disjoint_iff_inf_le]
      rintro x y ⟨h, h'⟩
      obtain ⟨x, y, rfl, rfl, h⟩ := ordD_supp h
      rcases h' with h' | h'
      · exact dg_false (x := x) (y := y) hJCA h h'
      · obtain ⟨i, hi⟩ := (hE _ _).mp h'
        exact disjoint_iff_inf_le.mp (hJreal (.inl i))
          ⟨h, ((FixSys.encD_inl (hrF i.1 i.2) x y).mp hi).1⟩)
    (by
      rw [disjoint_iff_inf_le]
      rintro x y ⟨h, h'⟩
      obtain ⟨x, y, rfl, rfl, h⟩ := ordD_supp h
      rcases (hRob _ _).mp h' with h' | ⟨i, hi⟩
      · exact dg_false (x := x) (y := y) hJPa h h'
      · exact disjoint_iff_inf_le.mp (hJreal (.inr i))
          ⟨h, ((FixSys.encD_inl (hrC i.1 i.2) x y).mp hi).1⟩)
  let po : Fin 7 ≃ Fin 7 := Equiv.ofBijective _ parityPieceOrder_bijective
  let σ (i : IF ⊕ IC) : Equiv.Perm W := match i with
    | .inl i => Fc (mark i)
    | .inr i => Qc (finProdFinEquiv (i.1, po.symm i.2.2))
  have hdecF (i : IF) := (Xf i.1 i.2).exists_decode (hrF i.1 i.2) (Fc (mark i)) (hFc _)
    (by rw [← hFd]; exact hFm i)
  have hdecC (i : IC) := (Xc i.1 i.2).exists_decode (hrC i.1 i.2)
    (Qc (finProdFinEquiv (i.1, po.symm i.2.2))) (hQc _) (by
      have h := hQm i.1 (po.symm i.2.2)
      have h₀ (k : Fin 7) : pushDigraph ec ((Epk i.1).absorptionOrder k) =
          (Xc i.1 (0, parityPieceOrder k)).encD (rowC i.1 (0, parityPieceOrder k)) :=
        (congrArg (pushDigraph ec) (hEpkO i.1 k)).trans ((pushDigraph_pull ec _).trans (hF'd _ _))
      have h := (h₀ (po.symm i.2.2)).symm.le.trans h
      have h₁ : parityPieceOrder (po.symm i.2.2) = i.2.2 := po.apply_symm_apply _
      have h₂ : ((0, parityPieceOrder (po.symm i.2.2)) : Fin 1 × Fin 7) = i.2 :=
        Prod.ext (Subsingleton.elim _ _) h₁
      rw [h₂] at h
      exact h)
  have hdec (i : IF ⊕ IC) : ∃ τ : Equiv.Perm α, (∀ x y, τ.SameCycle x y) ∧
      (∀ x y, cns i x y → τ x = y) ∧
      ∀ x y, (τ x = y ∧ (x, y) ∉ Fi i) ↔ (σ i (.inl x) = .inl y ∨ (rout i).Adj x y) := by
    rcases i with i | i
    · exact hdecF i
    · exact hdecC i
  choose τ hτ₁ hτ₂ hτ₃ using hdec
  have hσD (i i' : IF ⊕ IC) (hii : i ≠ i') (v : W) : σ i v ≠ σ i' v := by
    rcases i with i | i <;> rcases i' with i' | i'
    · exact hFcD _ _ (fun h => hii (congrArg _ (mark.injective h))) v
    · intro h
      exact dg_false (x := v) (y := σ (.inl i) v) hFQ ⟨_, rfl⟩ ⟨_, h.symm⟩
    · intro h
      exact dg_false (x := v) (y := σ (.inl i') v) hFQ ⟨_, rfl⟩ ⟨_, h⟩
    · refine hQcD _ _ (fun h => hii ?_) v
      have h' := finProdFinEquiv.injective h
      have h₁ := congrArg Prod.fst h'
      have h₂ := po.symm.injective (congrArg Prod.snd h')
      exact congrArg Sum.inr (Prod.ext h₁ (Prod.ext (Subsingleton.elim _ _) h₂))
  have hun (x y : α) : (∃ i, σ i (.inl x) = .inl y) ↔
      (J ⊔ (CA ⊔ Pa)).Adj x y ∨ ∃ i, (real i).Adj x y ∧ ¬ (rout i).Adj x y := by
    have h₁ : (∃ i, σ i (.inl x) = .inl y) ↔
        (matchingUnion Fc ⊔ matchingUnion Qc).Adj (.inl x) (.inl y) := by
      constructor
      · rintro ⟨i | i, h⟩
        · exact Or.inl ⟨_, h⟩
        · exact Or.inr ⟨_, h⟩
      · rintro (⟨i, h⟩ | ⟨i, h⟩)
        · refine ⟨.inl (mark.symm i), ?_⟩
          change Fc (mark (mark.symm i)) _ = _
          rw [Equiv.apply_symm_apply]
          exact h
        · refine ⟨.inr ((finProdFinEquiv.symm i).1, (0, po (finProdFinEquiv.symm i).2)), ?_⟩
          change Qc (finProdFinEquiv ((finProdFinEquiv.symm i).1,
            po.symm (po (finProdFinEquiv.symm i).2))) _ = _
          rw [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
          exact h
    rw [h₁, hAll]
    change (J.Adj x y ∨ (CA.Adj x y ∨ E.Adj _ _)) ∨ _ ↔ (J.Adj x y ∨ (CA.Adj x y ∨ Pa.Adj x y)) ∨ _
    refine (or_congr Iff.rfl (hRob (.inl x) (.inl y))).trans ?_
    rw [hE]
    have h₂ : (ordD T Pa).Adj (.inl x) (.inl y) ↔ Pa.Adj x y := Iff.rfl
    rw [h₂]
    constructor
    · rintro ((h | h | ⟨i, h⟩) | h | ⟨i, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr ⟨.inl i, (FixSys.encD_inl (hrF i.1 i.2) x y).mp h⟩
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr ⟨.inr i, (FixSys.encD_inl (hrC i.1 i.2) x y).mp h⟩
    · rintro ((h | h | h) | ⟨i | i, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr ⟨i, (FixSys.encD_inl (hrF i.1 i.2) x y).mpr h⟩))
      · exact Or.inr (Or.inr ⟨i, (FixSys.encD_inl (hrC i.1 i.2) x y).mpr h⟩)
  obtain ⟨hD₁, hD₂⟩ := decoded_decomposition σ τ Fi real rout (J ⊔ (CA ⊔ Pa)) hτ₃ hrout hσD
    (fun i i' h => hreal h)
    (fun i => disjoint_sup_left.mpr ⟨hJreal i, disjoint_sup_left.mpr ⟨hCAreal i, hPareal i⟩⟩) hun
  refine ⟨τ, hτ₁, hτ₂, hD₁, fun x y => (hD₂ x y).trans (or_congr Iff.rfl (exists_congr ?_))⟩
  rintro (i | i) <;> exact Iff.rfl

end CKLOT
