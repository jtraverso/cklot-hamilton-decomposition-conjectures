/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipAlpha
public import CKLOTMain.Bipartite.BipNumbers
public import OverfullWork.ChenShanFixedWalkLayout

@[expose] public section

/-!
# The bipartite robust decomposition lemma with all parameters chosen

`bip_robust_alpha` instantiates `fixed_alpha_decomposition` with the parameters of `BipNum` and the
bi-universal walk of `exists_short_chord_walk_layout` (memoir Lemma 4.5.1 with `ℓ' = 6`). The rows
of the walk are six subcells `Ro` of every cluster.

* `DecompOf cns Fi U`: the arcs of `U` and the non-fictive pairs of all special path systems are
  partitioned by the non-fictive arcs of Hamilton cycles, each following its own system.
* `BipRob`: the conclusion of memoir Lemma 4.5.3.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
  OverfullWork.ChenShan OverfullWork.ChenShan.ExpandedCycleVisit
open scoped Classical

universe u

/-- The parity of a cluster position. -/
def parK {k : ℕ} (x : Fin k) : Bool := decide (x.val % 2 = 1)

theorem parK_rotate {k : ℕ} (hk : 2 ∣ k) (x : Fin k) : parK (finRotate k x) = !parK x := by
  have hx := x.isLt
  obtain ⟨l, rfl⟩ := hk
  unfold parK
  rw [finRotate_val_modulo]
  rcases Nat.lt_or_ge (x.val + 1) (2 * l) with h | h
  · rw [Nat.mod_eq_of_lt h]
    by_cases h₁ : x.val % 2 = 1
    · simp [h₁, show (x.val + 1) % 2 ≠ 1 by omega]
    · simp [h₁, show (x.val + 1) % 2 = 1 by omega]
  · have h₂ : x.val + 1 = 2 * l := by omega
    rw [h₂, Nat.mod_self]
    simp [show x.val % 2 = 1 by omega]

/-- The size of an interval with the first cell of the next one. -/
theorem card_famA {α J : Type*} {f q s : ℕ} {C : J × Fin (f * q) → Finset α} (hs : ∀ i, #(C i) = s)
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (hf : 2 ≤ f) (hq : 0 < q) (j : J × Fin f) :
    #(famA C hq j) = (q + 1) * s := by
  have hrot : finRotate f j.2 ≠ j.2 := by
    intro h
    have h₁ := congrArg Fin.val h
    have h₂ := j.2.isLt
    rw [finRotate_val_modulo] at h₁
    rcases Nat.lt_or_ge (j.2.val + 1) f with h₃ | h₃
    · rw [Nat.mod_eq_of_lt h₃] at h₁
      omega
    · have h₄ : j.2.val + 1 = f := by omega
      rw [h₄, Nat.mod_self] at h₁
      omega
  have hinj (i i' : Fin f) (p p' : Fin q) (h : intervalPosition i p = intervalPosition i' p') :
      i = i' ∧ p = p' := Prod.ext_iff.mp (finProdFinEquiv.injective h)
  have h₁ : Disjoint (univ.biUnion fun p => C (j.1, intervalPosition j.2 p))
      (famS C hq (famNext J f j)) := by
    rw [disjoint_biUnion_left]
    intro p _
    apply hd
    intro h
    exact hrot (hinj _ _ _ _ (congrArg Prod.snd h)).1.symm
  rw [famA, card_union_of_disjoint h₁, card_biUnion (fun p _ p' _ h => hd _ _ (fun he =>
    h (hinj _ _ _ _ (congrArg Prod.snd he)).2))]
  rw [sum_congr rfl (fun p _ => hs _)]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, famS, hs]
  ring

/-- Hamilton cycles following given special path systems and partitioning all arcs. -/
def DecompOf {α I : Type*} (cns : I → α → α → Prop) (Fi : I → Finset (α × α)) (U : Digraph α) :
    Prop :=
  ∃ τ : I → Equiv.Perm α, (∀ i x y, (τ i).SameCycle x y) ∧ (∀ i x y, cns i x y → τ i x = y) ∧
    (∀ i i' x, i ≠ i' → (x, τ i x) ∉ Fi i → (x, τ i' x) ∉ Fi i' → τ i x ≠ τ i' x) ∧
    ∀ x y, (∃ i, τ i x = y ∧ (x, y) ∉ Fi i) ↔ U.Adj x y ∨ ∃ i, cns i x y ∧ (x, y) ∉ Fi i

/-- The conclusion of memoir Lemma 4.5.3 for the fine special factors `Xf`. The coarse factors have
cells `Cc`; `side` is the bipartition. -/
def BipRob {α : Type*} [Fintype α] (Gd : Digraph α) (side : α → Bool) (rca r sC : ℕ) (t₀ : ℝ)
    {J J' : Type*} {f n f' n' r₃ : ℕ} {Ce : J × Fin (f * n) → Finset α} {hn : 0 < n}
    (Xf : Fam Gd Ce hn r₃) (Cc : J' × Fin (f' * n') → Finset α) (hn' : 0 < n') : Prop :=
  ∃ CA : Digraph α, CA ≤ Gd ∧ (∀ v, inDegree CA v = rca ∧ outDegree CA v = rca) ∧
    (∀ a j, Disjoint CA (Xf a j).realD) ∧
    ∀ Xc : Fam Gd Cc hn' sC,
    (∀ a b j j', (a, j) ≠ (b, j') → Disjoint (Xc a j).realD (Xc b j').realD) →
    (∀ a b j j', Disjoint (Xf a j).realD (Xc b j').realD) →
    (∀ a j, Disjoint CA (Xc a j).realD) → (∀ a j, (#(Xc a j).Fict : ℝ) ≤ t₀) →
    ∃ Pa : Digraph α, Pa ≤ Gd ∧ (∀ v, inDegree Pa v = 5 * sC ∧ outDegree Pa v = 5 * sC) ∧
      Disjoint Pa CA ∧ (∀ a j, Disjoint Pa (Xf a j).realD) ∧ (∀ a j, Disjoint Pa (Xc a j).realD) ∧
      ∀ H : Digraph α, (∀ v, inDegree H v = r ∧ outDegree H v = r) →
        (∀ x y, H.Adj x y → side y = !side x) → Disjoint H CA → Disjoint H Pa →
        (∀ a j, Disjoint H (Xf a j).realD) → (∀ a j, Disjoint H (Xc a j).realD) →
        DecompOf (I := (Fin r₃ × (J × Fin f)) ⊕ (Fin sC × (J' × Fin f')))
          (fun i => match i with
            | .inl i => (Xf i.1 i.2).cons
            | .inr i => (Xc i.1 i.2).cons)
          (fun i => match i with
            | .inl i => (Xf i.1 i.2).Fict
            | .inr i => (Xc i.1 i.2).Fict) (H ⊔ (CA ⊔ Pa))

/-- Clusters, styles and walk cells of a vertex type, with all opposite pairs superregular. -/
structure ClusterData {α : Type*} [Fintype α] (Gd : Digraph α) (k f m : ℕ) (ε : ℝ)
    (c : α → Fin k) (Ce : Fin f × Fin k → Finset α) (Ro : (Bool × Fin 3) × Fin k → Finset α) :
    Prop where
  cardX : ∀ i, #(univ.filter fun v => c v = i) = m
  cardC : ∀ j, #(Ce j) = m / f
  disjC : ∀ i j, i ≠ j → Disjoint (Ce i) (Ce j)
  coverC : ∀ x, ∃ j, x ∈ Ce j
  labelC : ∀ j v, v ∈ Ce j → c v = j.2
  cardR : ∀ j, #(Ro j) = 4 * (m / 24)
  disjR : ∀ i j, i ≠ j → Disjoint (Ro i) (Ro j)
  coverR : ∀ x, ∃ j, x ∈ Ro j
  labelR : ∀ j v, v ∈ Ro j → c v = j.2
  srX : ∀ x y, parK y = !parK x →
    IsSuperregularPair Gd ε (1 / 2) (univ.filter fun v => c v = x) (univ.filter fun v => c v = y)
  srR : ∀ b b' x y, parK y = !parK x → IsSuperregularPair Gd ε (1 / 2) (Ro (b, x)) (Ro (b', y))

/-- The relations between the round numbers (memoir Corollary 4.5.4). -/
structure BipRounds (f k m r t r₁ r₂ sC : ℕ) (ξ ρu : ℝ) : Prop where
  r_pos : 0 < r
  r_lower : ξ * m ≤ r
  small : (r₁ : ℝ) + r₂ + r * t + r + sC ≤ ρu * m
  styles : f * t = k
  coarse : sC + (f * f - 1) * (r * t) = r₁ + r₂ + r
  second : 768 * (f * (r * t)) ≤ r₂

set_option maxHeartbeats 1600000 in
/-- **Memoir Lemma 4.5.3 with its constants.** -/
theorem bip_robust_alpha (ρu : ℝ) (hρu : 0 < ρu) (userFloor : ℕ) :
    ∃ f : ℕ, userFloor ≤ f ∧ 0 < f ∧ 42 ∣ f ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ n q : ℕ, f + 3 ≤ n + 1 → 15 ≤ q → ∀ hk : 7 * (2 * q) = f * (n + 1),
      ∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, 24 ∣ m → f ∣ m →
      ∃ r t r₁ r₂ sC : ℕ, BipRounds f (f * (n + 1)) m r t r₁ r₂ sC ξ ρu ∧
        ∀ {α : Type u} [Fintype α] (Gd : Digraph α) (c : α → Fin (f * (n + 1)))
          (Ce : Fin f × Fin (f * (n + 1)) → Finset α)
          (Ro : (Bool × Fin 3) × Fin (f * (n + 1)) → Finset α) (hn : 0 < n + 1) (hq : 0 < 2 * q),
          ClusterData Gd (f * (n + 1)) f m ε c Ce Ro →
          ∀ Xf : Fam Gd Ce hn (r * t),
          (∀ a b j j', (a, j) ≠ (b, j') → Disjoint (Xf a j).realD (Xf b j').realD) →
          (∀ a j, (#(Xf a j).Fict : ℝ) ≤ κ * m) →
          BipRob Gd (fun v => parK (c v)) (r₁ + r₂) r sC (κ * m) Xf
            (fun i : Fin 1 × Fin (7 * (2 * q)) => univ.filter fun v => c v = finCongr hk i.2) hq := by
  obtain ⟨P, hρ, hρ1, hε₀, hεW, g, u, hg, hg6, hu, hfl, hdvd, hfine, h16, h300, hnum⟩ :=
    exists_bip_numbers (ρu / 8) (by positivity) userFloor
  have hf0 : 0 < g * u := Nat.mul_pos (by omega) hu
  have h42 : 42 ∣ g * u := by
    have h7 : 7 ∣ g * u := ((Nat.dvd_mul_right 7 g).mul_right _).trans hdvd
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 6 7) (hg6.mul_right u) h7
  let ε := min (min P.ε₀ P.εW) aPar / 4
  have hε : 0 < ε := by
    have h₁ := P.initial_pos
    have h₂ := P.walk_sample_pos
    have h₃ := aPar_pos
    dsimp only [ε]
    positivity
  have hε1 : ε ≤ P.ε₀ / 4 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
    (by norm_num)
  have hε2 : ε ≤ P.εW / 4 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
    (by norm_num)
  have hε3 : ε ≤ aPar / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨g * u, hfl, hf0, h42, ε, hε, by linarith, ?_⟩
  intro n q hn hq hk
  have hk14 : g * u * (n + 1) = 14 * q := by omega
  let k := g * u * (n + 1)
  have hk0 : 0 < k := Nat.mul_pos hf0 (by omega)
  have hk2 : 2 ∣ k := ⟨7 * q, by change g * u * (n + 1) = _; omega⟩
  obtain ⟨N, hN⟩ := fixed_alpha_decomposition.{u} P.ρ P.rho_pos hρ1 q hq (1 / 4) (by norm_num)
    (by norm_num) (1 / 4) (by norm_num) P hε₀ hεW (12 * k) (by positivity)
  obtain ⟨κ, ξ, hκ, hξ, m₀, hm₀⟩ := hnum n q N hn (by omega)
  refine ⟨κ / 2, ξ, by positivity, hξ, max m₀ ⌈2 / κ⌉₊, ?_⟩
  intro m hm h24 hfm
  obtain ⟨D⟩ := hm₀ m ((le_max_left _ _).trans hm) h24 hfm
  have hm1 : κ / 2 * m ≤ D.t₀ := by
    have h₁ : (2 / κ : ℝ) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
    rw [div_le_iff₀ hκ] at h₁
    linarith [D.fict]
  have hsm := D.small
  have hmr : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h3 : ((D.R.r₃ : ℕ) : ℝ) = D.R.r * D.t := by exact_mod_cast D.fine
  refine ⟨D.R.r, D.t, D.R.r₁, D.R.r * (96 * (2 * 3) * g ^ 2 * (g * u * (n + 1))), D.R.rDiamond,
    ⟨D.R.r_pos, D.R.r_lower, ?_, D.styles, ?_, ?_⟩, ?_⟩
  · have h₁ : P.ρ * (m : ℝ) ≤ ρu / 8 * m := mul_le_mul_of_nonneg_right hρ hmr
    have h₂ : ((D.R.r₂ : ℕ) : ℝ) =
        ((D.R.r * (96 * (2 * 3) * g ^ 2 * (g * u * (n + 1))) : ℕ) : ℝ) := by exact_mod_cast D.second
    rw [← h₂]
    linarith
  · have := D.R.coarse_eq
    rw [D.fine, D.second] at this
    exact this
  · have h₂ : 2 ≤ g ^ 2 := by nlinarith
    have key (y t k : ℕ) (h : g * u * t = k) :
        768 * (g * u * (y * t)) ≤ y * (96 * (2 * 3) * g ^ 2 * k) := by
      subst h
      calc 768 * (g * u * (y * t)) = 768 * (y * (g * u * t)) := by ring
        _ ≤ 576 * g ^ 2 * (y * (g * u * t)) := Nat.mul_le_mul_right _ (by omega)
        _ = y * (96 * (2 * 3) * g ^ 2 * (g * u * t)) := by ring
    exact key _ _ _ D.styles
  intro α _ Gd c Ce Ro hn' hq' hC Xf hreal hFict
  -- the walk
  have hpar (x : Fin k) : parK (finRotate k x) = !parK x := parK_rotate hk2 x
  obtain ⟨w, parent, colour, Wl, hshore, hadj⟩ : ∃ (w : ℕ) (parent : Fin w → Fin k)
      (colour : Fin w → Bool) (Wl : BiWalkOccurrenceLayout (finRotate k) parent colour 3),
      Wl.shore = parK ∧ ∀ i, parK (parent (finRotate w i)) = !parK (parent i) :=
    exists_short_chord_walk_layout hk0 ⟨fun x y => parK y = !parK x⟩ parK 2 le_rfl hpar
      (fun _ _ h => h) hpar (fun x => by
        change parK (finRotate k (finRotate k x)) = !parK ((finRotate k).symm x)
        have h₁ := hpar ((finRotate k).symm x)
        rw [Equiv.apply_symm_apply] at h₁
        rw [hpar, hpar, h₁]
        simp)
  have hw : w = 6 * k := by
    have := Fintype.card_congr Wl.order
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at this
    omega
  have hw2 : 2 ≤ w := by
    rw [hw]
    omega
  have hma : 0 < m / 24 := by
    have := D.m_pos
    omega
  have hpar' (i : Fin w) : (Wl.order i).2.2 = parent i := (Wl.occurrence i).2.1
  let Y (i : Fin w) := Ro (((Wl.order i).1, (Wl.order i).2.1), parent i)
  have hmono {η : ℝ} (hη : ε ≤ η) {A B : Finset α} (h : IsSuperregularPair Gd ε (1 / 2) A B)
      {d : ℝ} (hd : d ≤ 1 / 4) : IsLowerSuperregularPair Gd η d A B :=
    ⟨1 / 2, by linarith, by norm_num, superregular_recentre h (by linarith) (by simpa using hη)⟩
  have h24' : m = 4 * (2 * 3) * (m / 24) := by
    obtain ⟨l, rfl⟩ := h24
    omega
  have hm2 : m = 2 * (m / 2) := by omega
  have hcardα : Fintype.card α = k * m := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset α)) (t := (univ : Finset (Fin k)))
      (f := c) (fun _ _ => mem_univ _)
    rw [card_univ] at h
    rw [h, sum_congr rfl (fun i _ => hC.cardX i), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hm2c : ((2 * (m / 2) : ℕ) : ℝ) = m := by exact_mod_cast hm2.symm
  have hfamC (j : Fin (g * u) × Fin (g * u)) :
      (n + 2) * (m / (g * u)) ≤ #(famA Ce hn' j) :=
    (card_famA hC.cardC hC.disjC (by nlinarith) hn' j).ge
  have hfamX (j : Fin 1 × Fin 7) : (2 * q + 1) * m ≤
      #(famA (fun i : Fin 1 × Fin (7 * (2 * q)) => univ.filter fun v => c v = finCongr hk i.2) hq'
        j) :=
    (card_famA (fun i => hC.cardX _) (fun i i' h => by
      apply disjoint_filter.mpr
      intro v _ h₁ h₂
      exact h (Prod.ext (Subsingleton.elim _ _) ((finCongr hk).injective (h₁.symm.trans h₂))))
      (by norm_num) hq' j).ge
  have hbF := D.bigF
  have hbC := D.bigC
  have hF₀ (x : ℕ) (h : (x : ℝ) ≤ κ / 2 * m) : x ≤ D.t₀ := by exact_mod_cast h.trans hm1
  obtain ⟨CA, hc₁, hc₂, hc₃, hc₄⟩ := hN (a := m / 24) (d := 3) (b := D.b) (dCount := D.count)
    (mP := m / 2) (T := D.t₀ + 2 * (D.R.r * D.t * (g * u * (g * u)) + D.R.rDiamond * 7))
    (t₀ := D.t₀) Gd hg hu hma (by norm_num) h24' D.large hfine D.batch D.pairs D.count_pos
    (by rw [hcardα]; exact D.core) D.styles h300 hw2 hk14 hk hm2 (by have := D.m_pos; omega)
    c parent colour Wl Y Ce (m / (g * u)) D.touch hn' hq' (fun j => hC.cardR _)
    (fun j v hv => hC.labelR _ v hv)
    (fun i j hij => hC.disjR _ _ (fun h => hij (by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
      obtain ⟨h₃, h₄⟩ := Prod.ext_iff.mp h₁
      exact Wl.order.injective (Prod.ext h₃ (Prod.ext h₄ (by rw [hpar', hpar']; exact h₂))))))
    (fun v => by
      obtain ⟨⟨⟨b₁, b₂⟩, x⟩, hv⟩ := hC.coverR v
      refine ⟨Wl.order.symm (b₁, (b₂, x)), ?_⟩
      have h₁ := hpar' (Wl.order.symm (b₁, (b₂, x)))
      rw [Equiv.apply_symm_apply] at h₁
      change v ∈ Ro (((Wl.order _).1, (Wl.order _).2.1), parent _)
      rw [Equiv.apply_symm_apply, ← h₁]
      exact hv)
    hC.cardC hC.disjC hC.coverC hC.labelC hC.cardX Xf (P.ρ / 512) hreal
    (fun a j => hF₀ _ (hFict a j)) le_rfl
    (fun j => hbF.trans_le (hfamC j)) (fun j => hbC.trans_le (hfamX j)) D.min₁ D.min₂
    (by have := P.rho_pos; positivity) le_rfl D.foot D.cycle h16
    (by rw [hw]; push_cast; linarith)
    (fun j => hmono hε1 (hC.srX _ _ (hpar j)) P.base_density_le)
    (fun j => hmono hε2 (hC.srR _ _ _ _ (hadj j)) le_rfl)
    (fun j => hmono hε3 (hC.srX _ _ (hpar j)) le_rfl) D.del₁ D.del₂ D.del₃
    (by have := D.margins; rw [D.fine, D.second] at this; exact this.some)
    ((abs_nonneg _).trans D.centre) D.centre
    (by have := D.R.coarse_eq; rw [D.fine, D.second] at this; exact this)
    (by rw [hm2c, ← D.second, ← D.fine]; exact D.loss) (by rw [hm2c]; exact D.pack)
    (by rw [hm2c]; exact D.six) (by rw [hm2c]; exact D.int)
  refine ⟨CA, hc₁, hc₂, hc₃, fun Xc x₁ x₂ x₃ x₄ => ?_⟩
  obtain ⟨Pa, p₁, p₂, p₃, p₄, p₅, p₆⟩ := hc₄ Xc x₁ x₂ x₃ (fun a j => hF₀ _ (x₄ a j))
  refine ⟨Pa, p₁, p₂, p₃, p₄, p₅, fun H h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  obtain ⟨τ, t₁, t₂, t₃, t₄⟩ :=
    p₆ H h₁ (fun x y h => by rw [hshore]; exact h₂ x y h) h₃ h₄ h₅ h₆
  refine ⟨τ, t₁, ?_, ?_, ?_⟩
  · rintro (i | i) x y h
    · exact t₂ (.inl i) x y h
    · exact t₂ (.inr i) x y h
  · rintro (i | i) (i' | i') x hne h h'
    · exact t₃ (.inl i) (.inl i') x hne h h'
    · exact t₃ (.inl i) (.inr i') x hne h h'
    · exact t₃ (.inr i) (.inl i') x hne h h'
    · exact t₃ (.inr i) (.inr i') x hne h h'
  · intro x y
    have h := t₄ x y
    simp only [Sum.exists] at h ⊢
    exact h

end CKLOT
