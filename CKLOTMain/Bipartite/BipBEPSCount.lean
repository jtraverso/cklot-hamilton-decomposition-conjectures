/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTMain.Bipartite.BipScheme

/-!
# Lemma 4.4.3: the position bookkeeping (pure list combinatorics)

A position is a pair `(side, t)`: `(true, t)` is the style-`h` subcluster `A_{s+t,h}` of the
interval, `(false, t)` is `B_{s+t,h}`. A path of the system `Q` of the memoir's proof of
Lemma 4.4.3 starts in `A_s` (position `(true, 0)`), then runs through pairs `(B_b, A_a)` of
positions; its *skeleton* is the list `T` of interior positions `t` visited as `B_t A_t`, closed by
`B_s A_{s+len}`:

* `prP Ps` (positions of the pairs `Ps`), `sprP len T`, `skP len T`;
* `count_skP`: a skeleton visits every interior position `t` exactly `T.count t` times on each
  side and the boundary positions once;
* `XT len T1`, `QP len T1`, `NQ len T1`: the path `P*₁` has skeleton `T1`; for every interior `t'`
  there are `T1.count t' − 1` further paths with skeleton `I ∖ {t'}` (the memoir's `P^k_r`); then
  every position is visited exactly `NQ = 1 + Σ_{t'} (T1.count t' − 1)` times (`count_QP`), so
  the residual subclusters all have the same size (perfect matchings fill them).
-/

@[expose] public section

namespace CKLOT

set_option linter.unusedSectionVars false

/-- The positions of the pairs `(b, a)`: `B`-position `b`, then `A`-position `a`. -/
def prP (Ps : List (ℕ × ℕ)) : List (Bool × ℕ) := Ps.flatMap fun q => [(false, q.1), (true, q.2)]

/-- The pairs of a skeleton: `B_t A_t` for `t ∈ T`, then `B_0 A_len`. -/
def sprP (len : ℕ) (T : List ℕ) : List (ℕ × ℕ) := T.map (fun t => (t, t)) ++ [(0, len)]

/-- All positions of a path with skeleton `T`. -/
def skP (len : ℕ) (T : List ℕ) : List (Bool × ℕ) := (true, 0) :: prP (sprP len T)

/-- The interior positions `1, …, len − 1`. -/
def intP (len : ℕ) : List ℕ := List.range' 1 (len - 1)

theorem prP_nil : prP [] = [] := rfl

theorem prP_cons (q : ℕ × ℕ) (Ps : List (ℕ × ℕ)) :
    prP (q :: Ps) = (false, q.1) :: (true, q.2) :: prP Ps := by
  simp [prP]

theorem prP_append (Ps Qs : List (ℕ × ℕ)) : prP (Ps ++ Qs) = prP Ps ++ prP Qs := by
  simp [prP]

theorem length_prP (Ps : List (ℕ × ℕ)) : (prP Ps).length = 2 * Ps.length := by
  induction Ps with
  | nil => rfl
  | cons q Ps ih => rw [prP_cons]; simp [ih]; ring

theorem length_skP (len : ℕ) (T : List ℕ) : (skP len T).length = 2 * T.length + 3 := by
  simp [skP, length_prP, sprP]; ring

theorem mem_intP {len t : ℕ} : t ∈ intP len ↔ 1 ≤ t ∧ t < len := by
  simp only [intP, List.mem_range'_1]
  omega

theorem nodup_intP (len : ℕ) : (intP len).Nodup := List.nodup_range'

theorem length_intP (len : ℕ) : (intP len).length = len - 1 := by simp [intP]

theorem count_prP_diag (T : List ℕ) (p : Bool × ℕ) :
    (prP (T.map fun t => (t, t))).count p = T.count p.2 := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.map_cons, prP_cons, List.count_cons, List.count_cons, ih, List.count_cons]
    obtain ⟨b, u⟩ := p
    cases b <;> by_cases htu : t = u <;> simp [htu]

/-- Valid positions of an interval of length `len`. -/
def ValidP (len : ℕ) (p : Bool × ℕ) : Prop := p.2 ≤ len ∧ (p.1 = false → p.2 < len)

theorem count_skP {len : ℕ} (hlen : 1 ≤ len) {T : List ℕ} (hT : ∀ t ∈ T, 1 ≤ t ∧ t < len)
    {p : Bool × ℕ} (hp : ValidP len p) :
    (skP len T).count p = if 1 ≤ p.2 ∧ p.2 < len then T.count p.2 else 1 := by
  unfold skP sprP
  rw [prP_append, List.count_cons, List.count_append, count_prP_diag]
  obtain ⟨b, u⟩ := p
  obtain ⟨hp1, hp2⟩ := hp
  simp only at hp1 hp2 ⊢
  by_cases hu : 1 ≤ u ∧ u < len
  · rw [if_pos hu]
    have h0 : u ≠ 0 := by omega
    have h1 : u ≠ len := by omega
    cases b <;> simp [prP, beq_iff_eq, h0, h1, Ne.symm h0, Ne.symm h1]
  · rw [if_neg hu]
    have hc : T.count u = 0 := List.count_eq_zero.2 fun hm => hu (hT u hm)
    rw [hc]
    have hl0 : len ≠ 0 := by omega
    cases b
    · have : u = 0 := by have := hp2 rfl; omega
      subst this
      simp [prP, beq_iff_eq]
    · rcases Nat.eq_zero_or_pos u with h0 | h0
      · subst h0; simp [prP, beq_iff_eq, hl0, Ne.symm hl0]
      · have : u = len := by omega
        subst this
        simp [prP, beq_iff_eq, hl0, Ne.symm hl0]

/-- The skeletons of the further paths: `T1.count t' − 1` copies of `I ∖ {t'}`. -/
def XT (len : ℕ) (T1 : List ℕ) : List (List ℕ) :=
  (intP len).flatMap fun t' => List.replicate (T1.count t' - 1) ((intP len).erase t')

/-- The number of paths of `Q`. -/
def NQ (len : ℕ) (T1 : List ℕ) : ℕ := 1 + ((intP len).map fun t' => T1.count t' - 1).sum

/-- The positions of all paths of `Q`. -/
def QP (len : ℕ) (T1 : List ℕ) : List (List (Bool × ℕ)) := skP len T1 :: (XT len T1).map (skP len)

theorem sum_map_flatMap_replicate {α β : Type*} (l : List α) (k : α → ℕ) (g : α → β)
    (f : β → ℕ) :
    (((l.flatMap fun x => List.replicate (k x) (g x))).map f).sum =
      (l.map fun x => k x * f (g x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
      List.sum_replicate, List.map_cons, List.sum_cons, smul_eq_mul]

theorem length_XT (len : ℕ) (T1 : List ℕ) :
    (XT len T1).length = ((intP len).map fun t' => T1.count t' - 1).sum := by
  have := sum_map_flatMap_replicate (intP len) (fun t' => T1.count t' - 1)
    (fun t' => (intP len).erase t') (fun _ => 1)
  simp only [mul_one, List.map_const', List.sum_replicate, smul_eq_mul] at this
  rw [XT, ← this]

theorem mem_XT {len : ℕ} {T1 T : List ℕ} (hT : T ∈ XT len T1) : ∀ t ∈ T, 1 ≤ t ∧ t < len := by
  unfold XT at hT
  rw [List.mem_flatMap] at hT
  obtain ⟨t', -, hT⟩ := hT
  rw [List.mem_replicate] at hT
  rw [hT.2]
  intro t ht
  exact mem_intP.1 ((List.erase_sublist).subset ht)

theorem sum_ite_zero_of_not_mem {l : List ℕ} {u : ℕ} (hu : u ∉ l) (k : ℕ → ℕ) :
    (l.map fun t' => if t' = u then 0 else k t') = l.map k :=
  List.map_congr_left fun t' ht' => by
    have : t' ≠ u := fun h => hu (h ▸ ht')
    simp [this]

theorem sum_ite_eq_add {l : List ℕ} (hl : l.Nodup) {u : ℕ} (hu : u ∈ l) (k : ℕ → ℕ) :
    (l.map fun t' => if t' = u then 0 else k t').sum + k u = (l.map k).sum := by
  induction l with
  | nil => simp at hu
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hau : a = u
    · subst hau
      rw [sum_ite_zero_of_not_mem hl.1 k]
      simp only [if_true]
      omega
    · have hu' : u ∈ l := by
        rcases List.mem_cons.1 hu with h | h
        · exact absurd h.symm hau
        · exact h
      have := ih hl.2 hu'
      simp only [hau, if_false]
      omega

/-- **Counting**: every valid position is visited exactly `NQ` times by the paths of `Q`. -/
theorem count_QP {len : ℕ} (hlen : 1 ≤ len) {T1 : List ℕ} (hT1 : ∀ t ∈ T1, 1 ≤ t ∧ t < len)
    (hcov : ∀ t, 1 ≤ t → t < len → t ∈ T1) {p : Bool × ℕ} (hp : ValidP len p) :
    ((QP len T1).flatten).count p = NQ len T1 := by
  rw [List.count_flatten, QP, List.map_cons, List.sum_cons, List.map_map]
  have hX : ∀ T ∈ XT len T1, (skP len T).count p =
      if 1 ≤ p.2 ∧ p.2 < len then T.count p.2 else 1 := fun T hT => count_skP hlen (mem_XT hT) hp
  rw [List.map_congr_left (fun T hT => (show (List.count p ∘ skP len) T = _ from hX T hT)),
    count_skP hlen hT1 hp, XT, sum_map_flatMap_replicate, NQ]
  split_ifs with hu
  · have hu' : p.2 ∈ intP len := mem_intP.2 hu
    have hcnt : ∀ t' ∈ intP len, ((intP len).erase t').count p.2 = if t' = p.2 then 0 else 1 := by
      intro t' _
      rw [List.count_erase, List.count_eq_one_of_mem (nodup_intP len) hu']
      by_cases h : t' = p.2 <;> simp [h]
    rw [List.map_congr_left (fun t' ht' => by rw [hcnt t' ht'])]
    have hmi : ∀ t' : ℕ, (T1.count t' - 1) * (if t' = p.2 then 0 else 1) =
        if t' = p.2 then 0 else T1.count t' - 1 := by
      intro t'; by_cases h : t' = p.2 <;> simp [h]
    simp only [hmi]
    have := sum_ite_eq_add (nodup_intP len) hu' (fun t' => T1.count t' - 1)
    have hpos : 1 ≤ T1.count p.2 := List.count_pos_iff.2 (hcov _ hu.1 hu.2)
    omega
  · simp only [mul_one]

/-- The number of paths is `NQ`. -/
theorem length_QP (len : ℕ) (T1 : List ℕ) : (QP len T1).length = NQ len T1 := by
  simp [QP, length_XT, NQ]; omega

theorem sum_ite_le_one {l : List ℕ} (hl : l.Nodup) (a : ℕ) :
    (l.map fun t => if a = t then 1 else 0).sum ≤ 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hab : a = b
    · subst hab
      have : (l.map fun t => if a = t then 1 else 0) = l.map fun _ => 0 :=
        List.map_congr_left fun t ht => by
          have : a ≠ t := fun h => hl.1 (h ▸ ht)
          simp [this]
      rw [this]
      simp
    · have := ih hl.2
      simp only [hab, if_false]
      omega

theorem sum_count_le_length {l : List ℕ} (hl : l.Nodup) :
    ∀ T : List ℕ, (l.map fun t => T.count t).sum ≤ T.length
  | [] => by simp
  | a :: T => by
    have ih := sum_count_le_length hl T
    have h1 : (l.map fun t => (a :: T).count t) =
        (l.map fun t => T.count t + if a = t then 1 else 0) :=
      List.map_congr_left fun t _ => by rw [List.count_cons]; simp [beq_iff_eq]
    have h2 : (l.map fun t => T.count t + if a = t then 1 else 0).sum =
        (l.map fun t => T.count t).sum + (l.map fun t => if a = t then 1 else 0).sum := by
      rw [← List.sum_map_add]
    have h3 : (l.map fun t => if a = t then 1 else 0).sum ≤ 1 := sum_ite_le_one hl a
    rw [h1, h2, List.length_cons]
    omega

/-- With `T1 = T0 ++ Z`, `Z` duplicate-free: `NQ ≤ 1 + |T0|`. -/
theorem NQ_le {len : ℕ} (T0 Z : List ℕ) (hZ : Z.Nodup) : NQ len (T0 ++ Z) ≤ 1 + T0.length := by
  unfold NQ
  have h : ∀ t' ∈ intP len, (T0 ++ Z).count t' - 1 ≤ T0.count t' := by
    intro t' _
    rw [List.count_append]
    have := List.nodup_iff_count_le_one.1 hZ t'
    omega
  have := List.sum_le_sum (l := intP len) h
  have h2 := sum_count_le_length (nodup_intP len) T0
  omega

/-- Total number of positions of `Q`. -/
theorem length_flatten_QP {len : ℕ} (T0 Z : List ℕ) (hZ : Z.Nodup) (hZl : Z.length ≤ len) :
    ((QP len (T0 ++ Z)).flatten).length ≤ (2 * len + 7) * (T0.length + 1) := by
  rw [List.length_flatten, QP, List.map_cons, List.sum_cons, List.map_map, length_skP]
  have hX : ∀ T ∈ XT len (T0 ++ Z), (List.length ∘ skP len) T ≤ 2 * len + 5 := by
    intro T hT
    unfold XT at hT
    rw [List.mem_flatMap] at hT
    obtain ⟨t', -, hT⟩ := hT
    rw [List.mem_replicate] at hT
    simp only [Function.comp, length_skP, hT.2]
    have := List.length_erase_le (l := intP len) (a := t')
    rw [length_intP] at this
    omega
  have hs := List.sum_le_sum (l := XT len (T0 ++ Z)) hX
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hs
  have hl := length_XT len (T0 ++ Z)
  have hn := NQ_le (len := len) T0 Z hZ
  unfold NQ at hn
  have hXl : (XT len (T0 ++ Z)).length ≤ T0.length := by omega
  have hm := Nat.mul_le_mul_right (2 * len + 5) hXl
  rw [List.length_append]
  nlinarith
