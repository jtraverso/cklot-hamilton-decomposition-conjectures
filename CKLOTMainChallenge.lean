/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# The 1-factorization and Hamilton decomposition conjectures for large graphs

B. Csaba, D. Kühn, A. Lo, D. Osthus, A. Treglown, *Proof of the 1-factorization and Hamilton
decomposition conjectures*, Memoirs of the AMS 244 (2016), no. 1154 (arXiv:1401.4159).

* `CKLOT.theorem111`: Theorem 1.1.1, the 1-factorization conjecture for large `n`;
* `CKLOT.theorem113`: Theorem 1.1.3, the Hamilton decomposition conjecture for large `n`;
* `CKLOT.theorem135`: Theorem 1.3.5, Hamilton decompositions in the near-bipartite case;
* `CKLOT.prop_1_3_6`: Proposition 1.3.6, perfect matchings in regular graphs (every even `n`);
* `CKLOT.exists_hamilton_cycles_two_cliques`: Theorem 1.3.9, edge-disjoint Hamilton cycles in
  graphs close to two disjoint cliques.

In all results except Proposition 1.3.6 the order of the graph is at least some `n₀` that is not
computed. The memoir's Theorem 1.1.4 and Corollary 1.1.5 are not stated here.

The file imports only Mathlib. The definitions `HasSpanningCycle` and `HamiltonDecomposition` are
those of PALOMAR-2026-11-22-000032, and the definitions in the namespace `CKLOT`, except
`HasOneFactorization` and the statements, those of PALOMAR-2026-12-09-000030 and
PALOMAR-2026-12-11-000031, under the same names.
-/

@[expose] public section

namespace OverfullWork.DirectedRobustExpansion
open Finset
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

/-- A cyclic ordering visiting every vertex once and following the given adjacency. -/
def HasSpanningCycle (Adj : V → V → Prop) : Prop :=
  ∃ T : List V, ∃ x : V, T.Nodup ∧ (∀ v, v ∈ T) ∧ T.head? = some x ∧
    (T ++ [x]).IsChain Adj

/-- A Hamilton decomposition of `G` into `k` cycles: `k` spanning subgraphs of `G`, each 2-regular
and containing a spanning cycle, such that every edge of `G` lies in exactly one of them. -/
structure HamiltonDecomposition (G : SimpleGraph V) (k : ℕ) : Type u where
  factor : Fin k → SimpleGraph V
  factor_le : ∀ i, factor i ≤ G
  partition : ∀ v w, G.Adj v w → ∃! i, (factor i).Adj v w
  degrees : ∀ i v, (factor i).degree v = 2
  spanning : ∀ i, HasSpanningCycle (factor i).Adj

end OverfullWork.DirectedRobustExpansion

namespace CKLOT

open Finset

section Pairs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordered adjacent pairs from `A` to `B`; so `#(pairs G A A) = 2 e(A)`. -/
def pairs (A B : Finset V) : Finset (V × V) :=
  univ.filter fun p => p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2

/-- `G` is `ε`-close to the union of two disjoint copies of `K_{n/2}`: some `A` with
`|A| = ⌊n/2⌋` has at most `ε n²` edges to its complement. -/
def IsCloseTwoCliques (ε : ℝ) : Prop :=
  ∃ A : Finset V, #A = Fintype.card V / 2 ∧
    (#(pairs G A Aᶜ) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2

end Pairs

section CycChain

variable {α : Type*}

/-- `L`, read cyclically, follows `R`: consecutive entries and the pair (last, first) are
`R`-related. -/
def CycChain (R : α → α → Prop) (L : List α) : Prop := (L ++ L.take 1).IsChain R

/-- `u` and `v` are consecutive, in either order, in the cyclic list `L`. -/
def CycAdj (L : List α) (u v : α) : Prop :=
  ∃ i : Fin L.length, (L.get i = u ∧ L.get (finRotate _ i) = v) ∨
    (L.get i = v ∧ L.get (finRotate _ i) = u)

end CycChain

universe u

section Bipartite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is `ε`-bipartite (memoir §1.3.1): some `A` with `|A| = ⌊n/2⌋` has `e(A) ≤ ε n²` and
`e(V ∖ A) ≤ ε n²`. -/
def IsEpsBipartite (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) : Prop :=
  ∃ A : Finset V, #A = Fintype.card V / 2 ∧
    (#(pairs G A A) : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ^ 2 ∧
    (#(pairs G Aᶜ Aᶜ) : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ^ 2

end Bipartite

open scoped Classical

section Decompositions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is the edge-disjoint union of `h` Hamilton cycles `T s` (lists of length at least 3 through
every vertex, without repetitions) and `p` perfect matchings `M t` (fixed-point-free
involutions). -/
def HamMatchDecomp (G : SimpleGraph V) (h p : ℕ) : Prop :=
  ∃ (T : Fin h → List V) (M : Fin p → V → V),
    (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ 3 ≤ (T s).length) ∧
    (∀ t v, M t (M t v) = v ∧ M t v ≠ v) ∧
    (∀ u v, G.Adj u v ↔ (∃ s, CycAdj (T s) u v) ∨ ∃ t, M t u = v) ∧
    (∀ s s' u v, s ≠ s' → CycAdj (T s) u v → ¬ CycAdj (T s') u v) ∧
    (∀ t t' v, t ≠ t' → M t v ≠ M t' v) ∧
    (∀ s t v, ¬ CycAdj (T s) v (M t v))

end Decompositions

/-- **Theorem 1.1.3** (statement): for some `n₀`, every `D`-regular graph on `n ≥ n₀` vertices with
`D ≥ ⌊n/2⌋` is the edge-disjoint union of `⌊D/2⌋` Hamilton cycles and `D mod 2` perfect
matchings. -/
def Theorem113 : Prop :=
  ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), n₀ ≤ Fintype.card V → Fintype.card V / 2 ≤ D → (∀ v, G.degree v = D) →
    HamMatchDecomp G (D / 2) (D % 2)

/-- The edges of `G` are partitioned into `D` perfect matchings (fixed-point-free involutions). -/
def HasOneFactorization {V : Type*} (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∃ M : Fin D → V → V, (∀ t v, M t (M t v) = v ∧ M t v ≠ v) ∧
    (∀ u v, G.Adj u v ↔ ∃ t, M t u = v) ∧ ∀ t t' v, t ≠ t' → M t v ≠ M t' v

/-- **Theorem 1.1.1** (statement): for some `n₀`, every `D`-regular graph on `n ≥ n₀` vertices with
`n` even and `D ≥ 2⌈n/4⌉ - 1` has a 1-factorization. -/
def Theorem111 : Prop :=
  ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), n₀ ≤ Fintype.card V → Even (Fintype.card V) →
    2 * ((Fintype.card V + 3) / 4) - 1 ≤ D → (∀ v, G.degree v = D) → HasOneFactorization G D

/-- **Theorem 1.1.1** of the memoir (the 1-factorization conjecture for large `n`). -/
theorem theorem111 : Theorem111.{u} := by
  sorry

/-- **Theorem 1.1.3** of the memoir (the Hamilton decomposition conjecture for large `n`). -/
theorem theorem113 : Theorem113.{u} := by
  sorry

/-- **Theorem 1.3.5** of the memoir: for some `εex > 0` and `n₀`, every `D`-regular `εex`-bipartite
graph on `n ≥ n₀` vertices with `D` even and `D ≥ (1/2 - εex) n` has a Hamilton decomposition into
`D/2` cycles. -/
theorem theorem135 : ∃ εex : ℝ, 0 < εex ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), n₀ ≤ Fintype.card V → Even D →
    (1 / 2 - εex) * (Fintype.card V : ℝ) ≤ D → G.IsRegularOfDegree D → IsEpsBipartite G εex →
    Nonempty (OverfullWork.DirectedRobustExpansion.HamiltonDecomposition G (D / 2)) := by
  sorry

/-- **Proposition 1.3.6** of the memoir: if `n` is even and `D ≥ 2⌈n/4⌉ - 1`, every `D`-regular graph
on `n` vertices has a perfect matching. There is no lower bound on `n`. -/
theorem prop_1_3_6 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hn : Even (Fintype.card V))
    (hreg : ∀ v, G.degree v = D) (hD : 2 * ((Fintype.card V + 3) / 4) - 1 ≤ D) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  sorry

/-- **Theorem 1.3.9** of the memoir: for every `η > 0` there are `εex > 0` and `n₀` such that every
graph on `n ≥ n₀` vertices with `δ(G) ≥ n/2` that is `εex`-close to two disjoint copies of `K_{n/2}`
contains `N ≥ (1/4 - η) n` edge-disjoint Hamilton cycles `T s`. The cyclically consecutive entries
of `T s` are related by `E s`; the relations `E s` are symmetric, contained in the adjacency of `G`
and pairwise disjoint. -/
theorem exists_hamilton_cycles_two_cliques (η : ℝ) (hη : 0 < η) :
    ∃ εex : ℝ, 0 < εex ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      (∀ v, Fintype.card V ≤ 2 * G.degree v) → IsCloseTwoCliques G εex →
      ∃ N : ℕ, (1 / 4 - η) * Fintype.card V ≤ N ∧
        ∃ T : Fin N → List V, ∃ E : Fin N → V → V → Prop,
          (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s)) ∧
          (∀ s u v, E s u v → G.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
          (∀ s t u v, s ≠ t → E s u v → ¬ E t u v) := by
  sorry

end CKLOT
