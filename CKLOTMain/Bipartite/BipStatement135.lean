/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipStatement
public import OverfullWork.RobustHamiltonDecomposition

/-!
# Statement of CKLOT, Theorem 1.3.5

`Theorem135`: there are `εex > 0` and `n₀` such that every `D`-regular `εex`-bipartite graph on
`n ≥ n₀` vertices with `D ≥ (1/2 − εex) n` even has a Hamilton decomposition. `IsEpsBipartite` is
the definition of PALOMAR-2026-12-11-000031.
-/

@[expose] public section

namespace CKLOT

open OverfullWork.PrunedCore OverfullWork.DirectedRobustExpansion Finset

universe u

/-- **Theorem 1.3.5** (bipartite case of the Hamilton decomposition conjecture). -/
def Theorem135 : Prop :=
  ∃ εex : ℝ, 0 < εex ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), n₀ ≤ Fintype.card V → Even D →
    (1 / 2 - εex) * (Fintype.card V : ℝ) ≤ D → G.IsRegularOfDegree D → IsEpsBipartite G εex →
    Nonempty (HamiltonDecomposition G (D / 2))

end CKLOT
