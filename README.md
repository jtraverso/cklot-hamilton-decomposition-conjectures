# The 1-factorization and Hamilton decomposition conjectures for large graphs

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

Source: B. Csaba, D. Kühn, A. Lo, D. Osthus, A. Treglown,
[*Proof of the 1-factorization and Hamilton decomposition conjectures*](https://doi.org/10.1090/memo/1154),
Memoirs of the American Mathematical Society 244 (2016), no. 1154 (arXiv:1401.4159). The formalization is
by a different author; the memoir's authors were not involved.

| Memoir | Lean | Statement |
| --- | --- | --- |
| Theorem 1.1.1 | `CKLOT.theorem111` | For some `n₀`: if `n ≥ n₀` is even and `D ≥ 2⌈n/4⌉ − 1`, every `D`-regular graph on `n` vertices has a 1-factorization. |
| Theorem 1.1.3 | `CKLOT.theorem113` | For some `n₀`: if `n ≥ n₀` and `D ≥ ⌊n/2⌋`, every `D`-regular graph on `n` vertices decomposes into `⌊D/2⌋` Hamilton cycles and `D mod 2` perfect matchings. |
| Theorem 1.3.5 | `CKLOT.theorem135` | For some `ε_ex > 0` and `n₀`: if `n ≥ n₀` and `D ≥ (1/2 − ε_ex)n` is even, every `D`-regular `ε_ex`-bipartite graph on `n` vertices has a Hamilton decomposition. |
| Proposition 1.3.6 | `CKLOT.prop_1_3_6` | If `n` is even and `D ≥ 2⌈n/4⌉ − 1`, every `D`-regular graph on `n` vertices has a perfect matching. |
| Theorem 1.3.9 | `CKLOT.exists_hamilton_cycles_two_cliques` | For every `η > 0` there are `ε_ex > 0` and `n₀`: every graph on `n ≥ n₀` vertices with minimum degree at least `n/2` that is `ε_ex`-close to two disjoint copies of `K_{n/2}` has at least `(1/4 − η)n` edge-disjoint Hamilton cycles. |

[`CKLOTMainChallenge.lean`](CKLOTMainChallenge.lean) states these results and imports only Mathlib. The
numbers `n₀` and `ε_ex` are not computed, so apart from Proposition 1.3.6 nothing is claimed for any
particular order.

## Not formalized

- **Theorem 1.1.4 and Corollary 1.1.5.** Two inputs of their proof are formalized: Theorem 1.3.8
  (PALOMAR-2026-12-11-000031) and Theorem 1.3.9. Two are not: Theorem 1.3.7, quoted in the memoir from
  Kühn, Lapinskas and Osthus, and the bounds (1.1.1) on `reg_even(n, δ)`, quoted from other papers.
- The equivalent form `χ′(G) = D` of Theorem 1.1.1, and the sharpness examples.

## Differences from the memoir

- **Theorem 1.3.3.** The memoir says "for every `ε_ex > 0` there exists `n₀`". The formalized statement
  (PALOMAR-2026-12-09-000030) says "there is `ε_ex > 0`". Closeness to two cliques is monotone in `ε`, so it
  also holds for every smaller `ε_ex`. Theorems 1.1.1 and 1.1.3 only use one `ε_ex` that can be chosen small,
  and the memoir's proof of Theorem 1.3.3 also takes it small. Large `ε_ex` are not covered.
- **Lemmas 4.4.3 and 4.4.4.** An interval that goes once around the cluster cycle (`f = 1`) has the same first
  and last cluster, and the required path systems do not exist. The formalization assumes `f ≥ 2`, which holds
  in the memoir's applications.
- **Proposition 4.7.1.** The random orientation is replaced by a deterministic one. Condition (BSch4′) is not
  proved, and Lemmas 4.4.3 and 4.4.4 are proved without it.
- **Lemma 4.5.3.** The memoir cites it. Here a parametric version is used (the fixed special path systems entry of overfull-criteria, `comparator.fixed-special-systems.json`), with fictive edges
  routed through auxiliary vertices instead of a multigraph.

## What is proved here and what is imported

`CKLOTMain/` (48 modules) contains the proof of Theorem 1.3.5 (§§4.4, 4.5 and 4.7 of the memoir), Proposition
1.3.6 and the assembly of Theorems 1.1.1 and 1.1.3. The other inputs are pinned Lake dependencies:

| Entry | Repository | Input |
| --- | --- | --- |
| PALOMAR-2026-12-09-000030 | cklot-two-cliques-hamilton-decompositions | Theorem 1.3.3, Lemma 1.3.2, Theorem 1.3.9, infrastructure of Chapters 2, 3 and 5 |
| PALOMAR-2026-12-11-000031 | cklot-bipartite-hamilton-decompositions | infrastructure of §§4.2, 4.3, 4.6 and 5.5 |
| PALOMAR-2026-11-22-000032 | overfull-criteria | Theorem 1.3.4 (robust expanders) |
| fixed special path systems (ID: see `formalization.yaml`) | overfull-criteria @ `7d7c288` | bipartite robust decomposition through fixed special path systems |
| PALOMAR-2026-11-30-000040 | dense-hamilton-decompositions | auxiliary lemmas |
| PALOMAR-2026-11-08-000007 | walecki-decompositions | Walecki orderings |

The dependencies pin older revisions of overfull-criteria (`6a0889e`, `ce7f10c`). The whole build uses `7d7c288`,
which `lakefile.toml` and `lake-manifest.json` fix.

`CKLOTMain/Bipartite/BipLemma461Mu.lean` generalises `bip_cyclic_core` and `lemma_4_6_1` of
PALOMAR-2026-12-11-000031 from `μ = 0` to `μ ≥ 0`. Its two proofs follow the proofs of that entry. `BipBESFamily`, `BipApproxMain` and `BipApproxStep` state
new theorems for Steps 5–7 of §4.7. As in the memoir, these steps repeat steps of the proof of Theorem 1.3.8,
and their proofs adapt parts of `thm138_main` and `theorem138` of PALOMAR-2026-12-11-000031. All other results
of the dependencies are imported without restating them.

## Building

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`:

```
lake exe cache get
lake build
```

The dependency overfull-criteria is large: about 1300 of its modules are compiled the first time. The only axioms
are `propext`, `Classical.choice` and `Quot.sound`.
