# Realizations and dynamics of shared-resource mass-action systems

Ordinary mass-action realizations are characterized for a finite family of two-species modules coupled through a shared resource and buffer. Every positive parameter vector admits a strongly connected realization of the same polynomial field. A complex-balanced realization at a prescribed positive state exists exactly when the state is stationary and two explicit local flux inequalities hold, even when arbitrary finite auxiliary complexes on the same species are allowed. An explicit endpoint sign test determines the untransported heterogeneous parameter locus, and the state criterion extends to directed transfers of both private species. A homogeneous specialization has the sharp sharing threshold v <= n/8, including equality. Global positive solutions and permanence uniform over compact sets of initial conditions are established. For d >= 1, the positive equilibrium is unique and is locally exponentially stable in the homogeneous family. Complex-balanced realizations yield global convergence, including with transport, and local exponential stability is established for the transported complex-balanced family. An exact example at d = 1/10 has three positive equilibria, two locally exponentially stable and one unstable.

The realization questions build on the characterization of dynamically equivalent [complex-balanced and weakly reversible systems](https://arxiv.org/abs/1812.06214v4) and the [flux-based study of disguised toric loci](https://arxiv.org/abs/2510.03621v3).

- [Manuscript](paper/main.pdf) and [LaTeX source](paper/main.tex)
- [Formal statements](Challenge.lean) and [proof entry point](Solution.lean)
- [Theorem-to-manuscript correspondence](CLAIM_MAP.md)
- [Build instructions](BUILD.md) and [verification evidence](verification/local-check.json)

All eleven selected declarations passed statement comparison and six kernel checks under Lean 4.35.0-rc2. The [release record](verification/release-check.json) identifies the unchanged checked sources and the revised manuscript.

The permanence proof uses the [endotactic permanence development](https://github.com/mmislan/palomar-endotactic-permanence/tree/c72c945264565397ecc3eee779e6bd5f3f3a061d); its source provenance and upstream acknowledgments are recorded in [NOTICE](NOTICE). The contribution is distributed under [Apache-2.0](LICENSE).
