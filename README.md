# Negative correlation at large fugacity in random spanning forests

Lean 4 and Mathlib formalization of the three main theorems, and the other
numbered results, of the Hexagon preprint [hexagon:2612.02155](https://hexagonmath.org/2612.02155), *Negative
correlation at large fugacity in random spanning forests*, by Igor Kortchemski
(manuscript source SHA-256
`f5594197ef08c7679dae6813f29f41dd56960bcf8687f0622e05bc06601fdde6`). Let G be a finite loopless multigraph whose parallel edges are
distinguished, with positive edge weights w. At fugacity λ > 0, a spanning
forest F (an acyclic set of edges, possibly empty) has probability
proportional to λ^|F| times the product of the weights of its edges, and
X_e is the indicator that the edge e belongs to F.

**The three main theorems are proved using only `propext`, `Quot.sound`, and
`Classical.choice`, and no `sorry` outside the three deliberate holes of the Mathlib-only module `LargeFugacityChallenge`.** See the
[formalization report](FORMALIZATION_REPORT.md) for the source-to-Lean map,
the departures from the manuscript and the verification.

## Main results

Cov(X_e, X_f) is P(e, f ∈ F) − P(e ∈ F)·P(f ∈ F). In Lean the weights are
written t·w, with t the fugacity.

| Source | Lean proof | Statement |
| --- | --- | --- |
| Theorem 1.1 | [`largeFugacity`](LargeFugacity/MainTheorems.lean) (`MainTarget`) | For every finite loopless multigraph and positive weights w: (a) for distinct edges e, f that lie on no common cycle, Cov(X_e, X_f) = 0 at every λ > 0; (b) there is a threshold L ≥ 0 such that for every λ > L and all distinct edges e, f, Cov(X_e, X_f) ≤ 0, with strict inequality if and only if e and f lie on a common cycle. A cycle is a minimal set of edges that is not a forest, so two parallel edges form a cycle. The threshold depends on G and w, not on e, f. |
| Theorem 1.2 | [`decayOrder`](LargeFugacity/MainTheorems.lean) (`OrderTarget`) | (i) For every finite loopless multigraph, positive weights w and distinct edges e, f on a common cycle, there are integers m, d ≥ 0 and a constant c > 0 with Cov(X_e, X_f) = −c·λ^(−m) + O(λ^(−m−1)) as λ → ∞; here d is the least number of edges connecting an endpoint of e to an endpoint of f, m ≤ d, and 2d + 2 is at most the number of vertices of the block (maximal 2-connected piece) containing e and f. (ii) For every n ≥ 2 there is such a graph with block order n, endpoint distance ⌊n/2⌋ − 1 and, with all weights 1, decay exponent m = ⌊n/2⌋ − 1; so both bounds are attained at once. |
| Theorem 1.3 | [`cubicEquivalence`](LargeFugacity/MainTheorems.lean) (`CubicTarget`) | Fix an integer g ≥ 3 and a set Λ ⊂ (0, ∞) with no upper bound. The following are equivalent. (1) For every finite loopless multigraph and all positive weights, any two distinct edges have nonpositive covariance (the weighted negative correlation conjecture). (2) For every simple, cubic, bipartite, 3-vertex-connected graph with at least 4 vertices, in which every cycle has at least g edges, and every fugacity t ∈ Λ (all weights equal to t), any two distinct edges have nonpositive covariance. |

The statement definitions are in [Roadmap.lean](LargeFugacity/Roadmap.lean)
and the three exports in [MainTheorems.lean](LargeFugacity/MainTheorems.lean).
Every numbered result of the manuscript, and its displayed identities
(eq:grades), (eq:implication) and (eq:phi), is formalized. The report lists the
other numbered results with their Lean declarations: Lemmas 2.1, 3.1, 4.1, 5.1,
6.1, 6.2, 6.3, Proposition 4.2, Examples 2.2 and 5.2, and Corollaries 5.3 and
5.4. It also lists the remaining departures from the manuscript, such as the
indexing of Example 2.2 and the divisibility form of Proposition 4.2.

## Where to start

- [Roadmap.lean](LargeFugacity/Roadmap.lean): the definitions of the three
  statements (`MainTarget`, `OrderTarget`, `CubicTarget`) and their parts.
- [MainTheorems.lean](LargeFugacity/MainTheorems.lean): the final exports.
- [OrderAssembly.lean](LargeFugacity/OrderAssembly.lean) (Theorem 1.1 and the
  order bound) and [CompletionAssembly.lean](LargeFugacity/CompletionAssembly.lean)
  (Theorem 1.3): how the pieces fit together.
- [ResponseInduction.lean](LargeFugacity/ResponseInduction.lean): the
  all-edge charge recursion of Proposition 4.2, the main new argument.
- [SharpOddTransfer.lean](LargeFugacity/SharpOddTransfer.lean): sharpness of
  the distance bound.

The model of forests, connectivity and weighted masses, `ForestCorrelations`,
comes from [forest-correlations](https://github.com/igor-kortchemski/forest-correlations),
the formalization of the Hexagon preprint
[hexagon:2612.02026v1](https://hexagonmath.org/2612.02026v1), as a Lake git
dependency pinned at commit `44cb4121aca1031932982aed7d6b3426ac37c440`. No copy of it is vendored in this
repository.

## Verify

After installing [Lean and Elan](https://leanprover-community.github.io/install/project.html),
run the build commands from the repository root.

```sh
lake exe cache get
lake build --wfail LargeFugacity LargeFugacitySolution
lake build LargeFugacityChallenge
```

The repository pins Lean `v4.35.0` and Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. On Linux with working Bubblewrap,
run Comparator with [comparator.json](comparator.json) (challenge module
`LargeFugacityChallenge`, solution module `LargeFugacitySolution`, theorems
`LargeFugacity.largeFugacity`, `LargeFugacity.decayOrder` and
`LargeFugacity.cubicEquivalence`) to check the theorem types, axiom closure and
proofs of the three main theorems against the Challenge, with the toolchain's
`bin` directory on `PATH`. The [formalization report](FORMALIZATION_REPORT.md#verification)
records what has been checked, with the commits it covered.

## How it was made

The manuscript was written by ChatGPT under the direction of Igor
Kortchemski, who is its author of record. The formalization was carried out
by AI workers that he coordinated. Claude Opus and Sonnet coordinated the
campaign and audited the results; GPT-6.2 Sol and GPT-6 Luna (through Codex)
and Kimi K3.1 Pro wrote the Lean proofs; GPT-6.3 Astra and Gemini Carbon
reviewed statements blind. Gemini Carbon reviewed the three main statements
blind, a blind read-back by Claude Sonnet was compared with the manuscript, and
Claude Sonnet audited them against it; Igor Kortchemski approved them on
14 December 2026.
Other numbered statements were audited by Claude Sonnet, several of them also
reviewed blind by GPT-6.3 Astra, and approved by him. No human has read the
proofs line by line, and the manuscript has not been refereed. Lean's kernel
checks the proofs, and registration in a registry is not peer review.

## License and citation

The Lean sources are licensed under [Apache-2.0](LICENSE); the license does not
cover the manuscript. Cite the Hexagon preprint hexagon:2612.02155 for the mathematics and this
repository, by commit, for the Lean development: see
[CITATION.cff](CITATION.cff). The maintainer is Igor Kortchemski; please open an
issue or a pull request on GitHub for questions or corrections.
