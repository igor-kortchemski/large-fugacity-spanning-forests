# Formalization report

## Purpose and scope

This report records the coverage of the mathematical results of the manuscript
and the substantive differences between the written and the formal statements.

- **Paper and version:** *Negative correlation at large fugacity in random
  spanning forests*, third revision of the manuscript `large_fugacity.tex`
  (14 December 2026), SHA-256
  `f5594197ef08c7679dae6813f29f41dd56960bcf8687f0622e05bc06601fdde6`. The
  manuscript is by Igor Kortchemski; it was written by ChatGPT under his
  direction. It is deposited on Hexagon as [hexagon:2612.02155](https://hexagonmath.org/2612.02155),
  and it is not redistributed in this repository.
- **Declared scope:** every numbered result: Theorems 1.1, 1.2 and 1.3,
  Lemmas 2.1, 3.1, 4.1, 5.1, 6.1, 6.2 and 6.3, Proposition 4.2, Examples 2.2
  and 5.2, and Corollaries 5.3 and 5.4, and the displayed identities (eq:grades),
  (eq:implication) and (eq:phi). The introduction's literature remarks,
  the discussion of the main ideas and the figures are not formalized.
- **Lean repository:** <https://github.com/igor-kortchemski/large-fugacity-spanning-forests>.
- **Lean and Mathlib:** Lean `v4.35.0`, Mathlib at
  `56a005855ea17e0b0958f73ec801ae140b0a1679`. The model `ForestCorrelations`
  (finite networks, forests, connectivity, weighted masses) comes from
  [forest-correlations](https://github.com/igor-kortchemski/forest-correlations),
  the formalization of the Hexagon preprint
  [hexagon:2612.02026v1](https://hexagonmath.org/2612.02026v1), pinned as a
  Lake git dependency (no vendored copy) at commit `44cb4121aca1031932982aed7d6b3426ac37c440`.

## Statements in prose

A network is a finite set of vertices and a finite set of edge labels, each
with two distinct endpoints, so parallel edges are distinguished and there are
no loops. A forest is a set of labels in which every label is a bridge of the
set. The fugacity t multiplies every weight: the covariance of the edge
indicators X_e, X_f at fugacity t and weights w is that of the forest law with
weights t·w (Lean `scaledCov`; `cov` when t is already absorbed in the
weights). A circuit is a minimal set of labels that is not a forest; e and f
lie on a common cycle (`CommonCycle`) if some circuit contains both. The block
order of e is the number of vertices incident to e or to a label that shares a
circuit with e. The endpoint distance of e and f is the least cardinality of a
set of labels that connects an endpoint of e to an endpoint of f
(`EndpointDist`).

- **Theorem 1.1** (`MainTarget`). For every network and positive weights w:
  (a) for distinct e, f on no common cycle, the covariance is 0 at every
  fugacity t > 0; (b) there exists L ≥ 0 such that for every t > L and all
  distinct e, f, the covariance is ≤ 0, and it is < 0 if and only if e and f
  lie on a common cycle. L depends on the network and w, not on e, f.
- **Theorem 1.2** (`OrderTarget`, the conjunction of `OrderBound` and
  `Sharpness`). Order bound: for every network, positive weights and distinct e,
  f on a common cycle, there are naturals m, d and c > 0 such that
  Cov + c·t^(−m) = O(t^(−m−1)) as t → ∞, d is the endpoint distance of e and
  f, m ≤ d and 2d + 2 ≤ the block order of e. Sharpness: for every n ≥ 2 there
  is a network with distinct e, f on a common cycle, block order n, endpoint
  distance ⌊n/2⌋ − 1 and, with all weights equal to 1, decay exponent
  m = ⌊n/2⌋ − 1.
- **Theorem 1.3** (`CubicTarget`). For every integer g ≥ 3 and every set
  Λ ⊂ (0, ∞) that is not bounded above, the following are equivalent. (1) For
  every network and all positive weights u (the fugacity is absorbed in u),
  every pair of distinct edges has covariance ≤ 0 (`Weighted`). (2) For every
  t ∈ Λ and every network that is simple (no two labels join the same pair),
  bipartite, cubic, has at least 4 vertices, has every circuit of at least g
  labels, and stays connected after the deletion of any two vertices, every
  pair of distinct edges has covariance ≤ 0 at constant weight t (`TestAt
  Cubic`).

## Source correspondence

All paths are relative to the repository root, and every declaration is in the
namespace `LargeFugacity` (inside the namespace shown for the file).

| ID | Paper result | Lean declaration (file) | Coverage | Notes |
| --- | --- | --- | --- | --- |
| T1.1 | Theorem 1.1 | `LargeFugacity.largeFugacity : MainTarget` (`LargeFugacity/MainTheorems.lean`), from `OrderAssembly.mainTarget_of_response` and `Roadmap.main_of_order` | Complete | Statement approved; see Review. |
| T1.2 | Theorem 1.2 | `LargeFugacity.decayOrder : OrderTarget`, that is `orderBound` and `SharpOddTransfer.sharpness` (`LargeFugacity/MainTheorems.lean`, `LargeFugacity/SharpOddTransfer.lean`) | Complete | Statement approved; see Review. |
| T1.3 | Theorem 1.3 | `LargeFugacity.cubicEquivalence : CubicTarget` (`LargeFugacity/MainTheorems.lean`), from `CompletionAssembly.cubicTarget_of_hyps` and `Roadmap.cubic_of_reductions` | Complete | Statement approved; see Review. |
| L2.1 | Lemma 2.1 | `LemmaBlocks.independent_of_distinct_blocks`, `prob_independent_of_distinct_blocks`, `cov_eq_block`, `cov_asymptotic` (`LargeFugacity/LemmaBlocks.lean`) | Complete | D6. |
| E2.2 | Example 2.2 | `LayerTransfer.layeredNetwork` (`LargeFugacity/LayerTransfer.lean`); `SharpGeometry.commonCycle_layeredNetwork`, `endpointDist_layeredNetwork`, `blockOrder_layeredNetwork`, and for the added path `oddLayeredNetwork`, `commonCycle_oddLayeredNetwork`, `endpointDist_oddLayeredNetwork` (`LargeFugacity/SharpGeometry.lean`), `SharpOdd.blockOrder_oddLayeredNetwork` (`LargeFugacity/SharpOdd.lean`); `LayerTransferIteration.rayleighNumerator_eq_reflected_transferPower`, `rayleighNumerator_first_grade`, `layeredNetwork_unit_decay`, `sharpness_even_orders` (`LargeFugacity/LayerTransferIteration.lean`); `SharpOddTransfer.oddLayeredNetwork_unit_decay`, `sharpness_odd_orders` (`LargeFugacity/SharpOddTransfer.lean`) | Complete | D4. Formula (2.3) is proved in reflected form, as the transfer power `reflect (4k) ((2X²(1+2X))^k)`; the decay exponent is proved on both graphs. |
| L3.1 | Lemma 3.1 | `EulerReal.F`, `F_eq_eval`, `ward`, `root_probe_self`, `root_probe_edge`, `root_probe_edge_link` (`LargeFugacity/EulerReal.lean`); polynomial forms `WardAssembly.ward_polynomial`, `probe_polynomial_self`, `probe_polynomial_edge` (`LargeFugacity/WardAssembly.lean`) | Complete | D7. |
| L4.1 | Lemma 4.1 | `ChargeRecursion.familySpan_eq_dip`, `dip_potential_support` (`LargeFugacity/ChargeRecursion.lean`); either endpoint as anchor: `AnchorChoice.familySpan_eq_dip`, `AnchorChoice.dip_potential_support` (`LargeFugacity/AnchorChoice.lean`) | Complete | D5. |
| P4.2 | Proposition 4.2 | `ResponseInduction.response_grade`, `singleton_response` (`LargeFugacity/ResponseInduction.lean`) | Complete | D8. |
| L5.1 | Lemma 5.1 | `CoefficientPhi.Phi`, `onesided`, `support_growth` (`LargeFugacity/CoefficientPhi.lean`) | Complete | D1, D2, D3. |
| E5.2 | Example 5.2 | `ExampleSix.weightedTreeSum_unitWeight`, `rayleighNumerator_coeff_zero`, `rayleighNumerator_coeff_one`, `rayleighNumerator_coeff_two`, `voltageSquareSum_zero`, `voltageSquareSum_one`, `voltageSquareSum_two`, `phi_sub_sq_div_1024_isBigO` (`LargeFugacity/ExampleSix.lean`) | Complete | D4. |
| C5.3 | Corollary 5.3 | `MatrixLink.fixed_matrix_recursion` (`LargeFugacity/MatrixLink.lean`) | Complete | D5. |
| C5.4 | Corollary 5.4 | `ThresholdBlock.threshold` (`LargeFugacity/ThresholdBlock.lean`) | Complete | |
| L6.1 | Lemma 6.1 | `CoreFamily.exists_core_family` (`LargeFugacity/CoreFamily.lean`): for a connected positively weighted network with distinct nonparallel marks e, f and an unmarked label, one family `H : ℝ → MarkedNetwork` of constant-weight (weight t) networks whose sector ratios converge to that of (G, w, e, f) as t → ∞, which is eventually simple bipartite of girth at least 3, connected, of maximum degree at most 3, with three degree-two vertices on every circuit, and whose circuit lengths and number of degree-two vertices eventually exceed every N. The reduction `CoreApproximation.approx` (`LargeFugacity/CoreApproximation.lean`) is also kept. | Complete | Approved by the author on 14 December 2026. |
| L6.2 | Lemma 6.2 | `AuxIteration.auxIterationHyp : CompletionAssembly.AuxIterationHyp` (`LargeFugacity/AuxIteration.lean`), through `SpliceOneStep.goodIterate` | Complete | D9; see Remarks. |
| L6.3 | Lemma 6.3 | `CompleteConvergence.complete` (`LargeFugacity/CompleteConvergence.lean`): for a core H (`Core H g`, g ≥ 3), fixed t > 0, distinct e, f and ε > 0, there is a network G with `Cubic G g`, an undirected embedding j of H into G, and `|sectorRatio G (fun _ => t) (j.label e) (j.label f) - sectorRatio H (fun _ => t) e f| < ε`. Also `LeafCompletion.leafBalanceHyp` and `CompletionAssembly.complete_of_hyps`. | Complete | Approved by the author on 14 December 2026. |
| G | (eq:grades), (eq:implication) | `FirstNonzeroSign.rayleighGrade`, `cernayPolynomial_eval_eq_sum_rayleighGrade`, `rayleighGrade_eq_rayleighNumerator_coeff`, `firstNonzeroSign` (`LargeFugacity/FirstNonzeroSign.lean`): for distinct e, f, positive weights and j ≤ 2n − 4, if the grades H_i vanish for all i < j then H_j ≥ 0. | Complete | D10. Approved by the author. |
| PHI | (eq:phi) | `PhiLogDerivative.neg_deriv_deriv_log_Zfun`, `hasDerivAt_deriv_log_Zfun`, `eventually_hasDerivAt_inner`, `Phi_eq_sum_rayleighGrade` (`LargeFugacity/PhiLogDerivative.lean`): for z > 0, the derivatives exist and −∂_{w_e}∂_{w_f} log Z = Φ(z) = (Σ_j H_j z^j)/(Z(z)/z)². | Complete | D2. For z > 0 only; nothing is asserted at z = 0. Approved by the author. |


## Substantive differences

Each difference is a formalization choice or an imprecision of the written
statement; none changes what the manuscript asserts. No error in the
manuscript's statements was recorded.

### D1 Lemma 5.1: zero charges are kept

The manuscript discards zero charges from its families. The Lean families keep
them, with multiplicity. This does not change the sets A_r and U_r or the
coefficients C_r. Formalization choice.

### D2 Lemma 5.1: the function Φ in covariance form

Lean defines Φ(z) as −Cov at weights w/z, divided by w_e·w_f
(`CoefficientPhi.Phi`), and `onesided` is stated for this covariance form. Its
identity with the manuscript's −∂_e ∂_f log Z, and with the quotient of
(eq:phi), is the theorem group of `PhiLogDerivative` (for z > 0 only).
Formalization choice.

### D3 Lemma 5.1: connectivity hypotheses

`onesided` and `support_growth` assume that the network is connected and that
the weights are positive, and take f = ov with o the source and v the target
of the label f. The vertices o and v are distinct because networks are
loopless. `support_growth` also assumes that deleting any one vertex leaves
the remaining vertices connected (`hconnDeleted`), which is the situation in a
block, where the manuscript applies the lemma. Imprecision of the written
statement, which does not say where the lemma is used.

### D4 Examples 2.2 and 5.2: indexing

`layeredNetwork k` has k + 1 pairs of vertices, so the manuscript's k is the
Lean k + 1. The decay exponent, the endpoint distance and the Rayleigh grade
are k in Lean and k − 1 in the manuscript, and the block order is 2(k + 1).
Example 5.2, with k = 3 in the manuscript, is `layeredNetwork 2`. Formalization
choice.

### D5 Lemma 4.1 and Corollary 5.3: the anchor a

The manuscript fixes an anchor a in the endpoints of e. The main Lean
declarations take a = the source of e. `AnchorChoice` proves Lemma 4.1 for
either endpoint. The orientation flip in Corollary 5.3, which negates the
matrices B_g and leaves the summands unchanged, is not formalized: Corollary
5.3 is stated with the anchor at the source of e, and its hypothesis `hdel`
(G minus any vertex stays connected on positive edges) is the block condition.
No theorem applies it to the block network. Formalization choice.

### D6 Lemma 2.1: the asymptotic formula

`cov_asymptotic` takes the tree sum T as `weightedTreeSum`, assumes e ≠ f
(the setting of the manuscript's grades) and that the first m coefficients of
the Rayleigh polynomial vanish. It also assumes that the next coefficient H_m
is nonzero, a hypothesis that its proof does not use. Imprecision of the
written statement.

### D7 Lemma 3.1: real fugacity and orientation

The identities are proved for real z > 0, with the derivative ∂_f log Z taken
in the weight of f. `root_probe_edge` assumes that f has source o;
`root_probe_edge_link` covers either orientation of f. Polynomial versions
(identities of polynomials in z) are `WardAssembly.ward_polynomial` and
`probe_polynomial_*`. Formalization choice.

### D8 Proposition 4.2: divisibility form

The statement O(z^(r+1)) is proved as polynomial divisibility by X^(r+1) of
the response polynomial minus X^r times the leading response, for every list
R of vertices outside A_r and every set B between the deleted set D_r and the
full index set. The singleton case is `singleton_response`. Formalization
choice.

### D9 Lemma 6.2: the form used by Theorem 1.3

Lemma 6.2 is `CompletionAssembly.AuxIterationHyp`, the existence of the cubic
bipartite graph with the pairwise edge-disjoint cuts of size two, proved as
`AuxIteration.auxIterationHyp`. Lemmas 6.1 and 6.3 are formalized in their own
form (`CoreFamily.exists_core_family`, `CompleteConvergence.complete`; see the
table). Formalization choice.

### D10 (eq:implication): connectivity

`firstNonzeroSign` is stated for a connected network, as in the manuscript; its
proof does not use connectivity (the hypothesis is named `_hG`). It is proved
from Theorem 1.1. Formalization choice.

## Verification

The checks of the publication candidate, with their commands:

- `lake build --wfail LargeFugacity LargeFugacitySolution` and
  `lake build LargeFugacityChallenge`: builds with warnings treated as errors
  (the Challenge's three `sorry` holes are declared with `warn.sorry false`).
  `LargeFugacityChallenge` imports Mathlib modules only.
- Comparator with `comparator.json` (challenge module `LargeFugacityChallenge`,
  solution module `LargeFugacitySolution`, theorems `LargeFugacity.largeFugacity`,
  `LargeFugacity.decayOrder`, `LargeFugacity.cubicEquivalence`, permitted axioms
  `propext`, `Quot.sound`, `Classical.choice`), with the NanoDa kernel enabled.
- A declaration anchor check of the three theorem statements.

Results:

- The `--wfail` build of `LargeFugacity`, `LargeFugacityChallenge` and
  `LargeFugacitySolution` passes.
- Comparator, in export mode with the NanoDa and Lean paranoid kernels, accepts
  the three theorems, with the permitted axioms `propext`, `Classical.choice`
  and `Quot.sound`.
- The declaration anchor check passes.
- On a fresh clone of commit `dfca7ab` with public dependencies (December
  2026), the builds above passed and Comparator ran without its
  Bubblewrap sandbox and accepted the three theorems with Lean's default and
  paranoid kernels and NanoDa.
- The GitHub CI (`.github/workflows/lean.yml`) passed at commit `3a049c9`
  (December 2026): the builds above and `lake comparator` in its Bubblewrap
  sandbox, accepted by NanoDa and Lean's default kernel.
- The submitter's full Palomar preflight (pipeline commit `e54accd`, profile
  `palomar-standard-v1`) passed at commit `5bd88c3` in December 2026: the
  con-ron checker accepted 33,922 declarations, NanoDa accepted, Comparator
  accepted the three theorems, with no warnings. It is distinct from
  Palomar's own verification of a submitted commit.
- The commits after `dfca7ab` change only `README.md`, this report,
  `formalization.yaml` and `CITATION.cff`.
- Finite arithmetic cross-checks of the layered-network formulas on 2 to 9
  vertices were run during development with exact enumeration; they are
  regression tests and not part of the proof.

## Remarks

`LargeFugacity/AuxiliarySpliceIteration.lean` is an infrastructure module used
by `SpliceOneStep`. Its `iterate_from_empty` takes an arbitrary step function as
hypothesis and is not used by any main theorem. Lemma 6.2 is proved through
`SpliceOneStep.goodIterate` and `AuxIteration.auxIterationHyp`.

## Review

The statements of Theorems 1.1, 1.2 and 1.3 (`MainTarget`, `OrderTarget`,
`CubicTarget`) were reviewed blind by Gemini Carbon against the manuscript
(exact match on all three). Claude Sonnet read them back blind and audited
their fidelity, and Igor Kortchemski approved them on 14 December 2026.
Lemmas 2.1, 3.1 and 5.1 and Example 5.2 were audited by Claude Sonnet, Lemmas
2.1, 3.1 and 5.1 and Corollaries 5.3 and 5.4 were also reviewed blind by GPT-6.3
Astra, and he approved them on the same day on the condition, met, that
Lemma 3.1 hold for either orientation of f. Lemma 4.1, Proposition 4.2,
Example 2.2 and Lemma 6.2 were audited by Claude Sonnet as steps of
the three main proofs. Lemmas 6.1 and 6.3 and the identities (eq:grades),
(eq:implication) and (eq:phi) were audited by Claude Sonnet, read back blind,
reviewed blind by GPT-6.3 Astra, and approved by Igor Kortchemski on
14 December 2026, after their proofs were complete. Registration in a registry is not peer review. Nobody
has read the proofs line by line, and the manuscript itself has not been
refereed.
