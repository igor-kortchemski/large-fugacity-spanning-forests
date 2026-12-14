module

public import LargeFugacity.BlockSubnetwork
public import LargeFugacity.CovarianceBridge

/-!
# Lemma 2.1: blocks and the first covariance grade

The source statement is `lem:blocks` (line 223) of `large_fugacity.tex`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace LargeFugacity.LemmaBlocks

open ForestCorrelations Blocks BlockEquivalence Filter Asymptotics
open LargeFugacity.ForestGrade LargeFugacity.ForestReflection
open scoped Classical

variable {V E : Type}

/-- Labels in distinct blocks are independent at every positive choice of
weights. -/
theorem independent_of_distinct_blocks [Fintype E]
    (G : Network V E) (w : E → ℝ) (hw : ∀ i, 0 < w i)
    {e f : E} (h : ¬ SameBlock G e f) : cov G w e f = 0 := by
  apply BlockFactorization.cov_eq_zero_of_not_commonCycle G w (fun i => (hw i).le)
  · intro hef
    subst f
    exact h (sameBlock_refl G e)
  · intro hc
    exact h (sameBlock_of_commonCycle hc)

/-- The joint inclusion law for labels in distinct blocks factorises. -/
theorem prob_independent_of_distinct_blocks [Fintype E]
    (G : Network V E) (w : E → ℝ) (hw : ∀ i, 0 < w i)
    {e f : E} (h : ¬ SameBlock G e f) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) =
      prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
  apply ForestFactor.prob_separate G
    (BlockFactorization.block_disjoint_complement G e)
    (BlockFactorization.block_circuitsSeparated G e)
    (BlockFactorization.block_union_complement G e) w (fun i => (hw i).le)
  · intro F
    simp [BlockFactorization.mem_blockEdges, sameBlock_refl]
  · intro F
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hf
      refine ⟨hf, ?_⟩
      intro hfB
      exact h ((BlockFactorization.mem_blockEdges G).mp hfB)
    · exact And.left

/-- Covariance of labels in one block is unchanged by passing to that block's
network. -/
theorem cov_eq_block [Fintype E]
    (G : Network V E) (w : E → ℝ) (hw : ∀ i, 0 < w i)
    {e f : E} (h : SameBlock G e f) :
    cov G w e f = cov (BlockSubnetwork.blockNetwork G e)
      (BlockSubnetwork.blockWeight G e w)
      (BlockSubnetwork.liftLabel G (sameBlock_refl G e))
      (BlockSubnetwork.liftLabel G h) := by
  exact BlockSubnetwork.cov_eq_block_network G e w (fun i => (hw i).le) h

/-- The signed asymptotic formula of `lem:blocks`, with `T` the weighted
spanning-tree sum and `H_m` the first nonzero Rayleigh coefficient.

The distinct-label hypothesis is the setting of `eq:grades` and is required by
the normalized two-weight derivative formula. Nonvanishing identifies the
first grade; the signed remainder argument itself does not use it.
-/
theorem cov_asymptotic [Fintype V] [Fintype E]
    (G : Network V E) (hG : ∀ x y, Conn G Finset.univ x y)
    (w : E → ℝ) (hw : ∀ i, 0 < w i) {e f : E} (hef : e ≠ f) {m : ℕ}
    (hgrade : ∀ j < m, (rayleighNumerator G w e f).coeff j = 0)
    (_hHm : (rayleighNumerator G w e f).coeff m ≠ 0) :
    (fun t : ℝ => cov G (t • w) e f +
      (w e * w f * (rayleighNumerator G w e f).coeff m /
        (weightedTreeSum G w) ^ 2) * t ^ (-(m : ℤ))) =O[atTop]
      (fun t : ℝ => t ^ (-(m : ℤ) - 1)) := by
  let _ : Nonempty V := ⟨G.src e⟩
  have hT : 0 < (normalizedForestPolynomial G w).coeff 0 := by
    rw [coeff_zero_normalizedForestPolynomial]
    exact weightedTreeSum_pos G w hw hG
  have hO := CovarianceBridge.scaledCov_isBigO_atTop G w hw hef hgrade hT
  rw [coeff_zero_normalizedForestPolynomial] at hO
  apply hO.congr'
  · filter_upwards with t
    rw [show t • w = (fun g => t * w g) from rfl]
    simp only [scaledCov, zpow_neg, zpow_natCast]
    ring
  · filter_upwards with t
    rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring]
    simp only [zpow_neg, zpow_natCast, one_div]

end LargeFugacity.LemmaBlocks

end
