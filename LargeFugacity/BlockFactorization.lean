module

public import LargeFugacity.BlockEquivalence
public import LargeFugacity.ForestFactor

/-!
# Independence and restriction to a common block

Every circuit lies on one side of the split into a block and its complement.
The finite forest sums therefore factor over this split.
-/

@[expose] public section
noncomputable section

namespace LargeFugacity.BlockFactorization

open ForestCorrelations Blocks BlockEquivalence
open scoped Classical

variable {V E : Type} [Fintype E] (G : Network V E)

/-- The labels of the block of `e`, including a bridge's singleton block. -/
def blockEdges (e : E) : Finset E := Finset.univ.filter (SameBlock G e)

@[simp] theorem mem_blockEdges {e f : E} : f ∈ blockEdges G e ↔ SameBlock G e f := by
  simp [blockEdges]

theorem block_circuitsSeparated (e : E) :
    ForestFactor.CircuitsSeparated G (blockEdges G e) (Finset.univ \ blockEdges G e) := by
  intro S hS _
  by_cases h : ∃ f ∈ S, f ∈ blockEdges G e
  · obtain ⟨f, hf, hfB⟩ := h
    obtain ⟨c, hc⟩ := (Circuit.circuit_iff_simpleCycle G).mp hS
    left
    intro g hg
    have hfg : SameBlock G f g := Or.inr ⟨S, c, hc.symm ▸ hf, hc.symm ▸ hg⟩
    exact (mem_blockEdges G).mpr (sameBlock_trans ((mem_blockEdges G).mp hfB) hfg)
  · right
    intro f hf
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hfB => h ⟨f, hf, hfB⟩⟩

theorem block_disjoint_complement (e : E) :
    Disjoint (blockEdges G e) (Finset.univ \ blockEdges G e) :=
  Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi

theorem block_union_complement (e : E) :
    blockEdges G e ∪ (Finset.univ \ blockEdges G e) = Finset.univ := by
  ext i
  simp

/-- Independent inclusion events for two distinct labels on no common cycle. -/
theorem cov_eq_zero_of_not_commonCycle (w : E → ℝ) (hw : ∀ i, 0 ≤ w i)
    {e f : E} (hef : e ≠ f) (hn : ¬ CommonCycle G e f) : cov G w e f = 0 := by
  apply ForestFactor.cov_eq_zero_of_separated G (block_disjoint_complement G e)
    (block_circuitsSeparated G e) (block_union_complement G e) w hw
  · exact (mem_blockEdges G).mpr (sameBlock_refl G e)
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      hn (commonCycle_of_sameBlock hef ((mem_blockEdges G).mp h))⟩

/-- The all-positive-fugacities assertion in Theorem 1.1. -/
theorem offCycle : OffCycle := by
  intro V E _ _ G w hw e f hef hn t ht
  exact cov_eq_zero_of_not_commonCycle G (fun i => t * w i)
    (fun i => (mul_pos ht (hw i)).le) hef hn

/-- For two labels in one block, the covariance is unchanged on deleting
all other labels. The subgraph law is represented by restricting available
labels; isolated vertices have no effect on forest masses. -/
theorem cov_eq_blockCov (w : E → ℝ) (hw : ∀ i, 0 ≤ w i)
    {e f : E} (h : SameBlock G e f) :
    cov G w e f = ForestFactor.covOn G w (blockEdges G e) e f :=
  ForestFactor.cov_eq_covOn G (block_disjoint_complement G e)
    (block_circuitsSeparated G e) (block_union_complement G e) w hw
    ((mem_blockEdges G).mpr (sameBlock_refl G e)) ((mem_blockEdges G).mpr h)

end LargeFugacity.BlockFactorization
