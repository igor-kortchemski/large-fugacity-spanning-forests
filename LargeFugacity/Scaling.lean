module

public import ForestCorrelations.Matrix.PolyStability
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rescaling the forest operator for the Green minor expansion

At nonzero component weight `z`, translating the offset and rescaling the
edge weights makes the initial polynomial the determinant. Each edge then
contributes a Laplacian translation and a mixed difference with factor
`z * w e`, as needed for the edge indices of §3.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity

open ForestCorrelations ForestCorrelations.MatrixFold
open scoped Classical

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
variable (G : Network V E) (w : E → ℝ) (z : ℝ)

/-- Scaled partition determinant summed over forests using labels from `L`. -/
def scaledForest (L : Finset E) (A : Matrix V V ℝ) : ℝ :=
  z ^ Fintype.card V * forestPolynomial G L (fun e => w e / z) (z⁻¹ • A - 1)

/-- The starting point of the operator expansion. -/
theorem scaledForest_empty (hz : z ≠ 0) (A : Matrix V V ℝ) :
    scaledForest G w z ∅ A = A.det := by
  rw [scaledForest, forestPolynomial_empty, show 1 + (z⁻¹ • A - 1) = z⁻¹ • A by abel,
    Matrix.det_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]

/-- Pulling the two diagonal increments through the scaling contributes two factors of `z⁻¹`. -/
theorem scaledForest_mixed (L : Finset E) (x y : V) (A : Matrix V V ℝ) :
    mixedDiagonalDifference x y (scaledForest G w z L) A =
      z ^ Fintype.card V * z⁻¹ ^ 2 *
        mixedDiagonalDifference x y (forestPolynomial G L (fun e => w e / z)) (z⁻¹ • A - 1) := by
  have shift (B C : Matrix V V ℝ) : z⁻¹ • (B + C) - 1 = z⁻¹ • B - 1 + z⁻¹ • C := by
    rw [smul_add]
    abel
  simp only [mixedDiagonalDifference, diagonalDirection, scaledForest, shift,
    Matrix.single_eq_single_vecMulVec_single]
  rw [forestPolynomial_biaffine_rankOne, forestPolynomial_affine_rankOne,
    forestPolynomial_affine_rankOne]
  ring

/-- Inserting a fresh label translates by its weighted Laplacian and corrects
the value by the mixed diagonal difference at the translated matrix. -/
theorem scaledForest_insert (hz : z ≠ 0) (L : Finset E) (e : E) (he : e ∉ L)
    (A : Matrix V V ℝ) :
    let B := A + w e • MatrixFold.edgeLaplacian (G.src e) (G.dst e)
    scaledForest G w z (insert e L) A =
      scaledForest G w z L B - z * w e *
        mixedDiagonalDifference (G.src e) (G.dst e) (scaledForest G w z L) B := by
  dsimp only
  rw [scaledForest_mixed, scaledForest, scaledForest, forestPolynomial_insert_operator G _ L e he]
  have shift (C : Matrix V V ℝ) :
      z⁻¹ • (A + w e • C) - 1 = z⁻¹ • A - 1 + (w e / z) • C := by
    rw [smul_add, smul_smul, div_eq_mul_inv, mul_comm z⁻¹]
    abel
  rw [shift]
  unfold MatrixFold.graphOperator edgeOperator matrixTranslate
  field_simp

end LargeFugacity

end
