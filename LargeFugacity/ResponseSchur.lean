module

public import ForestCorrelations.Pilots
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Schur-complement calculations for the exterior response

These are the standalone determinant identities used in equations `eq:oldroot`
and `eq:beforegreen` of Proposition 4.2. Only the exterior block is required
to be invertible; the old principal block may be singular.
-/

@[expose] public section

namespace LargeFugacity.ResponseSchur

open Matrix

universe u v w

/-- Subtracting a scaled rank-one matrix gives an affine determinant
interpolation, with no invertibility assumption on the base matrix. -/
theorem det_sub_rank_one_affine {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (P : Matrix ι ι R) (u v : ι → R) (ρ : R) :
    (P - ρ • vecMulVec u v).det =
      P.det + ρ * ((P - vecMulVec u v).det - P.det) := by
  have hsub : P - ρ • vecMulVec u v = P + ρ • vecMulVec u (-v) := by
    ext i j
    simp [vecMulVec_apply, sub_eq_add_neg]
  have hunit : P - vecMulVec u v = P + vecMulVec u (-v) := by
    ext i j
    simp [vecMulVec_apply, sub_eq_add_neg]
  rw [hsub, ForestCorrelations.det_rank_one_affine, ← hunit]

/-- The Schur complement of rank-one cross blocks is itself a scaled rank-one
matrix. Its scale is `cᵀ C⁻¹ c`. -/
theorem vecMulVec_schurComplement {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R]
    (C : Matrix n n R) [Invertible C] (u v : m → R) (c : n → R) :
    vecMulVec u c * ⅟C * vecMulVec c v =
      (c ⬝ᵥ ⅟C *ᵥ c) • vecMulVec u v := by
  calc
    vecMulVec u c * ⅟C * vecMulVec c v =
        vecMulVec u ((c ⬝ᵥ ⅟C *ᵥ c) • v) := by
      rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
        Matrix.vecMul_vecMulVec]
    _ = (c ⬝ᵥ ⅟C *ᵥ c) • vecMulVec u v := by
      ext i j
      simp [vecMulVec_apply]
      ring

/-- Determinant of a block matrix with rank-one cross blocks, expanded as an
affine function of `ρ = cᵀ C⁻¹ c`. The matrix `P` is arbitrary. -/
theorem det_fromBlocks₂₂_vecMulVec {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R]
    (P : Matrix m m R) (C : Matrix n n R) [Invertible C]
    (u v : m → R) (c : n → R) :
    (fromBlocks P (vecMulVec u c) (vecMulVec c v) C).det =
      C.det * (P.det + (c ⬝ᵥ ⅟C *ᵥ c) *
        ((P - vecMulVec u v).det - P.det)) := by
  rw [Matrix.det_fromBlocks₂₂, vecMulVec_schurComplement, det_sub_rank_one_affine]

/-- The constant-cross-block version of `det_fromBlocks₂₂_vecMulVec`.
This is the interpolation in `ρ` entering equation `eq:oldroot`. -/
theorem det_fromBlocks₂₂_one_vecMulVec {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R]
    (P : Matrix m m R) (C : Matrix n n R) [Invertible C] (c : n → R) :
    (fromBlocks P (vecMulVec (fun _ : m => (1 : R)) c)
      (vecMulVec c (fun _ : m => (1 : R))) C).det =
      C.det * (P.det + (c ⬝ᵥ ⅟C *ᵥ c) *
        ((P - vecMulVec (fun _ : m => (1 : R)) (fun _ : m => (1 : R))).det -
          P.det)) := by
  exact det_fromBlocks₂₂_vecMulVec P C (fun _ => 1) (fun _ => 1) c

/-- For a symmetric two-by-two matrix, a variation by `-p pᵀ` changes its
determinant by `-qᵀ H q`, where `q = (p₁, -p₀)`. -/
theorem det_two_sub_vecMulVec {R : Type*} [CommRing R]
    (H : Matrix (Fin 2) (Fin 2) R) (hH : H 0 1 = H 1 0) (p : Fin 2 → R) :
    (H - vecMulVec p p).det =
      H.det - ![p 1, -p 0] ⬝ᵥ H *ᵥ ![p 1, -p 0] := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, vecMulVec_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hH]
  ring

/-- The Schur complement of a symmetric block matrix is symmetric. -/
theorem schurComplement_isSymm {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R]
    (P : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R) [Invertible C]
    (hP : P.IsSymm) (hC : C.IsSymm) :
    (P - B * ⅟C * Bᵀ).IsSymm := by
  have hCi : (⅟C).IsSymm := by
    change (⅟C)ᵀ = ⅟C
    simpa only [hC.eq] using (Matrix.transpose_invOf (A := C))
  apply hP.sub
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hCi.eq, Matrix.mul_assoc]

/-- Exact two-by-two edge variation. Only `P` varies, by `-p pᵀ`; the
correction is the square of `q = (p₁, -p₀)` for the Schur correction. -/
theorem det_fromBlocks₂₂_two_two_variation_aux {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R]
    (P : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) n R)
    (C : Matrix n n R) [Invertible C] (p : Fin 2 → R)
    (hP : P 0 1 = P 1 0)
    (hS : (P - B * ⅟C * Bᵀ) 0 1 = (P - B * ⅟C * Bᵀ) 1 0) :
    (fromBlocks (P - vecMulVec p p) B Bᵀ C).det -
        (fromBlocks P B Bᵀ C).det -
        C.det * ((P - vecMulVec p p).det - P.det) =
      C.det * ((Bᵀ *ᵥ ![p 1, -p 0]) ⬝ᵥ
        ⅟C *ᵥ (Bᵀ *ᵥ ![p 1, -p 0])) := by
  have hcomm : P - vecMulVec p p - B * ⅟C * Bᵀ =
      P - B * ⅟C * Bᵀ - vecMulVec p p := by
    abel
  have hquad : ![p 1, -p 0] ⬝ᵥ (B * ⅟C * Bᵀ) *ᵥ ![p 1, -p 0] =
      (Bᵀ *ᵥ ![p 1, -p 0]) ⬝ᵥ ⅟C *ᵥ (Bᵀ *ᵥ ![p 1, -p 0]) := by
    calc
      ![p 1, -p 0] ⬝ᵥ (B * ⅟C * Bᵀ) *ᵥ ![p 1, -p 0] =
          ![p 1, -p 0] ᵥ* B ⬝ᵥ
            (⅟C *ᵥ (Bᵀ *ᵥ ![p 1, -p 0])) := by
        rw [show (B * ⅟C * Bᵀ) *ᵥ ![p 1, -p 0] =
          B *ᵥ (⅟C *ᵥ (Bᵀ *ᵥ ![p 1, -p 0])) by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc], Matrix.dotProduct_mulVec]
      _ = (Bᵀ *ᵥ ![p 1, -p 0]) ⬝ᵥ
          ⅟C *ᵥ (Bᵀ *ᵥ ![p 1, -p 0]) := by
        rw [← Matrix.mulVec_transpose]
  rw [Matrix.det_fromBlocks₂₂, Matrix.det_fromBlocks₂₂, hcomm,
    det_two_sub_vecMulVec _ hS, det_two_sub_vecMulVec _ hP, ← hquad]
  simp only [Matrix.sub_mulVec, dotProduct_sub]
  ring

/-- Symmetric form of the exact two-by-two edge variation used in the proof of
equation `eq:beforegreen`. No disjointness assumption is needed. -/
theorem det_fromBlocks₂₂_two_two_variation {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R]
    (P : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) n R)
    (C : Matrix n n R) [Invertible C] (p : Fin 2 → R)
    (hP : P.IsSymm) (hC : C.IsSymm) :
    (fromBlocks (P - vecMulVec p p) B Bᵀ C).det -
        (fromBlocks P B Bᵀ C).det -
        C.det * ((P - vecMulVec p p).det - P.det) =
      C.det * ((Bᵀ *ᵥ ![p 1, -p 0]) ⬝ᵥ
        ⅟C *ᵥ (Bᵀ *ᵥ ![p 1, -p 0])) := by
  exact det_fromBlocks₂₂_two_two_variation_aux P B C p
    (hP.apply 0 1).symm ((schurComplement_isSymm P B C hP hC).apply 0 1).symm

end LargeFugacity.ResponseSchur
