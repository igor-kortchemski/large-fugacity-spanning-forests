module

public import ForestCorrelations.Matrix.Fold
public import ForestCorrelations.Forest.Insertion
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The pinned Green matrix of a weighted network

This is the matrix part of `eq:pinned` and `eq:variation`.  Edge labels remain
distinct in the weighted Laplacian, and the pinning vector retains the full
vertex index type.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.Pinned

open ForestCorrelations ForestCorrelations.MatrixFold Matrix
open scoped DualNumber

universe u v

variable {V : Type u} {E : Type v}

section Definitions

variable [DecidableEq V] {R : Type*} [CommRing R]

/-- The unit column vector at a vertex. -/
def unitVector (x : V) : V → R := Pi.single x 1

/-- The oriented difference of unit vectors associated with an edge label. -/
def bipole (G : Network V E) (e : E) : V → R :=
  unitVector (G.src e) - unitVector (G.dst e)

/-- The weighted graph Laplacian, with one term for every edge label. -/
def weightedLaplacian [Fintype E] (G : Network V E) (w : E → R) : Matrix V V R :=
  ∑ e, w e • vecMulVec (bipole G e) (bipole G e)

/-- The rank-one matrix of the pin at `o`. -/
def pinMatrix (o : V) : Matrix V V R :=
  vecMulVec (unitVector o) (unitVector o)

/-- The matrix whose inverse is the pinned Green matrix. -/
def pinnedLaplacian [Fintype E] (G : Network V E) (w : E → R) (o : V) : Matrix V V R :=
  weightedLaplacian G w + pinMatrix o

/-- The pinned Green matrix, defined on the full vertex index type. -/
def pinnedGreen [Fintype V] [Fintype E] (G : Network V E) (w : E → R) (o : V) :
    Matrix V V R :=
  (pinnedLaplacian G w o)⁻¹

/-- The rank-one matrix subtracted from the identity in the grounded Laplace
equation.  Its second factor is the all-ones covector, not another pin. -/
def groundingMatrix (o : V) : Matrix V V R :=
  vecMulVec (unitVector o) (fun _ => 1)

end Definitions

section Algebra

variable [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

@[simp] theorem dotProduct_unitVector (p : V → R) (x : V) :
    p ⬝ᵥ unitVector x = p x := by
  simp [unitVector]

@[simp] theorem unitVector_dotProduct (x : V) (p : V → R) :
    unitVector x ⬝ᵥ p = p x := by
  simp [unitVector]

@[simp] theorem dotProduct_bipole (G : Network V E) (e : E) (p : V → R) :
    p ⬝ᵥ bipole G e = p (G.src e) - p (G.dst e) := by
  simp [bipole, dotProduct_sub]

@[simp] theorem bipole_dotProduct (G : Network V E) (e : E) (p : V → R) :
    bipole G e ⬝ᵥ p = p (G.src e) - p (G.dst e) := by
  simp [bipole, sub_dotProduct]

omit [DecidableEq V] in
/-- The quadratic form of a rank-one matrix is the product of its two
covector evaluations. -/
theorem dotProduct_vecMulVec_mulVec (u v p : V → R) :
    p ⬝ᵥ (vecMulVec u v *ᵥ p) = (p ⬝ᵥ u) * (v ⬝ᵥ p) := by
  rw [vecMulVec_mulVec]
  simp only [dotProduct_smul, op_smul_eq_mul]

@[simp] theorem dotProduct_pinMatrix_mulVec (p : V → R) (o : V) :
    p ⬝ᵥ (pinMatrix o *ᵥ p) = p o ^ 2 := by
  rw [pinMatrix, dotProduct_vecMulVec_mulVec, dotProduct_unitVector,
    unitVector_dotProduct, pow_two]

/-- The quadratic-form identity for the weighted graph Laplacian. -/
theorem dotProduct_weightedLaplacian_mulVec [Fintype E]
    (G : Network V E) (w : E → R) (p : V → R) :
    p ⬝ᵥ (weightedLaplacian G w *ᵥ p) =
      ∑ e, w e * (p (G.src e) - p (G.dst e)) ^ 2 := by
  simp [weightedLaplacian, sum_mulVec, dotProduct_sum, smul_mulVec,
    dotProduct_vecMulVec_mulVec, pow_two]

/-- The energy of the pinned matrix in `eq:pinned`. -/
theorem dotProduct_pinnedLaplacian_mulVec [Fintype E]
    (G : Network V E) (w : E → R) (o : V) (p : V → R) :
    p ⬝ᵥ (pinnedLaplacian G w o *ᵥ p) =
      p o ^ 2 + ∑ e, w e * (p (G.src e) - p (G.dst e)) ^ 2 := by
  rw [pinnedLaplacian, add_mulVec, dotProduct_add, dotProduct_pinMatrix_mulVec,
    dotProduct_weightedLaplacian_mulVec]
  ac_rfl

omit [Fintype V] in
@[simp] theorem weightedLaplacian_isSymm [Fintype E]
    (G : Network V E) (w : E → R) : (weightedLaplacian G w).IsSymm := by
  simp [IsSymm, weightedLaplacian, transpose_sum]

omit [Fintype V] in
@[simp] theorem pinMatrix_isSymm (o : V) : (pinMatrix o (R := R)).IsSymm := by
  simp [IsSymm, pinMatrix]

omit [Fintype V] in
@[simp] theorem pinnedLaplacian_isSymm [Fintype E]
    (G : Network V E) (w : E → R) (o : V) : (pinnedLaplacian G w o).IsSymm :=
  (weightedLaplacian_isSymm G w).add (pinMatrix_isSymm o)

@[simp] theorem weightedLaplacian_mulVec_one [Fintype E]
    (G : Network V E) (w : E → R) :
    weightedLaplacian G w *ᵥ (fun _ => 1) = 0 := by
  simp [weightedLaplacian, sum_mulVec, smul_mulVec, vecMulVec_mulVec]

@[simp] theorem pinMatrix_mulVec_one (o : V) :
    pinMatrix o *ᵥ (fun _ => 1) = unitVector o (R := R) := by
  simp [pinMatrix, vecMulVec_mulVec, unitVector]

@[simp] theorem pinnedLaplacian_mulVec_one [Fintype E]
    (G : Network V E) (w : E → R) (o : V) :
    pinnedLaplacian G w o *ᵥ (fun _ => 1) = unitVector o := by
  simp [pinnedLaplacian, add_mulVec]

end Algebra

section Positivity

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- On a positively weighted connected network, zero Laplacian energy forces
all vertex values to agree. -/
theorem eq_of_weightedLaplacian_energy_eq_zero
    (G : Network V E) (w : E → ℝ) (hconn : ∀ x y : V, Conn G Finset.univ x y)
    (hw : ∀ e, 0 < w e) {p : V → ℝ}
    (hp : p ⬝ᵥ (weightedLaplacian G w *ᵥ p) = 0) (x y : V) : p x = p y := by
  rw [dotProduct_weightedLaplacian_mulVec] at hp
  have hdiff (e : E) : p (G.src e) - p (G.dst e) = 0 := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun e _ => mul_nonneg (hw e).le (sq_nonneg (p (G.src e) - p (G.dst e))))).mp hp
      e (Finset.mem_univ e)
    rcases mul_eq_zero.mp he with hew | hesq
    · exact ((ne_of_gt (hw e)) hew).elim
    · exact sq_eq_zero_iff.mp hesq
  have hedge (e : E) : p (G.src e) = p (G.dst e) := sub_eq_zero.mp (hdiff e)
  induction hconn x y with
  | rel x y h =>
      obtain ⟨e, _, hlink⟩ := h
      rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hedge e
      · exact (hedge e).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ hxy hyz => exact hxy.trans hyz

/-- Connectedness and positive edge weights make the matrix in `eq:pinned`
positive definite. -/
theorem pinnedLaplacian_posDef
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    (pinnedLaplacian G w o).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact pinnedLaplacian_isSymm G w o
  · intro p hp
    change 0 < p ⬝ᵥ (pinnedLaplacian G w o *ᵥ p)
    rw [dotProduct_pinnedLaplacian_mulVec]
    by_contra hnot
    have hsum_nonneg : 0 ≤ ∑ e, w e * (p (G.src e) - p (G.dst e)) ^ 2 :=
      Finset.sum_nonneg fun e _ => mul_nonneg (hw e).le (sq_nonneg _)
    have henergy : p o ^ 2 + ∑ e, w e * (p (G.src e) - p (G.dst e)) ^ 2 = 0 :=
      le_antisymm (le_of_not_gt hnot) (add_nonneg (sq_nonneg _) hsum_nonneg)
    have hsum : ∑ e, w e * (p (G.src e) - p (G.dst e)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (p o)]
    have hpo : p o = 0 := by nlinarith [sq_nonneg (p o)]
    have hconst : ∀ x, p x = p o := fun x =>
      eq_of_weightedLaplacian_energy_eq_zero G w hconn hw (p := p) (by
        rw [dotProduct_weightedLaplacian_mulVec, hsum]) x o
    apply hp
    funext x
    rw [hconst x, hpo]
    rfl

/-- The pinned Green matrix is positive definite. -/
theorem pinnedGreen_posDef
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    (pinnedGreen G w o).PosDef :=
  (pinnedLaplacian_posDef G w o hconn hw).inv

/-- Symmetry of the pinned Green matrix. -/
theorem pinnedGreen_isSymm
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    (pinnedGreen G w o).IsSymm := by
  have h := (pinnedGreen_posDef G w o hconn hw).isHermitian
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  exact h

end Positivity

section GreenIdentities

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem pinnedLaplacian_mul_pinnedGreen
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    pinnedLaplacian G w o * pinnedGreen G w o = 1 := by
  exact mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp (pinnedLaplacian_posDef G w o hconn hw).isUnit)

theorem pinnedGreen_mul_pinnedLaplacian
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    pinnedGreen G w o * pinnedLaplacian G w o = 1 := by
  exact nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp (pinnedLaplacian_posDef G w o hconn hw).isUnit)

/-- The pinned Green matrix sends the pin vector to the all-ones vector. -/
theorem pinnedGreen_mulVec_unit
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    pinnedGreen G w o *ᵥ unitVector o = (fun _ => 1) := by
  calc
    pinnedGreen G w o *ᵥ unitVector o =
        pinnedGreen G w o *ᵥ (pinnedLaplacian G w o *ᵥ (fun _ => 1)) := by
      rw [pinnedLaplacian_mulVec_one]
    _ = (pinnedGreen G w o * pinnedLaplacian G w o) *ᵥ (fun _ => 1) :=
      mulVec_mulVec _ _ _
    _ = (fun _ => 1) := by
      rw [pinnedGreen_mul_pinnedLaplacian G w o hconn hw, one_mulVec]

/-- Every row at the pinned vertex is the all-ones covector. -/
theorem pinnedGreen_row
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    pinnedGreen G w o o = (fun _ => 1) := by
  funext x
  have h := congrFun (pinnedGreen_mulVec_unit G w o hconn hw) x
  change (pinnedGreen G w o *ᵥ Pi.single o 1) x = 1 at h
  rw [mulVec_single_one] at h
  change pinnedGreen G w o x o = 1 at h
  have hs := (pinnedGreen_isSymm G w o hconn hw).apply o x
  exact hs.symm.trans h

/-- Multiplication by the pin matrix on the left of the Green matrix gives
`e_o 1ᵀ`. -/
theorem pinMatrix_mul_pinnedGreen
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    pinMatrix o * pinnedGreen G w o = groundingMatrix o (R := ℝ) := by
  rw [pinMatrix, groundingMatrix, vecMulVec_mul]
  congr 1
  simpa only [unitVector, single_one_vecMul, row_apply'] using pinnedGreen_row G w o hconn hw

/-- The matrix identity `LK = I - e_o 1ᵀ`. -/
theorem weightedLaplacian_mul_pinnedGreen
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    weightedLaplacian G w * pinnedGreen G w o = 1 - groundingMatrix o := by
  have h := pinnedLaplacian_mul_pinnedGreen G w o hconn hw
  rw [pinnedLaplacian, add_mul, pinMatrix_mul_pinnedGreen G w o hconn hw] at h
  exact eq_sub_of_add_eq h

/-- The pinned Green matrix solves the grounded Poisson equation for a charge
of sum zero. -/
theorem groundedPoisson_pinnedGreen
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    (ξ : V → ℝ) (hξ : ∑ x, ξ x = 0) :
    weightedLaplacian G w *ᵥ (pinnedGreen G w o *ᵥ ξ) = ξ ∧
      (pinnedGreen G w o *ᵥ ξ) o = 0 := by
  constructor
  · rw [mulVec_mulVec, weightedLaplacian_mul_pinnedGreen G w o hconn hw,
      sub_mulVec, one_mulVec]
    have hground : groundingMatrix o *ᵥ ξ = (0 : V → ℝ) := by
      rw [groundingMatrix, vecMulVec_mulVec]
      have hone : (fun _ : V => (1 : ℝ)) ⬝ᵥ ξ = 0 := by
        simpa [dotProduct] using hξ
      simp [hone]
    rw [hground, sub_zero]
  · change pinnedGreen G w o o ⬝ᵥ ξ = 0
    rw [pinnedGreen_row G w o hconn hw]
    simpa [dotProduct] using hξ

/-- The grounded solution of the zero-sum Poisson equation is unique. -/
theorem groundedPoisson_unique
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    {p q ξ : V → ℝ}
    (hp : weightedLaplacian G w *ᵥ p = ξ) (hpo : p o = 0)
    (hq : weightedLaplacian G w *ᵥ q = ξ) (hqo : q o = 0) : p = q := by
  have hA := pinnedLaplacian_posDef G w o hconn hw
  have hzero : pinnedLaplacian G w o *ᵥ (p - q) = 0 := by
    rw [mulVec_sub, pinnedLaplacian, add_mulVec, add_mulVec, hp, hq]
    have hpin : pinMatrix o *ᵥ p = pinMatrix o *ᵥ q := by
      simp [pinMatrix, vecMulVec_mulVec, hpo, hqo]
    rw [hpin]
    abel
  have hd : p - q = 0 := hA.mulVec_injective (by simpa using hzero)
  exact sub_eq_zero.mp hd

end GreenIdentities

section Variation

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- The first-order inverse variation from `eq:variation`, certified by a
right-inverse multiplication over `DualNumber ℝ`.  The perturbation is the
selected edge with unit coefficient in the nilpotent direction. -/
theorem pinnedGreen_inverseVariation
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) (e : E) :
    let f : ℝ →+* ℝ[ε] := algebraMap ℝ ℝ[ε]
    let A := (pinnedLaplacian G w o).map f
    let K := (pinnedGreen G w o).map f
    let b : V → ℝ[ε] := f ∘ bipole G e (R := ℝ)
    (A + (ε : ℝ[ε]) • vecMulVec b b)⁻¹ = K - (ε : ℝ[ε]) • vecMulVec (K *ᵥ b) (K *ᵥ b) := by
  dsimp only
  let f : ℝ →+* ℝ[ε] := algebraMap ℝ ℝ[ε]
  let A := (pinnedLaplacian G w o).map f
  let K := (pinnedGreen G w o).map f
  let b : V → ℝ[ε] := f ∘ bipole G e (R := ℝ)
  let B := vecMulVec b b
  let D := vecMulVec (K *ᵥ b) (b ᵥ* K)
  have hAK : A * K = 1 := by
    dsimp [A, K, f]
    rw [← Matrix.map_mul, pinnedLaplacian_mul_pinnedGreen G w o hconn hw]
    simp
  have hAD : A * D = B * K := by
    dsimp only [D, B]
    rw [mul_vecMulVec, vecMulVec_mul, mulVec_mulVec, hAK, one_mulVec]
  have hleft (M N : Matrix V V ℝ[ε]) : ((ε : ℝ[ε]) • M) * N = (ε : ℝ[ε]) • (M * N) := by
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  have hright (M N : Matrix V V ℝ[ε]) : M * ((ε : ℝ[ε]) • N) = (ε : ℝ[ε]) • (M * N) := by
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_apply, Finset.mul_sum, mul_comm, mul_left_comm]
  have hquad : ((ε : ℝ[ε]) • B) * ((ε : ℝ[ε]) • D) = 0 := by
    rw [hleft, hright, smul_smul, DualNumber.eps_mul_eps]
    apply Matrix.ext
    intro i j
    simp [Matrix.smul_apply]
  have hcert : (A + (ε : ℝ[ε]) • B) * (K - (ε : ℝ[ε]) • D) = 1 := by
    rw [add_mul, mul_sub, mul_sub, hAK, hright, hleft, hquad, hAD]
    simp
  have hinv := inv_eq_right_inv hcert
  have hsymm : K.IsSymm := (pinnedGreen_isSymm G w o hconn hw).map f
  have hvec : b ᵥ* K = K *ᵥ b := by
    rw [← vecMul_transpose, hsymm.eq]
  have hD : D = vecMulVec (K *ᵥ b) (K *ᵥ b) := by
    dsimp only [D]
    rw [hvec]
  rw [hD] at hinv
  exact hinv

end Variation

end LargeFugacity.Pinned

end
