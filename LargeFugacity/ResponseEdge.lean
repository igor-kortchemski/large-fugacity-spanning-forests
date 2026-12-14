module

public import LargeFugacity.ResponseSchur
public import LargeFugacity.Pinned
public import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Local exterior corrections in `eq:beforegreen`

The slot matrix is evaluated on two copies of the vertices.  Thus repeated
vertices are allowed throughout.  Derivatives are represented by the second
coordinate of a dual-number determinant.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false in
section

namespace LargeFugacity.ResponseEdge

open scoped Matrix DualNumber

universe u v

variable {V : Type u} {A : Type v}

/-- The state-dependent charge on an edge, `p(y)e_x - p(x)e_y`. -/
def edgePotential [CommRing A] [DecidableEq V] (p : V → A) (x y : V) : V → A :=
  p y • Pinned.unitVector x - p x • Pinned.unitVector y

/-- Join new slots to the exterior slots without removing repetitions. -/
def joinSlots {ι κ : Type*} (X : ι → V) (R : κ → V) : ι ⊕ κ → V :=
  Sum.elim X R

/-- The coefficient-one determinant subtraction on a collection of slots. -/
def slotVariation [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix V V A) (p : V → A) (S : ι → V) : A :=
  (K.submatrix S S - Matrix.vecMulVec (p ∘ S) (p ∘ S)).det -
    (K.submatrix S S).det

/-- The actual dual-number perturbation `K - ε p pᵀ`. -/
def potentialVariation [CommRing A] (K : Matrix V V A) (p : V → A) :
    Matrix V V (DualNumber A) :=
  K.map (algebraMap A (DualNumber A)) - (ε : DualNumber A) •
    Matrix.vecMulVec ((algebraMap A (DualNumber A)) ∘ p)
      ((algebraMap A (DualNumber A)) ∘ p)

/-- Restriction commutes with the dual-number potential perturbation. -/
theorem submatrix_potentialVariation [CommRing A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix V V A) (p : V → A) (S : ι → V) :
    (potentialVariation K p).submatrix S S =
      (K.submatrix S S).map (algebraMap A (DualNumber A)) -
        (ε : DualNumber A) • Matrix.vecMulVec
          ((algebraMap A (DualNumber A)) ∘ p ∘ S)
          ((algebraMap A (DualNumber A)) ∘ p ∘ S) := by
  apply Matrix.ext
  intro i j
  simp [potentialVariation, Matrix.vecMulVec_apply]

/-- The first dual coordinate is the unperturbed determinant. -/
theorem det_potentialVariation_fst [CommRing A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix V V A) (p : V → A) (S : ι → V) :
    ((potentialVariation K p).submatrix S S).det.fst = (K.submatrix S S).det := by
  change (TrivSqZeroExt.fstHom A A A)
    ((potentialVariation K p).submatrix S S).det = (K.submatrix S S).det
  rw [(TrivSqZeroExt.fstHom A A A).map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp [potentialVariation, TrivSqZeroExt.algebraMap_eq_inl]

/-- The second dual coordinate is exactly the determinant subtraction. -/
theorem det_potentialVariation_snd [CommRing A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix V V A) (p : V → A) (S : ι → V) :
    ((potentialVariation K p).submatrix S S).det.snd = slotVariation K p S := by
  rw [submatrix_potentialVariation,
    ResponseSchur.det_sub_rank_one_affine]
  have hvar :
      (K.submatrix S S).map (algebraMap A (DualNumber A)) -
          Matrix.vecMulVec ((algebraMap A (DualNumber A)) ∘ p ∘ S)
            ((algebraMap A (DualNumber A)) ∘ p ∘ S) =
        (K.submatrix S S - Matrix.vecMulVec (p ∘ S) (p ∘ S)).map
          (algebraMap A (DualNumber A)) := by
    apply Matrix.ext
    intro i j
    simp [Matrix.vecMulVec_apply]
  rw [hvar]
  have hbase :
      ((K.submatrix S S).map (algebraMap A (DualNumber A))).det =
        algebraMap A (DualNumber A) ((K.submatrix S S).det) :=
    (RingHom.map_det (algebraMap A (DualNumber A)) (K.submatrix S S)).symm
  have hvarDet :
      ((K.submatrix S S - Matrix.vecMulVec (p ∘ S) (p ∘ S)).map
        (algebraMap A (DualNumber A))).det =
          algebraMap A (DualNumber A)
            ((K.submatrix S S - Matrix.vecMulVec (p ∘ S) (p ∘ S)).det) :=
    (RingHom.map_det (algebraMap A (DualNumber A))
      (K.submatrix S S - Matrix.vecMulVec (p ∘ S) (p ∘ S))).symm
  rw [hbase, hvarDet]
  simp [slotVariation, TrivSqZeroExt.algebraMap_eq_inl]

/-- A slot matrix after joining is the corresponding block matrix. -/
theorem submatrix_joinSlots [CommRing A]
    {ι κ : Type*} (K : Matrix V V A) (X : ι → V) (R : κ → V) :
    K.submatrix (joinSlots X R) (joinSlots X R) =
      Matrix.fromBlocks (K.submatrix X X) (K.submatrix X R)
        (K.submatrix R X) (K.submatrix R R) := by
  ext (i | i) (j | j) <;> rfl

/-- The general determinant-subtraction variation, with no overlap or
injectivity assumptions on either slot map. -/
theorem slotVariation_join_edge [CommRing A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix V V A) (X : Fin 2 → V) (R : ι → V)
    [Invertible (K.submatrix R R)] (p : V → A)
    (hK : K.IsSymm) (hpR : ∀ r, p (R r) = 0) :
    slotVariation K p (joinSlots X R) -
        (K.submatrix R R).det * slotVariation K p X =
      (K.submatrix R R).det *
        (((K.submatrix X R)ᵀ *ᵥ ![p (X 1), -p (X 0)]) ⬝ᵥ
          ⅟(K.submatrix R R) *ᵥ
            ((K.submatrix X R)ᵀ *ᵥ ![p (X 1), -p (X 0)])) := by
  rw [slotVariation, slotVariation, submatrix_joinSlots]
  have hSymm : (K.submatrix R X) = (K.submatrix X R)ᵀ := by
    calc
      K.submatrix R X = Kᵀ.submatrix R X := by rw [hK.eq]
      _ = (K.submatrix X R)ᵀ := Matrix.transpose_submatrix K X R
  have hblocks :
      Matrix.fromBlocks (K.submatrix X X) (K.submatrix X R)
          (K.submatrix R X) (K.submatrix R R) -
          Matrix.vecMulVec (p ∘ joinSlots X R) (p ∘ joinSlots X R) =
        Matrix.fromBlocks
          (K.submatrix X X - Matrix.vecMulVec (p ∘ X) (p ∘ X))
          (K.submatrix X R) (K.submatrix X R)ᵀ (K.submatrix R R) := by
    rw [← hSymm]
    ext (i | i) (j | j) <;>
      simp [Matrix.vecMulVec_apply, joinSlots, hpR]
  rw [hblocks, hSymm]
  simpa only [Function.comp_apply] using
    ResponseSchur.det_fromBlocks₂₂_two_two_variation
      (K.submatrix X X) (K.submatrix X R) (K.submatrix R R)
      (p ∘ X) (hK.submatrix X) (hK.submatrix R)


/-- The exterior edge correction, written as the second coordinate of the
actual dual-number determinant subtraction. -/
theorem dual_edgeCorrection [CommRing A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix V V A) (X : Fin 2 → V) (R : ι → V)
    [Invertible (K.submatrix R R)] (p : V → A)
    (hK : K.IsSymm) (hpR : ∀ r, p (R r) = 0) :
    (((potentialVariation K p).submatrix (joinSlots X R) (joinSlots X R)).det -
        algebraMap A (DualNumber A)
          (K.submatrix (joinSlots X R) (joinSlots X R)).det -
        algebraMap A (DualNumber A) (K.submatrix R R).det *
          (((potentialVariation K p).submatrix X X).det -
            algebraMap A (DualNumber A) (K.submatrix X X).det)).snd =
      (K.submatrix R R).det *
        (((K.submatrix X R)ᵀ *ᵥ ![p (X 1), -p (X 0)]) ⬝ᵥ
          ⅟(K.submatrix R R) *ᵥ
            ((K.submatrix X R)ᵀ *ᵥ ![p (X 1), -p (X 0)])) := by
  simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_sub,
    det_potentialVariation_fst, sub_self, sub_zero,
    det_potentialVariation_snd]
  simpa [smul_eq_mul] using slotVariation_join_edge K X R p hK hpR

/-- A vertex slot has zero exterior correction. -/
theorem slotVariation_join_vertex [CommRing A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix V V A) (x : V) (R : ι → V)
    [Invertible (K.submatrix R R)] (p : V → A)
    (hK : K.IsSymm) (hpR : ∀ r, p (R r) = 0) :
    slotVariation K p (joinSlots (fun _ : Unit => x) R) -
        (K.submatrix R R).det * slotVariation K p (fun _ : Unit => x) = 0 := by
  rw [slotVariation, slotVariation, submatrix_joinSlots]
  have hSymm : (K.submatrix R (fun _ : Unit => x)) =
      (K.submatrix (fun _ : Unit => x) R)ᵀ := by
    calc
      K.submatrix R (fun _ : Unit => x) = Kᵀ.submatrix R (fun _ : Unit => x) := by
        rw [hK.eq]
      _ = (K.submatrix (fun _ : Unit => x) R)ᵀ :=
        Matrix.transpose_submatrix K (fun _ : Unit => x) R
  have hblocks :
      Matrix.fromBlocks (K.submatrix (fun _ : Unit => x) (fun _ : Unit => x))
          (K.submatrix (fun _ : Unit => x) R)
          (K.submatrix R (fun _ : Unit => x)) (K.submatrix R R) -
          Matrix.vecMulVec (p ∘ joinSlots (fun _ : Unit => x) R)
            (p ∘ joinSlots (fun _ : Unit => x) R) =
        Matrix.fromBlocks
          (K.submatrix (fun _ : Unit => x) (fun _ : Unit => x) -
            Matrix.vecMulVec (p ∘ (fun _ : Unit => x)) (p ∘ (fun _ : Unit => x)))
          (K.submatrix (fun _ : Unit => x) R)
          (K.submatrix (fun _ : Unit => x) R)ᵀ (K.submatrix R R) := by
    rw [← hSymm]
    ext (i | i) (j | j) <;>
      simp [Matrix.vecMulVec_apply, joinSlots, hpR]
  rw [hblocks, hSymm, Matrix.det_fromBlocks₂₂, Matrix.det_fromBlocks₂₂]
  simp only [Matrix.det_unique, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Function.comp_apply]
  ring

/-- Dual-number form of the zero correction for a vertex slot. -/
theorem dual_vertexCorrection [CommRing A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix V V A) (x : V) (R : ι → V)
    [Invertible (K.submatrix R R)] (p : V → A)
    (hK : K.IsSymm) (hpR : ∀ r, p (R r) = 0) :
    (((potentialVariation K p).submatrix
          (joinSlots (fun _ : Unit => x) R) (joinSlots (fun _ : Unit => x) R)).det -
        algebraMap A (DualNumber A)
          (K.submatrix (joinSlots (fun _ : Unit => x) R)
            (joinSlots (fun _ : Unit => x) R)).det -
        algebraMap A (DualNumber A) (K.submatrix R R).det *
          (((potentialVariation K p).submatrix
            (fun _ : Unit => x) (fun _ : Unit => x)).det -
            algebraMap A (DualNumber A)
              (K.submatrix (fun _ : Unit => x) (fun _ : Unit => x)).det)).snd = 0 := by
  simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_sub,
    det_potentialVariation_fst, sub_self, sub_zero,
    det_potentialVariation_snd]
  simpa [smul_eq_mul] using slotVariation_join_vertex K x R p hK hpR

/-- Applying `K` to the edge charge gives the two endpoint columns. -/
theorem mulVec_edgePotential [CommRing A] [Fintype V] [DecidableEq V]
    (K : Matrix V V A) (p : V → A) (x y : V) :
    K *ᵥ edgePotential p x y = fun r => p y * K r x - p x * K r y := by
  funext r
  simp [edgePotential, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Pinned.unitVector]

/-- The vector in the Schur correction is precisely `(Kν)_R`. -/
theorem transpose_edgeSlots_mulVec [CommRing A] [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix V V A) (R : ι → V) (p : V → A) (x y : V)
    (hK : K.IsSymm) :
    (K.submatrix ![x, y] R)ᵀ *ᵥ ![p y, -p x] =
      (K *ᵥ edgePotential p x y) ∘ R := by
  rw [mulVec_edgePotential]
  funext r
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Function.comp_apply]
  rw [← hK.apply x (R r), ← hK.apply y (R r)]
  ring

/-- The exterior edge correction as `det(C)` times the Schur quadratic form
of `(Kν)_R`. No disjointness between `{x,y}` and `R` is assumed. -/
theorem slotVariation_join_edge_eq_green [CommRing A] [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix V V A) (R : ι → V)
    [Invertible (K.submatrix R R)] (p : V → A) (x y : V)
    (hK : K.IsSymm) (hpR : ∀ r, p (R r) = 0) :
    slotVariation K p (joinSlots ![x, y] R) -
        (K.submatrix R R).det * slotVariation K p ![x, y] =
      (K.submatrix R R).det *
        (((K *ᵥ edgePotential p x y) ∘ R) ⬝ᵥ
          ⅟(K.submatrix R R) *ᵥ ((K *ᵥ edgePotential p x y) ∘ R)) := by
  rw [slotVariation_join_edge K ![x, y] R p hK hpR]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [transpose_edgeSlots_mulVec K R p x y hK]

/-- The dual-number exterior edge correction in terms of `(Kν)_R`. -/
theorem dual_edgeCorrection_eq_green [CommRing A] [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix V V A) (R : ι → V)
    [Invertible (K.submatrix R R)] (p : V → A) (x y : V)
    (hK : K.IsSymm) (hpR : ∀ r, p (R r) = 0) :
    (((potentialVariation K p).submatrix (joinSlots ![x, y] R)
          (joinSlots ![x, y] R)).det -
        algebraMap A (DualNumber A)
          (K.submatrix (joinSlots ![x, y] R) (joinSlots ![x, y] R)).det -
        algebraMap A (DualNumber A) (K.submatrix R R).det *
          (((potentialVariation K p).submatrix ![x, y] ![x, y]).det -
            algebraMap A (DualNumber A) (K.submatrix ![x, y] ![x, y]).det)).snd =
      (K.submatrix R R).det *
        (((K *ᵥ edgePotential p x y) ∘ R) ⬝ᵥ
          ⅟(K.submatrix R R) *ᵥ ((K *ᵥ edgePotential p x y) ∘ R)) := by
  simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_sub,
    det_potentialVariation_fst, sub_self, sub_zero,
    det_potentialVariation_snd]
  simpa [smul_eq_mul] using slotVariation_join_edge_eq_green K R p x y hK hpR

end LargeFugacity.ResponseEdge

end

end
