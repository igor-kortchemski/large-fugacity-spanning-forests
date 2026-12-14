module

public import LargeFugacity.ResponseExtension
public import Mathlib.Algebra.Polynomial.Div

/-!
# Constant coefficients of the exterior-minor polynomials

At zero fugacity the only selected index set is empty. The same calculation
applies over a dual-number ring and determines the initial response.
-/

@[expose] public section
noncomputable section

namespace LargeFugacity.WardConstantTerm

open ForestCorrelations WardOperator WardSlots TrivSqZeroExt
open scoped Classical

universe u v w a b
variable {V : Type u} {E : Type v} {ι : Type w} {A : Type a} {B : Type b}
variable [Fintype V] [Fintype E] [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing B]

/-- Exterior-minor sums commute with any homomorphism of coefficient rings. -/
theorem map_numerator (f : A →+* B) (G : Network V E) (w : E → A) (z : A)
    (D : Finset (V ⊕ E)) (K : Matrix V V A) (R : ι → V) :
    f (numerator G w z D K R) = numerator G (f ∘ w) (f z) D (K.map f) R := by
  have hc (j : V ⊕ E) : f (indexCoefficient w j) = indexCoefficient (f ∘ w) j := by
    cases j <;> simp [indexCoefficient]
  unfold numerator
  simp only [map_sum, map_mul, map_pow, map_prod, hc, RingHom.map_det]
  rfl

/-- The value at zero is the external principal minor. -/
theorem numerator_zero (G : Network V E) (w : E → A) (D : Finset (V ⊕ E))
    (K : Matrix V V A) (R : ι → V) :
    numerator G w 0 D K R = (K.submatrix R R).det := by
  unfold numerator
  rw [Finset.sum_eq_single ∅]
  · simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_mul]
    let : IsEmpty (SelectedSlot (∅ : Finset (V ⊕ E))) :=
      ⟨fun q => Finset.notMem_empty _ q.2⟩
    symm
    apply det_submatrix_comp_equiv K (Equiv.emptySum _ _) R
    funext x
    cases x with
    | inl x => exact isEmptyElim x
    | inr x => rfl
  · intro J _ hJ
    have hc : J.card ≠ 0 := fun h => hJ (Finset.card_eq_zero.mp h)
    rw [zero_pow hc, zero_mul, zero_mul]
  · simp

/-- With no external slots the normalizer is one at zero. -/
theorem constant_zero (G : Network V E) (w : E → A) (D : Finset (V ⊕ E))
    (K : Matrix V V A) : constant G w 0 D K = 1 := by
  rw [constant, numerator_zero, Matrix.det_isEmpty]

/-- Evaluation at zero extends componentwise to polynomial dual numbers. -/
def dualEvalZero : DualNumber (Polynomial A) →+* DualNumber A where
  toFun p := ⟨p.fst.eval 0, p.snd.eval 0⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext <;> simp only [fst_add, snd_add, fst_mk, snd_mk, Polynomial.eval_add] <;> rfl
  map_mul' x y := by
    ext <;> simp only [fst_mul, snd_mul, fst_mk, snd_mk, Polynomial.eval_add,
      Polynomial.eval_mul, smul_eq_mul, op_smul_eq_mul] <;> rfl

/-- Setting the polynomial variable to zero keeps the full dual external
minor, including its first weight variation. -/
theorem dualEvalZero_numerator (G : Network V E) (w : E → DualNumber (Polynomial A))
    (D : Finset (V ⊕ E)) (K : Matrix V V (DualNumber (Polynomial A))) (R : ι → V) :
    dualEvalZero (numerator G w (inl Polynomial.X) D K R) =
      ((K.map dualEvalZero).submatrix R R).det := by
  rw [map_numerator]
  have hz : dualEvalZero (inl Polynomial.X : DualNumber (Polynomial A)) = 0 := by
    ext
    · change (Polynomial.X : Polynomial A).eval 0 = 0
      exact Polynomial.eval_X
    · change (0 : Polynomial A).eval 0 = 0
      exact Polynomial.eval_zero
  rw [hz, numerator_zero]

/-- The normalizing polynomial is one to zeroth order, in both coordinates. -/
theorem dualEvalZero_constant (G : Network V E) (w : E → DualNumber (Polynomial A))
    (D : Finset (V ⊕ E)) (K : Matrix V V (DualNumber (Polynomial A))) :
    dualEvalZero (constant G w (inl Polynomial.X) D K) = 1 := by
  rw [constant, dualEvalZero_numerator, Matrix.det_isEmpty]

/-- The first coordinate of the normalizing polynomial is one modulo (X). -/
theorem X_dvd_constant_fst_sub_one (G : Network V E) (w : E → DualNumber (Polynomial A))
    (D : Finset (V ⊕ E)) (K : Matrix V V (DualNumber (Polynomial A))) :
    Polynomial.X ∣ (constant G w (inl Polynomial.X) D K).fst - 1 := by
  have h := congrArg fst (dualEvalZero_constant G w D K)
  change ((constant G w (inl Polynomial.X) D K).fst).eval 0 = 1 at h
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_sub, Polynomial.eval_one, h, sub_self]

/-- The first coordinate of the numerator has the exterior minor as its
constant coefficient. -/
theorem X_dvd_numerator_fst_sub_minor (G : Network V E)
    (w : E → DualNumber (Polynomial A)) (D : Finset (V ⊕ E))
    (K : Matrix V V (DualNumber (Polynomial A))) (R : ι → V) :
    Polynomial.X ∣ (numerator G w (inl Polynomial.X) D K R).fst -
      Polynomial.C (((K.map dualEvalZero).submatrix R R).det).fst := by
  have h := congrArg fst (dualEvalZero_numerator G w D K R)
  change ((numerator G w (inl Polynomial.X) D K R).fst).eval 0 = _ at h
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_sub, Polynomial.eval_C, h, sub_self]

/-- The leading response at rank zero is the variation of the exterior minor. -/
theorem coeff_zero_response (G : Network V E) (w : E → DualNumber (Polynomial A))
    (D : Finset (V ⊕ E)) (K : Matrix V V (DualNumber (Polynomial A))) (R : ι → V) :
    (ResponseExtension.response G w Polynomial.X D K R).coeff 0 =
      (((K.map dualEvalZero).submatrix R R).det).snd := by
  have hM₀ := congrArg fst (dualEvalZero_constant G w D K)
  have hM₁ := congrArg snd (dualEvalZero_constant G w D K)
  have hN₁ := congrArg snd (dualEvalZero_numerator G w D K R)
  change ((constant G w (inl Polynomial.X) D K).fst).eval 0 = 1 at hM₀
  change ((constant G w (inl Polynomial.X) D K).snd).eval 0 = 0 at hM₁
  change ((numerator G w (inl Polynomial.X) D K R).snd).eval 0 = _ at hN₁
  rw [Polynomial.coeff_zero_eq_eval_zero, ResponseExtension.response, wr,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, hM₀, hM₁, hN₁]
  simp only [one_mul, zero_mul, sub_zero]

/-- Base grade of the polynomial response induction. -/
theorem X_dvd_response_sub_minor_variation (G : Network V E)
    (w : E → DualNumber (Polynomial A)) (D : Finset (V ⊕ E))
    (K : Matrix V V (DualNumber (Polynomial A))) (R : ι → V) :
    Polynomial.X ∣ ResponseExtension.response G w Polynomial.X D K R -
      Polynomial.C (((K.map dualEvalZero).submatrix R R).det).snd := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
    coeff_zero_response, sub_self]

end LargeFugacity.WardConstantTerm
