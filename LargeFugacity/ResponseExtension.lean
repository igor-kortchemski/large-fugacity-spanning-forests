module

public import LargeFugacity.Response
public import LargeFugacity.WardSlots
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Div

/-!
# Insertions in the exterior-minor response

The two coordinates of a dual number encode one value and its weight
variation. The unnormalized response tracks their quotient to first order.
-/

@[expose] public section
noncomputable section

namespace LargeFugacity.ResponseExtension

open ForestCorrelations WardOperator WardSlots TrivSqZeroExt
open scoped Classical

universe u v w a

variable {V : Type u} {E : Type v} {ι : Type w} {A : Type a}
variable [Fintype V] [Fintype E] [Fintype ι] [DecidableEq ι] [CommRing A]

/-- Numerator of the first variation of an exterior minor divided by the
common normalizing polynomial. -/
def response (G : Network V E) (w : E → DualNumber A) (z : A)
    (D : Finset (V ⊕ E)) (K : Matrix V V (DualNumber A)) (R : ι → V) : A :=
  let M := constant G w (inl z) D K
  let N := numerator G w (inl z) D K R
  wr M.fst M.snd N.fst N.snd

omit [Fintype V] [Fintype E] in
/-- The marked derivative of an inserted index's coefficient vanishes
whenever that index is a vertex or an edge distinct from the mark. -/
theorem indexCoefficient_snd_eq_zero (w : E → DualNumber A) (e : E)
    (hw : ∀ i, i ≠ e → (w i).snd = 0) {j : V ⊕ E} (hj : j ≠ Sum.inr e) :
    (indexCoefficient (V := V) w j).snd = 0 := by
  cases j with
  | inl x => exact snd_one
  | inr i =>
      have hi : i ≠ e := fun h => hj (congrArg Sum.inr h)
      simp [indexCoefficient, hw i hi]

/-- Exact insertion identity for the response. The inserted index cannot
contribute an explicit coefficient derivative under `ha`. -/
theorem response_insert (G : Network V E) (w : E → DualNumber A) (z : A)
    {D : Finset (V ⊕ E)} {j : V ⊕ E} (hj : j ∉ D)
    (K : Matrix V V (DualNumber A)) (R : ι → V)
    (ha : (indexCoefficient w j).snd = 0) :
    let M := constant G w (inl z) D K
    let N := numerator G w (inl z) D K R
    let S := numerator G w (inl z) D K (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)
    let U := numerator G w (inl z) D K (prependIndexSlots G j R)
    let t := z * (indexCoefficient w j).fst
    M.fst * (response G w z (insert j D) K R - response G w z D K R) =
      t * (M.fst * wr M.fst M.snd U.fst U.snd +
        S.fst * wr M.fst M.snd N.fst N.snd - N.fst * wr M.fst M.snd S.fst S.snd) +
      t ^ 2 * (S.fst * wr M.fst M.snd U.fst U.snd - U.fst * wr M.fst M.snd S.fst S.snd) := by
  dsimp only [response]
  rw [constant_insert G w (inl z) hj, numerator_insert G w (inl z) hj]
  simp only [fst_add, snd_add, fst_mul, snd_mul, fst_inl, snd_inl, ha, smul_eq_mul,
    op_smul_eq_mul, mul_zero, zero_mul, add_zero]
  exact
    (wr_insert (constant G w (inl z) D K).fst (constant G w (inl z) D K).snd
      (numerator G w (inl z) D K R).fst (numerator G w (inl z) D K R).snd
      (numerator G w (inl z) D K (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)).fst
      (numerator G w (inl z) D K (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)).snd
      (numerator G w (inl z) D K (prependIndexSlots G j R)).fst
      (numerator G w (inl z) D K (prependIndexSlots G j R)).snd
      (z * (indexCoefficient w j).fst))

/-- Leading term of the unnormalized difference in the response upon adjoining
one external index. The three input leading coefficients refer to the old
responses at the external slots, the inserted slots, and their concatenation. -/
theorem response_insert_grade (G : Network V E) (w : E → DualNumber A) (z : A)
    {D : Finset (V ⊕ E)} {j : V ⊕ E} (hj : j ∉ D)
    (K : Matrix V V (DualNumber A)) (R : ι → V)
    (ha : (indexCoefficient w j).snd = 0)
    (r : ℕ) (n₀ s₀ vN vS vU : A)
    (hM : z ∣ (constant G w (inl z) D K).fst - 1)
    (hN : z ∣ (numerator G w (inl z) D K R).fst - n₀)
    (hS : z ∣ (numerator G w (inl z) D K
      (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)).fst - s₀)
    (hW : z^(r+1) ∣ response G w z D K R - z^r*vN)
    (hWS : z^(r+1) ∣ response G w z D K
      (fun q : IndexSlot j => slotVertex G ⟨j, q⟩) - z^r*vS)
    (hWU : z^(r+1) ∣ response G w z D K (prependIndexSlots G j R) - z^r*vU) :
    z^(r+2) ∣ response G w z (insert j D) K R - response G w z D K R -
      z^(r+1) * (indexCoefficient w j).fst * (vU + s₀*vN - n₀*vS) := by
  let M := constant G w (inl z) D K
  let N := numerator G w (inl z) D K R
  let S := numerator G w (inl z) D K (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)
  let U := numerator G w (inl z) D K (prependIndexSlots G j R)
  exact wr_insert_leading r z (indexCoefficient w j).fst M.fst N.fst S.fst U.fst
    (response G w z D K R) (response G w z (insert j D) K R)
    (wr M.fst M.snd S.fst S.snd) (wr M.fst M.snd U.fst U.snd)
    n₀ s₀ vN vS vU hM hN hS hW hWS hWU (response_insert G w z hj K R ha)

/-- Clearing the two squared denominators gives the singleton correction
to the difference of the normalized derivatives in `eq:extendF`. -/
theorem response_insert_normalized (G : Network V E) (w : E → DualNumber A) (z : A)
    {D : Finset (V ⊕ E)} {j : V ⊕ E} (hj : j ∉ D)
    (K : Matrix V V (DualNumber A)) (R : ι → V)
    (ha : (indexCoefficient w j).snd = 0)
    (r : ℕ) (n₀ s₀ vN vS vU : A)
    (hM : z ∣ (constant G w (inl z) D K).fst - 1)
    (hN : z ∣ (numerator G w (inl z) D K R).fst - n₀)
    (hS : z ∣ (numerator G w (inl z) D K
      (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)).fst - s₀)
    (hW : z^(r+1) ∣ response G w z D K R - z^r*vN)
    (hWS : z^(r+1) ∣ response G w z D K
      (fun q : IndexSlot j => slotVertex G ⟨j, q⟩) - z^r*vS)
    (hWU : z^(r+1) ∣ response G w z D K (prependIndexSlots G j R) - z^r*vU) :
    z^(r+2) ∣ (constant G w (inl z) D K).fst^2 * response G w z (insert j D) K R -
      (constant G w (inl z) (insert j D) K).fst^2 * response G w z D K R -
      z^(r+1) * (indexCoefficient w j).fst * (vU - s₀*vN - n₀*vS) := by
  have hstep := response_insert_grade G w z hj K R ha r n₀ s₀ vN vS vU
    hM hN hS hW hWS hWU
  rw [constant_insert G w (inl z) hj K]
  simp only [fst_add, fst_mul, fst_inl]
  exact wr_normalized r z (indexCoefficient w j).fst
    (constant G w (inl z) D K).fst
    (numerator G w (inl z) D K (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)).fst
    (response G w z D K R) (response G w z (insert j D) K R)
    n₀ s₀ vN vS vU hM hS hW hstep

end LargeFugacity.ResponseExtension
