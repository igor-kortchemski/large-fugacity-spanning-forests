module

public import LargeFugacity.WardOperator

/-!
# Vertex-only determinant expansion for the Ward proof

The extra probe at a vertex is represented by a fresh `Unit` slot.  Thus the
slot map remains meaningful when the vertex already belongs to the selected
principal subset; in that case the appended Green minor has two equal rows.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.WardVertex

open ForestCorrelations ForestCorrelations.MatrixFold
open LargeFugacity.DiagonalMinor LargeFugacity.WardOperator
open scoped Classical BigOperators

universe u r

variable {V : Type u} {α : Type r}

/-- The full collection of diagonal slots: one ordinary slot per vertex and
one fresh slot at `v`. -/
def probeSlotVertex (v : V) : V ⊕ Unit → V
  | Sum.inl x => x
  | Sum.inr _ => v

/-- Diagonal loads `z` at the ordinary slots and `s` at the fresh slot. -/
def probeSlotLoad (_v : V) (z s : α) : V ⊕ Unit → α
  | Sum.inl _ => z
  | Sum.inr _ => s

/-- The selected principal slots with the fresh copy of `v` appended on the
right.  No injectivity or nonmembership assumption is made. -/
def appendVertex (v : V) (S : Finset V) : S ⊕ Unit → V
  | Sum.inl x => x.1
  | Sum.inr _ => v

private def disjSumSubtypeEquiv {U : Type*} (S : Finset V) (T : Finset U) :
    (S.disjSum T) ≃ S ⊕ T :=
  Equiv.subtypeSum.trans <| Equiv.sumCongr
    (Equiv.subtypeEquivRight fun _ => by simp)
    (Equiv.subtypeEquivRight fun _ => by simp)

private def withoutProbeEquiv (S : Finset V) :
    (S.disjSum (∅ : Finset Unit)) ≃ S :=
  (disjSumSubtypeEquiv S ∅).trans (Equiv.sumEmpty S _)

private def withProbeEquiv (S : Finset V) :
    (S.disjSum ({()} : Finset Unit)) ≃ S ⊕ Unit :=
  (disjSumSubtypeEquiv S {()}).trans
    (Equiv.sumCongr (Equiv.refl S) (Equiv.ofUnique _ Unit))

private theorem det_submatrix_comp_equiv [CommRing α] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (K : Matrix V V α) (e : m ≃ n) (S : n → V) (R : m → V)
    (h : S ∘ e = R) :
    (K.submatrix S S).det = (K.submatrix R R).det := by
  calc
    _ = ((K.submatrix S S).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e (K.submatrix S S)).symm
    _ = _ := by
      apply congrArg Matrix.det
      ext a b
      simp only [Matrix.submatrix_apply]
      change K ((S ∘ e) a) ((S ∘ e) b) = _
      rw [h]

private theorem det_withoutProbe [CommRing α] (K : Matrix V V α)
    (v : V) (S : Finset V) :
    (K.submatrix
      (fun q : (S.disjSum (∅ : Finset Unit)) => probeSlotVertex v q.1)
      (fun q : (S.disjSum (∅ : Finset Unit)) => probeSlotVertex v q.1)).det =
      (K.submatrix (Subtype.val : S → V) Subtype.val).det := by
  apply det_submatrix_comp_equiv K (withoutProbeEquiv S).symm
  funext q
  simp [withoutProbeEquiv, disjSumSubtypeEquiv, Equiv.subtypeSum, Equiv.sumEmpty,
    probeSlotVertex, Function.comp_def]

private theorem det_withProbe [CommRing α] (K : Matrix V V α)
    (v : V) (S : Finset V) :
    (K.submatrix
      (fun q : (S.disjSum ({()} : Finset Unit)) => probeSlotVertex v q.1)
      (fun q : (S.disjSum ({()} : Finset Unit)) => probeSlotVertex v q.1)).det =
      (K.submatrix (appendVertex v S) (appendVertex v S)).det := by
  apply det_submatrix_comp_equiv K (withProbeEquiv S).symm
  funext q
  cases q <;> simp [withProbeEquiv, disjSumSubtypeEquiv, Equiv.subtypeSum,
    Equiv.ofUnique, probeSlotVertex, appendVertex, Function.comp_def]

private theorem sum_finset_unit [AddCommMonoid α] (f : Finset Unit → α) :
    (∑ T : Finset Unit, f T) = f ∅ + f {()} := by
  rw [show (Finset.univ : Finset (Finset Unit)) = {∅, {()}} by decide]
  simp

/-- Principal-minor expansion with one fresh probe at `v`.  The coefficient
of `s` retains the appended slot even when `v` lies in the selected subset. -/
theorem det_one_add_probeSlotLoad_mul_eq_sum [CommRing α] [Fintype V]
    (K : Matrix V V α) (v : V) (z s : α) :
    (1 + Matrix.diagonal (probeSlotLoad v z s) *
      K.submatrix (probeSlotVertex v) (probeSlotVertex v)).det =
      (∑ S : Finset V, z ^ S.card *
        (K.submatrix (Subtype.val : S → V) Subtype.val).det) +
      s * ∑ S : Finset V, z ^ S.card *
        (K.submatrix (appendVertex v S) (appendVertex v S)).det := by
  rw [det_one_add_diagonal_mul_eq_sum]
  calc
    (∑ J : Finset (V ⊕ Unit), (∏ i ∈ J, probeSlotLoad v z s i) *
        ((K.submatrix (probeSlotVertex v) (probeSlotVertex v)).submatrix
          (Subtype.val : J → V ⊕ Unit) Subtype.val).det) =
        ∑ p : Finset V × Finset Unit,
          (∏ i ∈ p.1.disjSum p.2, probeSlotLoad v z s i) *
            ((K.submatrix (probeSlotVertex v) (probeSlotVertex v)).submatrix
              (Subtype.val : (p.1.disjSum p.2) → V ⊕ Unit) Subtype.val).det := by
      refine Fintype.sum_equiv Finset.sumEquiv.toEquiv _ _ ?_
      intro J
      change _ = (∏ i ∈ J.toLeft.disjSum J.toRight, probeSlotLoad v z s i) * _
      rw [Finset.toLeft_disjSum_toRight]
      congr! <;> exact (Finset.toLeft_disjSum_toRight).symm
    _ = ∑ S : Finset V, ∑ T : Finset Unit,
          (∏ i ∈ S.disjSum T, probeSlotLoad v z s i) *
            ((K.submatrix (probeSlotVertex v) (probeSlotVertex v)).submatrix
              (Subtype.val : (S.disjSum T) → V ⊕ Unit) Subtype.val).det :=
      Fintype.sum_prod_type _
    _ = ∑ S : Finset V,
          (z ^ S.card * (K.submatrix (Subtype.val : S → V) Subtype.val).det +
            s * z ^ S.card *
              (K.submatrix (appendVertex v S) (appendVertex v S)).det) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [sum_finset_unit]
      simp only [Finset.prod_disjSum, probeSlotLoad, Finset.prod_const,
        Finset.card_empty, pow_zero, Finset.card_singleton, pow_one, mul_one]
      change z ^ S.card * _ + z ^ S.card * s * _ = _
      simp only [Matrix.submatrix_submatrix, Function.comp_def]
      rw [det_withoutProbe, det_withProbe]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      apply congrArg₂ (· + ·) rfl
      apply Finset.sum_congr rfl
      intro S _
      ring

private theorem selector_probeSlotLoad [CommRing α] [Fintype V]
    (v : V) (z s : α) :
    selector (α := α) (probeSlotVertex v) *
        Matrix.diagonal (probeSlotLoad v z s) *
          Matrix.transpose (selector (probeSlotVertex v)) =
      z • (1 : Matrix V V α) + s • diagonalDirection v := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = v
    · subst i
      simp [selector, probeSlotVertex, probeSlotLoad,
        diagonalDirection, Matrix.single]
      calc
        _ = ∑ x, if v = x then z else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : v = x <;> simp [h]
        _ = z := by simp
    · simp [selector, probeSlotVertex, probeSlotLoad,
        diagonalDirection, Matrix.single, hi]
      calc
        _ = ∑ x, if i = x then z else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : i = x <;> simp [h]
        _ = z + if v = i then s else 0 := by simp [Ne.symm hi]
  · rw [Fintype.sum_sum_type]
    have hsum : (∑ x : V,
        selector (α := α) (probeSlotVertex v) i (Sum.inl x) *
          probeSlotLoad v z s (Sum.inl x) *
            selector (probeSlotVertex v) j (Sum.inl x)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases hix : i = x
      · subst x
        simp [selector, probeSlotVertex, probeSlotLoad, Ne.symm hij]
      · simp [selector, probeSlotVertex, probeSlotLoad, hix]
    rw [hsum, zero_add]
    by_cases hi : i = v
    · subst i
      by_cases hj : v = j
      · subst j
        exact (hij rfl).elim
      · simp [selector, probeSlotVertex, probeSlotLoad,
          diagonalDirection, Matrix.single, hj, Ne.symm hj]
    · by_cases hj : j = v
      · subst j
        simp [selector, probeSlotVertex, probeSlotLoad,
          diagonalDirection, Matrix.single, hi, Ne.symm hi]
      · simp [selector, probeSlotVertex, probeSlotLoad,
          diagonalDirection, Matrix.single, hi, hj, Ne.symm hi, Matrix.one_apply_ne hij]

/-- The vertex-only determinant expansion used in the Ward argument. -/
theorem det_add_z_one_add_s_diagonalDirection [CommRing α] [Fintype V]
    (A : Matrix V V α) (hA : IsUnit A.det)
    (v : V) (z s : α) :
    (A + z • (1 : Matrix V V α) + s • diagonalDirection v).det =
      A.det * ((∑ S : Finset V, z ^ S.card *
          ((A⁻¹).submatrix (Subtype.val : S → V) Subtype.val).det) +
        s * ∑ S : Finset V, z ^ S.card *
          ((A⁻¹).submatrix (appendVertex v S) (appendVertex v S)).det) := by
  calc
    _ = (A + selector (α := α) (probeSlotVertex v) *
        Matrix.diagonal (probeSlotLoad v z s) *
          Matrix.transpose (selector (probeSlotVertex v))).det := by
      rw [selector_probeSlotLoad, add_assoc]
    _ = A.det * (1 + Matrix.diagonal (probeSlotLoad v z s) *
        (A⁻¹).submatrix (probeSlotVertex v) (probeSlotVertex v)).det :=
      by
        convert det_add_selector_diagonal (probeSlotVertex v) A hA
          (probeSlotLoad v z s) using 1 <;> congr!
    _ = _ := by rw [det_one_add_probeSlotLoad_mul_eq_sum]

/-- If `v` is already selected, its freshly appended copy makes two rows of
the Green minor equal, so the determinant vanishes. -/
theorem det_appendVertex_eq_zero_of_mem [CommRing α]
    (K : Matrix V V α) (v : V) {S : Finset V} (hv : v ∈ S) :
    (K.submatrix (appendVertex v S) (appendVertex v S)).det = 0 := by
  apply Matrix.det_zero_of_row_eq (i := Sum.inl ⟨v, hv⟩) (j := Sum.inr ())
  · intro h
    cases h
  · funext q
    rfl

/-- The sum of all weighted edge-Laplacian translation directions. -/
def allEdgeLaplacian {E : Type*} [DecidableEq V] [Fintype E] [CommRing α]
    (G : Network V E) (w : E → α) : Matrix V V α :=
  ∑ e : E, w e • MatrixFold.edgeLaplacian (G.src e) (G.dst e)

/-- The all-edge translation commutes with every fixed forward mixed diagonal
difference. -/
theorem matrixTranslate_allEdgeLaplacian_mixedDiagonalDifference
    {E : Type*} [DecidableEq V] [Fintype E] [CommRing α]
    (G : Network V E) (w : E → α) (i j : V) (f : Matrix V V α → α) :
    matrixTranslate (allEdgeLaplacian G w) (mixedDiagonalDifference i j f) =
      mixedDiagonalDifference i j (matrixTranslate (allEdgeLaplacian G w) f) := by
  exact matrixTranslate_mixedDiagonalDifference (allEdgeLaplacian G w) i j f

end LargeFugacity.WardVertex

end
