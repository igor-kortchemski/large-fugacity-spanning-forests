module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-!
# Diagonal differences and principal minors

A finite collection of slots is represented by a map `R : ι → V`; neither
injectivity of `R` nor nonemptiness of `ι` is assumed.  The finite difference
below uses one scalar parameter for every slot.  In particular, two slots sent
to the same vertex do not create a spurious quadratic term.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.DiagonalMinor

open scoped Classical

universe u v w

variable {V : Type u} {ι : Type v} {α : Type w}

section Difference

variable [CommRing α]

/-- The iterated difference in the coordinates listed by `l`, between `0` and
the value supplied by `t`.  The coordinates outside `l` are left unchanged. -/
def iteratedDifference (l : List ι) (f : (ι → α) → α) (t : ι → α) : α :=
  match l with
  | [] => f t
  | i :: l => iteratedDifference l
      (fun u => f (Function.update u i (u i)) - f (Function.update u i 0)) t

@[simp] theorem iteratedDifference_nil (f : (ι → α) → α) (t : ι → α) :
    iteratedDifference [] f t = f t := rfl

theorem iteratedDifference_const_mul (l : List ι) (c : α)
    (f : (ι → α) → α) (t : ι → α) :
    iteratedDifference l (fun u => c * f u) t = c * iteratedDifference l f t := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
      simp only [iteratedDifference]
      simpa only [mul_sub] using
        ih (fun u => f (Function.update u i (u i)) - f (Function.update u i 0))

/-- A coordinate outside the list of differencing steps can be factored out. -/
theorem iteratedDifference_apply_mul (l : List ι) {i : ι} (hi : i ∉ l)
    (f : (ι → α) → α) (t : ι → α) :
    iteratedDifference l (fun u => u i * f u) t = t i * iteratedDifference l f t := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
      have hij : i ≠ j := by
        intro h
        subst j
        exact hi (List.mem_cons_self)
      have hil : i ∉ l := by
        intro h
        exact hi (List.mem_cons_of_mem j h)
      simp only [iteratedDifference, Function.update_of_ne hij]
      simpa only [mul_sub] using
        ih hil (fun u => f (Function.update u j (u j)) - f (Function.update u j 0))

/-- The coefficient matrix whose rows in `s` have already been differentiated,
and whose other rows are `B i + t i • C i`. -/
def mixedRows (s : Finset ι) (B C : Matrix ι ι α) (t : ι → α) :
    Matrix ι ι α :=
  fun i => if i ∈ s then C i else B i + t i • C i

theorem det_mixedRows_sub_update [Fintype ι] (s : Finset ι)
    (B C : Matrix ι ι α) (t : ι → α) (i : ι) (hi : i ∉ s) :
    (mixedRows s B C t).det - (mixedRows s B C (Function.update t i 0)).det =
      t i * (mixedRows (insert i s) B C t).det := by
  let M := mixedRows s B C t
  have hzero : mixedRows s B C (Function.update t i 0) = M.updateRow i (B i) := by
    ext k j
    by_cases hki : k = i
    · subst k
      simp [M, mixedRows, hi]
    · simp [M, mixedRows, Matrix.updateRow_ne hki, Function.update_of_ne hki]
  have hadd : M = M.updateRow i (B i + t i • C i) := by
    ext k j
    by_cases hki : k = i
    · subst k
      simp [M, mixedRows, hi]
    · simp [M, Matrix.updateRow_ne hki]
  have hinsert : mixedRows (insert i s) B C t = M.updateRow i (C i) := by
    ext k j
    by_cases hki : k = i
    · subst k
      simp [M, mixedRows]
    · simp [M, mixedRows, hki]
  calc
    M.det - (mixedRows s B C (Function.update t i 0)).det =
        (M.updateRow i (B i + t i • C i)).det - (M.updateRow i (B i)).det := by
          rw [← hadd, hzero]
    _ = (M.updateRow i (B i)).det + t i * (M.updateRow i (C i)).det -
        (M.updateRow i (B i)).det := by
          rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    _ = t i * (mixedRows (insert i s) B C t).det := by rw [hinsert]; ring

/-- Row multilinearity computes the iterated difference of a determinant with
one diagonal perturbation parameter per listed slot. -/
theorem iteratedDifference_det_mixedRows [Fintype ι] (l : List ι) (hl : l.Nodup)
    (s : Finset ι) (hs : Disjoint l.toFinset s) (B C : Matrix ι ι α) (t : ι → α) :
    iteratedDifference l (fun u => (mixedRows s B C u).det) t =
      (∏ i ∈ l.toFinset, t i) * (mixedRows (s ∪ l.toFinset) B C t).det := by
  induction l generalizing s with
  | nil => simp [iteratedDifference]
  | cons i l ih =>
      have hi : i ∉ l := (List.nodup_cons.mp hl).1
      have hil : l.Nodup := (List.nodup_cons.mp hl).2
      have hiF : i ∉ l.toFinset := by simpa using hi
      have his : i ∉ s := by
        simpa using (Finset.disjoint_insert_left.mp (by simpa using hs)).1
      have hls : Disjoint l.toFinset s :=
        (Finset.disjoint_insert_left.mp (by simpa using hs)).2
      have hnew : Disjoint l.toFinset (insert i s) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨by simpa using hi, hls⟩
      simp only [iteratedDifference, Function.update_eq_self]
      change iteratedDifference l (fun u => (mixedRows s B C u).det -
        (mixedRows s B C (Function.update u i 0)).det) t = _
      simp_rw [det_mixedRows_sub_update s B C _ i his]
      rw [iteratedDifference_apply_mul l hi, ih hil (insert i s) hnew]
      simp only [List.toFinset_cons, Finset.insert_union, Finset.union_insert]
      rw [Finset.prod_insert hiF]
      ring

/-- Coefficient extraction for `det (I + diag(t) C)`. -/
theorem iteratedDifference_det_one_add_diagonal_mul [Fintype ι]
    (l : List ι) (hl : l.Nodup) (C : Matrix ι ι α) (t : ι → α) :
    iteratedDifference l (fun u => (1 + Matrix.diagonal u * C).det) t =
      (∏ i ∈ l.toFinset, t i) * (mixedRows l.toFinset 1 C t).det := by
  have hstart : (fun u => (1 + Matrix.diagonal u * C).det) =
      (fun u => (mixedRows ∅ 1 C u).det) := by
    funext u
    congr 1
    ext i j
    simp [mixedRows, Matrix.diagonal_mul]
  rw [hstart]
  simpa using iteratedDifference_det_mixedRows l hl ∅ (by simp) 1 C t

end Difference

section Selector

variable [CommRing α] [Fintype V] [DecidableEq V]

/-- The `V × ι` selector associated with a map from slots to vertices. -/
def selector (R : ι → V) : Matrix V ι α := fun v i => if v = R i then 1 else 0

omit [Fintype V] in
@[simp] theorem selector_apply (R : ι → V) (v : V) (i : ι) :
    selector (α := α) R v i = if v = R i then 1 else 0 := rfl

/-- Conjugating by a selector restricts both matrix indices to the slots. -/
theorem transpose_selector_mul [Fintype ι] (R : ι → V) (K : Matrix V V α) :
    Matrix.transpose (selector (α := α) R) * K * selector R = K.submatrix R R := by
  ext i j
  simp [selector, Matrix.mul_apply, Matrix.submatrix_apply]

/-- The selector form of the matrix determinant lemma. -/
theorem det_add_selector_diagonal [Fintype ι] (R : ι → V) (A : Matrix V V α)
    (hA : IsUnit A.det) (t : ι → α) :
    (A + selector (α := α) R * Matrix.diagonal t * Matrix.transpose (selector R)).det =
      A.det * Matrix.det ((1 : Matrix ι ι α) + Matrix.diagonal t * (A⁻¹).submatrix R R) := by
  calc
    (A + selector (α := α) R * Matrix.diagonal t * Matrix.transpose (selector R)).det =
        (A + selector R * (Matrix.diagonal t * Matrix.transpose (selector R))).det := by
          rw [Matrix.mul_assoc]
    _ = A.det * Matrix.det ((1 : Matrix ι ι α) + (Matrix.diagonal t * Matrix.transpose (selector (α := α) R)) * A⁻¹ * selector R) :=
      Matrix.det_add_mul (A := A) (selector R) (Matrix.diagonal t * Matrix.transpose (selector R)) hA
    _ = A.det * Matrix.det ((1 : Matrix ι ι α) + Matrix.diagonal t * (A⁻¹).submatrix R R) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.transpose (selector (α := α) R)) A⁻¹ (selector R),
        transpose_selector_mul]

end Selector

section FiniteDifferenceIdentity

variable [CommRing α] [Fintype V] [DecidableEq V] [Fintype ι]

/-- The weighted diagonal difference along all slots of `R`. -/
def weightedDiagonalDifference (R : ι → V) (A : Matrix V V α) (t : ι → α) : α :=
  iteratedDifference Finset.univ.toList
    (fun u => (A + selector (α := α) R * Matrix.diagonal u * Matrix.transpose (selector R)).det) t

/-- The unweighted diagonal difference along all slots of `R`. -/
def diagonalDifference (R : ι → V) (A : Matrix V V α) : α :=
  weightedDiagonalDifference R A (fun _ => 1)

/-- On slot space, the weighted diagonal difference extracts the determinant. -/
theorem weightedDifference_det_one_add_diagonal_mul (C : Matrix ι ι α) (t : ι → α) :
    iteratedDifference Finset.univ.toList (fun u => (1 + Matrix.diagonal u * C).det) t =
      (∏ i, t i) * C.det := by
  rw [iteratedDifference_det_one_add_diagonal_mul Finset.univ.toList
    Finset.univ.nodup_toList C t]
  congr 1
  · simp
  · have hmatrix : mixedRows Finset.univ.toList.toFinset 1 C t = C := by
      ext i j
      simp [mixedRows]
    rw [hmatrix]

/-- The general finite-index diagonal difference identity. -/
theorem weightedDiagonalDifference_eq (R : ι → V) (A : Matrix V V α)
    (hA : IsUnit A.det) (t : ι → α) :
    weightedDiagonalDifference R A t =
      (∏ i, t i) * A.det * ((A⁻¹).submatrix R R).det := by
  unfold weightedDiagonalDifference
  have hbridge : (fun u =>
      (A + selector (α := α) R * Matrix.diagonal u * Matrix.transpose (selector R)).det) =
      (fun u => A.det * (1 + Matrix.diagonal u * (A⁻¹).submatrix R R).det) := by
    funext u
    exact det_add_selector_diagonal R A hA u
  rw [hbridge, iteratedDifference_const_mul, weightedDifference_det_one_add_diagonal_mul]
  ring

/-- `Δ_R det(A) = det(A) det((A⁻¹).submatrix R R)`, for arbitrary finite
slot types and arbitrary, possibly noninjective, maps into the vertices. -/
theorem diagonalDifference_eq (R : ι → V) (A : Matrix V V α) (hA : IsUnit A.det) :
    diagonalDifference R A = A.det * ((A⁻¹).submatrix R R).det := by
  rw [diagonalDifference, weightedDiagonalDifference_eq R A hA]
  simp

/-- The empty slot collection gives the ordinary determinant. -/
@[simp] theorem diagonalDifference_empty [IsEmpty ι] (R : ι → V) (A : Matrix V V α)
    (hA : IsUnit A.det) : diagonalDifference R A = A.det := by
  rw [diagonalDifference_eq R A hA]
  have hempty : ((A⁻¹).submatrix R R).det = 1 := Matrix.det_isEmpty
  rw [show A.det * ((A⁻¹).submatrix R R).det = A.det * 1 by rw [hempty], mul_one]

omit [Fintype V] [DecidableEq V] in
/-- Two slots mapped to the same vertex force the principal minor to vanish. -/
theorem det_submatrix_eq_zero_of_eq (R : ι → V) (K : Matrix V V α)
    {i j : ι} (hij : i ≠ j) (hR : R i = R j) : (K.submatrix R R).det = 0 := by
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp only [Matrix.submatrix_apply]
  rw [hR]

/-- Consequently a repeated vertex slot forces the diagonal difference to vanish. -/
theorem diagonalDifference_eq_zero_of_eq (R : ι → V) (A : Matrix V V α)
    (hA : IsUnit A.det) {i j : ι} (hij : i ≠ j) (hR : R i = R j) :
    diagonalDifference R A = 0 := by
  rw [diagonalDifference_eq R A hA]
  have hzero : ((A⁻¹).submatrix R R).det = 0 :=
    det_submatrix_eq_zero_of_eq R A⁻¹ hij hR
  exact (congrArg (A.det * ·) hzero).trans (mul_zero A.det)

end FiniteDifferenceIdentity

end LargeFugacity.DiagonalMinor

end
