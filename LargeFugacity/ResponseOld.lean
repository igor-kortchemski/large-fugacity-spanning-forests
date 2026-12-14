module

public import LargeFugacity.ResponseExtension
public import LargeFugacity.ResponseSchur
import Mathlib.Tactic.Ring

/-!
# The old-index response identity

This file proves equation `eq:oldroot` directly for `WardOperator.numerator`.
Only the exterior block is inverted.  The slot maps may be empty or repeat
vertices, and no selected (old) principal minor is assumed invertible.
-/

@[expose] public section
noncomputable section

namespace LargeFugacity.ResponseOld

open ForestCorrelations Matrix WardOperator ResponseExtension TrivSqZeroExt
open scoped Classical

universe u v w a r

variable {V : Type u} {E : Type v} {ι : Type w} {A : Type a} {α : Type r}

/-- The principal matrix on the selected slots, before any external slots are
adjoined. -/
private def oldMatrix [Fintype V] [Fintype E] (G : Network V E)
    (K : Matrix V V α) (J : Finset (V ⊕ E)) :
    Matrix (SelectedSlot J) (SelectedSlot J) α :=
  K.submatrix (fun q : SelectedSlot J => slotVertex G q.1)
    (fun q : SelectedSlot J => slotVertex G q.1)

/-- With no external slots, sum reindexing identifies the determinant with
that of the selected principal block. -/
private theorem det_appendSlots_empty [Fintype V] [Fintype E] [CommRing α]
    (G : Network V E) (K : Matrix V V α) (J : Finset (V ⊕ E)) :
    (K.submatrix (appendSlots G (J := J) (fun x : Empty => x.elim))
      (appendSlots G (J := J) (fun x : Empty => x.elim))).det =
        (oldMatrix G K J).det := by
  let e : SelectedSlot J ⊕ Empty ≃ SelectedSlot J := Equiv.sumEmpty _ _
  calc
    (K.submatrix (appendSlots G (J := J) (fun x : Empty => x.elim))
        (appendSlots G (J := J) (fun x : Empty => x.elim))).det =
        ((oldMatrix G K J).submatrix e e).det := by
      congr 1
      ext i j
      rcases i with q | x
      · rcases j with q' | y
        · rfl
        · exact y.elim
      · exact x.elim
    _ = (oldMatrix G K J).det := Matrix.det_submatrix_equiv_self e _

/-- The determinant at rank-one parameter one is the determinant obtained by
adjoining the root `o`.  The root row and column are exactly one. -/
private theorem det_appendSlots_root [Fintype V] [Fintype E] [CommRing α]
    (G : Network V E) (K : Matrix V V α) (J : Finset (V ⊕ E)) (o : V)
    (hrootLeft : ∀ q : Slot V E, K (slotVertex G q) o = 1)
    (hrootRight : ∀ q : Slot V E, K o (slotVertex G q) = 1)
    (hroot : K o o = 1) :
    (K.submatrix (appendSlots G (J := J) (fun _ : Unit => o))
      (appendSlots G (J := J) (fun _ : Unit => o))).det =
        (oldMatrix G K J -
          Matrix.vecMulVec (fun _ : SelectedSlot J => (1 : α))
            (fun _ : SelectedSlot J => (1 : α))).det := by
  let _ : Invertible (1 : Matrix Unit Unit α) := invertibleOne
  have hmatrix :
      K.submatrix (appendSlots G (J := J) (fun _ : Unit => o))
          (appendSlots G (J := J) (fun _ : Unit => o)) =
        Matrix.fromBlocks (oldMatrix G K J)
          (Matrix.vecMulVec (fun _ : SelectedSlot J => (1 : α)) (fun _ : Unit => 1))
          (Matrix.vecMulVec (fun _ : Unit => (1 : α)) (fun _ : SelectedSlot J => 1))
          (1 : Matrix Unit Unit α) := by
    ext i j
    rcases i with q | x
    · rcases j with q' | y
      · rfl
      · simp [oldMatrix, appendSlots, Matrix.vecMulVec_apply, hrootLeft]
    · rcases j with q' | y
      · simp [oldMatrix, appendSlots, Matrix.vecMulVec_apply, hrootRight]
      · cases x
        cases y
        change K o o = 1
        exact hroot
  rw [hmatrix]
  have h := ResponseSchur.det_fromBlocks₂₂_one_vecMulVec
    (oldMatrix G K J) (1 : Matrix Unit Unit α) (fun _ : Unit => (1 : α))
  simpa [dotProduct, Matrix.mulVec] using h

/-- One selected summand in `eq:oldroot`, in affine-interpolation form. -/
private theorem det_appendSlots_affine [Fintype V] [Fintype E] [Fintype ι]
    [DecidableEq ι] [CommRing α]
    (G : Network V E) (K : Matrix V V α) (J : Finset (V ⊕ E))
    (R : ι → V) (C : Matrix ι ι α) [Invertible C] (c : ι → α) (o : V)
    (hRR : ∀ r s, K (R r) (R s) = C r s)
    (hcrossLeft : ∀ (q : Slot V E), q.1 ∈ J → ∀ r, K (slotVertex G q) (R r) = c r)
    (hcrossRight : ∀ (q : Slot V E), q.1 ∈ J → ∀ r, K (R r) (slotVertex G q) = c r)
    (hrootLeft : ∀ q : Slot V E, K (slotVertex G q) o = 1)
    (hrootRight : ∀ q : Slot V E, K o (slotVertex G q) = 1)
    (hroot : K o o = 1) :
    (K.submatrix (appendSlots G (J := J) R) (appendSlots G (J := J) R)).det =
      C.det * ((oldMatrix G K J).det + (c ⬝ᵥ ⅟C *ᵥ c) *
        ((K.submatrix (appendSlots G (J := J) (fun _ : Unit => o))
          (appendSlots G (J := J) (fun _ : Unit => o))).det -
            (oldMatrix G K J).det)) := by
  have hmatrix :
      K.submatrix (appendSlots G (J := J) R) (appendSlots G (J := J) R) =
        Matrix.fromBlocks (oldMatrix G K J)
          (Matrix.vecMulVec (fun _ : SelectedSlot J => (1 : α)) c)
          (Matrix.vecMulVec c (fun _ : SelectedSlot J => (1 : α))) C := by
    ext i j
    rcases i with q | r
    · rcases j with q' | s
      · rfl
      · simpa [oldMatrix, appendSlots, Matrix.vecMulVec_apply] using hcrossLeft q.1 q.2 s
    · rcases j with q' | s
      · simpa [oldMatrix, appendSlots, Matrix.vecMulVec_apply] using hcrossRight q'.1 q'.2 r
      · exact hRR r s
  rw [hmatrix, ResponseSchur.det_fromBlocks₂₂_one_vecMulVec,
    det_appendSlots_root G K J o hrootLeft hrootRight hroot]

/-- The actual Ward numerator satisfies `eq:oldroot`.  The no-external and
singleton-at-`o` determinants are summed with their original selected-index
weights. -/
theorem numerator_eq_det_mul_affine [Fintype V] [Fintype E] [Fintype ι]
    [DecidableEq ι] [CommRing α]
    (G : Network V E) (w : E → α) (z : α) (D : Finset (V ⊕ E))
    (K : Matrix V V α) (R : ι → V) (C : Matrix ι ι α) [Invertible C]
    (c : ι → α) (o : V)
    (hRR : ∀ r s, K (R r) (R s) = C r s)
    (hcrossLeft : ∀ (q : Slot V E), q.1 ∈ D → ∀ r, K (slotVertex G q) (R r) = c r)
    (hcrossRight : ∀ (q : Slot V E), q.1 ∈ D → ∀ r, K (R r) (slotVertex G q) = c r)
    (hrootLeft : ∀ q : Slot V E, K (slotVertex G q) o = 1)
    (hrootRight : ∀ q : Slot V E, K o (slotVertex G q) = 1)
    (hroot : K o o = 1) :
    numerator G w z D K R = C.det *
      (constant G w z D K + (c ⬝ᵥ ⅟C *ᵥ c) *
        (probe G w z D K o - constant G w z D K)) := by
  let a : Finset (V ⊕ E) → α := fun J =>
    z ^ J.card * ∏ i ∈ J, indexCoefficient w i
  let n0 : Finset (V ⊕ E) → α := fun J =>
    (K.submatrix (appendSlots G (J := J) (fun x : Empty => x.elim))
      (appendSlots G (J := J) (fun x : Empty => x.elim))).det
  let n1 : Finset (V ⊕ E) → α := fun J =>
    (K.submatrix (appendSlots G (J := J) (fun _ : Unit => o))
      (appendSlots G (J := J) (fun _ : Unit => o))).det
  have hterm (J : Finset (V ⊕ E)) (hJD : J ⊆ D) :
      (K.submatrix (appendSlots G (J := J) R) (appendSlots G (J := J) R)).det =
        C.det * (n0 J + (c ⬝ᵥ ⅟C *ᵥ c) * (n1 J - n0 J)) := by
    rw [det_appendSlots_affine G K J R C c o hRR
      (fun q hq => hcrossLeft q (hJD hq)) (fun q hq => hcrossRight q (hJD hq))
      hrootLeft hrootRight hroot]
    dsimp only [n0, n1]
    rw [det_appendSlots_empty]
  change (∑ J ∈ D.powerset, a J *
      (K.submatrix (appendSlots G (J := J) R) (appendSlots G (J := J) R)).det) =
    C.det * ((∑ J ∈ D.powerset, a J * n0 J) + (c ⬝ᵥ ⅟C *ᵥ c) *
      ((∑ J ∈ D.powerset, a J * n1 J) - ∑ J ∈ D.powerset, a J * n0 J))
  calc
    (∑ J ∈ D.powerset, a J *
        (K.submatrix (appendSlots G (J := J) R) (appendSlots G (J := J) R)).det) =
        ∑ J ∈ D.powerset, a J *
          (C.det * (n0 J + (c ⬝ᵥ ⅟C *ᵥ c) * (n1 J - n0 J))) := by
      apply Finset.sum_congr rfl
      intro J hJ
      rw [hterm J (Finset.mem_powerset.mp hJ)]
    _ = ∑ J ∈ D.powerset, (a J * n0 J * C.det + (c ⬝ᵥ ⅟C *ᵥ c) *
        (a J * n1 J * C.det - a J * n0 J * C.det)) := by
      apply Finset.sum_congr rfl
      intro J _
      ring
    _ = (∑ J ∈ D.powerset, a J * n0 J * C.det) + (c ⬝ᵥ ⅟C *ᵥ c) *
        ((∑ J ∈ D.powerset, a J * n1 J * C.det) -
          ∑ J ∈ D.powerset, a J * n0 J * C.det) := by
      simp only [mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
    _ = C.det * ((∑ J ∈ D.powerset, a J * n0 J) + (c ⬝ᵥ ⅟C *ᵥ c) *
        ((∑ J ∈ D.powerset, a J * n1 J) - ∑ J ∈ D.powerset, a J * n0 J)) := by
      simp only [← Finset.sum_mul]
      ring

/-- A determinant of dual numbers with entrywise zero variation has zero
variation. -/
private theorem det_snd_eq_zero [Fintype ι] [DecidableEq ι] [CommRing A]
    (M : Matrix ι ι (DualNumber A)) (hM : ∀ i j, (M i j).snd = 0) :
    M.det.snd = 0 := by
  let f : A →+* DualNumber A := TrivSqZeroExt.inlHom A A
  let M0 : Matrix ι ι A := fun i j => (M i j).fst
  have hmap : f.mapMatrix M0 = M := by
    apply Matrix.ext
    intro i j
    change (TrivSqZeroExt.inl ((M i j).fst) : DualNumber A) = M i j
    apply TrivSqZeroExt.ext
    · rfl
    · exact (hM i j).symm
  rw [← hmap, ← f.map_det]
  simp [f]

/-- Constructive inversion over dual numbers preserves entrywise zero
variation.  The proof multiplies the variation identity by the real inverse;
it does not require a division ring or invert any old minor. -/
private theorem invOf_snd_eq_zero [Fintype ι] [DecidableEq ι] [CommRing A]
    (C : Matrix ι ι (DualNumber A)) [Invertible C]
    (hC : ∀ i j, (C i j).snd = 0) (i j : ι) :
    (⅟C i j).snd = 0 := by
  let Cf : Matrix ι ι A := fun i j => (C i j).fst
  let Df : Matrix ι ι A := fun i j => (⅟C i j).fst
  let Ds : Matrix ι ι A := fun i j => (⅟C i j).snd
  have hCD : Cf * Df = 1 := by
    ext i j
    change (∑ k, (C i k).fst * (⅟C k j).fst) = (1 : Matrix ι ι A) i j
    simp only [← fst_mul]
    rw [← TrivSqZeroExt.fst_sum]
    change ((C * ⅟C) i j).fst = (1 : Matrix ι ι A) i j
    rw [mul_invOf_self]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  have hDsC : Ds * Cf = 0 := by
    ext i j
    change (∑ k, (⅟C i k).snd * (C k j).fst) = 0
    have h := congrArg TrivSqZeroExt.snd
      (congrFun (congrFun (invOf_mul_self C) i) j)
    simp only [Matrix.mul_apply, TrivSqZeroExt.snd_sum, DualNumber.snd_mul,
      hC, mul_zero] at h
    by_cases hij : i = j
    · subst j
      simpa [Matrix.one_apply] using h
    · simpa [Matrix.one_apply, hij] using h
  have hDs : Ds = 0 := by
    calc
      Ds = Ds * 1 := (mul_one _).symm
      _ = Ds * (Cf * Df) := by rw [hCD]
      _ = (Ds * Cf) * Df := by rw [mul_assoc]
      _ = 0 := by rw [hDsC, zero_mul]
  change Ds i j = 0
  rw [hDs]
  rfl

/-- The Schur scalar `ρ = cᵀ C⁻¹ c` has zero variation when both `C` and
the constant cross-block vector `c` have zero variation. -/
private theorem schurScale_snd_eq_zero [Fintype ι] [DecidableEq ι] [CommRing A]
    (C : Matrix ι ι (DualNumber A)) [Invertible C] (c : ι → DualNumber A)
    (hC : ∀ i j, (C i j).snd = 0) (hc : ∀ i, (c i).snd = 0) :
    (c ⬝ᵥ ⅟C *ᵥ c).snd = 0 := by
  have hinv := invOf_snd_eq_zero C hC
  simp only [dotProduct, Matrix.mulVec, TrivSqZeroExt.snd_sum,
    DualNumber.snd_mul, hc, hinv, mul_zero, zero_mul, add_zero,
    Finset.sum_const_zero]

/-- Real coordinate of the dual-number Ward numerator in `eq:oldroot`. -/
theorem numerator_fst_eq_det_mul_affine [Fintype V] [Fintype E] [Fintype ι]
    [DecidableEq ι] [CommRing A]
    (G : Network V E) (w : E → DualNumber A) (z : A) (D : Finset (V ⊕ E))
    (K : Matrix V V (DualNumber A)) (R : ι → V)
    (C : Matrix ι ι (DualNumber A)) [Invertible C] (c : ι → DualNumber A) (o : V)
    (hRR : ∀ r s, K (R r) (R s) = C r s)
    (hcrossLeft : ∀ (q : Slot V E), q.1 ∈ D → ∀ r, K (slotVertex G q) (R r) = c r)
    (hcrossRight : ∀ (q : Slot V E), q.1 ∈ D → ∀ r, K (R r) (slotVertex G q) = c r)
    (hrootLeft : ∀ q : Slot V E, K (slotVertex G q) o = 1)
    (hrootRight : ∀ q : Slot V E, K o (slotVertex G q) = 1)
    (hroot : K o o = 1) :
    (numerator G w (inl z) D K R).fst = C.det.fst *
      ((constant G w (inl z) D K).fst + (c ⬝ᵥ ⅟C *ᵥ c).fst *
        ((probe G w (inl z) D K o).fst - (constant G w (inl z) D K).fst)) := by
  have h := numerator_eq_det_mul_affine G w (inl z) D K R C c o hRR
    hcrossLeft hcrossRight hrootLeft hrootRight hroot
  have hfst := congrArg TrivSqZeroExt.fst h
  simp only [fst_mul, fst_add, fst_sub] at hfst
  exact hfst

/-- Variation coordinate of the dual-number Ward numerator.  Both `det C`
and `ρ` are real, so no second-order term is discarded: this is an exact
dual-number identity. -/
theorem numerator_snd_eq_det_mul_affine [Fintype V] [Fintype E] [Fintype ι]
    [DecidableEq ι] [CommRing A]
    (G : Network V E) (w : E → DualNumber A) (z : A) (D : Finset (V ⊕ E))
    (K : Matrix V V (DualNumber A)) (R : ι → V)
    (C : Matrix ι ι (DualNumber A)) [Invertible C] (c : ι → DualNumber A) (o : V)
    (hRR : ∀ r s, K (R r) (R s) = C r s)
    (hcrossLeft : ∀ (q : Slot V E), q.1 ∈ D → ∀ r, K (slotVertex G q) (R r) = c r)
    (hcrossRight : ∀ (q : Slot V E), q.1 ∈ D → ∀ r, K (R r) (slotVertex G q) = c r)
    (hrootLeft : ∀ q : Slot V E, K (slotVertex G q) o = 1)
    (hrootRight : ∀ q : Slot V E, K o (slotVertex G q) = 1)
    (hroot : K o o = 1)
    (hCzero : ∀ i j, (C i j).snd = 0) (hczero : ∀ i, (c i).snd = 0) :
    (numerator G w (inl z) D K R).snd = C.det.fst *
      ((constant G w (inl z) D K).snd + (c ⬝ᵥ ⅟C *ᵥ c).fst *
        ((probe G w (inl z) D K o).snd - (constant G w (inl z) D K).snd)) := by
  have h := numerator_eq_det_mul_affine G w (inl z) D K R C c o hRR
    hcrossLeft hcrossRight hrootLeft hrootRight hroot
  have hd := det_snd_eq_zero C hCzero
  have hρ := schurScale_snd_eq_zero C c hCzero hczero
  have hsnd := congrArg TrivSqZeroExt.snd h
  simp only [DualNumber.snd_mul, snd_add, snd_sub, hd, hρ, zero_mul, add_zero] at hsnd
  exact hsnd

/-- The normalized old-index response.  With a real invertible exterior block
and real constant cross blocks, `W_D(R)` is `det(C) ρ` times `W_D(o)`.
Empty and repeated external slots are allowed by the hypotheses. -/
theorem response_eq_det_mul_schur_mul_response [Fintype V] [Fintype E] [Fintype ι]
    [DecidableEq ι] [CommRing A]
    (G : Network V E) (w : E → DualNumber A) (z : A) (D : Finset (V ⊕ E))
    (K : Matrix V V (DualNumber A)) (R : ι → V)
    (C : Matrix ι ι (DualNumber A)) [Invertible C] (c : ι → DualNumber A) (o : V)
    (hRR : ∀ r s, K (R r) (R s) = C r s)
    (hcrossLeft : ∀ (q : Slot V E), q.1 ∈ D → ∀ r, K (slotVertex G q) (R r) = c r)
    (hcrossRight : ∀ (q : Slot V E), q.1 ∈ D → ∀ r, K (R r) (slotVertex G q) = c r)
    (hrootLeft : ∀ q : Slot V E, K (slotVertex G q) o = 1)
    (hrootRight : ∀ q : Slot V E, K o (slotVertex G q) = 1)
    (hroot : K o o = 1)
    (hCzero : ∀ i j, (C i j).snd = 0) (hczero : ∀ i, (c i).snd = 0) :
    response G w z D K R = C.det.fst * (c ⬝ᵥ ⅟C *ᵥ c).fst *
      response G w z D K (fun _ : Unit => o) := by
  let M := constant G w (inl z) D K
  let N := numerator G w (inl z) D K R
  let S := probe G w (inl z) D K o
  let ρ : DualNumber A := c ⬝ᵥ ⅟C *ᵥ c
  have hN : N = C.det * (M + ρ * (S - M)) := by
    dsimp only [M, N, S, ρ]
    exact numerator_eq_det_mul_affine G w (inl z) D K R C c o hRR
      hcrossLeft hcrossRight hrootLeft hrootRight hroot
  have hd : C.det.snd = 0 := det_snd_eq_zero C hCzero
  have hρ : ρ.snd = 0 := schurScale_snd_eq_zero C c hCzero hczero
  change wr M.fst M.snd N.fst N.snd = C.det.fst * ρ.fst * wr M.fst M.snd S.fst S.snd
  rw [hN]
  simp only [fst_mul, fst_add, fst_sub, DualNumber.snd_mul, snd_add, snd_sub, hd, hρ,
    zero_mul, add_zero]
  unfold wr
  ring

end LargeFugacity.ResponseOld

end
