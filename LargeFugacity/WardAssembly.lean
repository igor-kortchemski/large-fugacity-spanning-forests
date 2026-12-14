module

public import LargeFugacity.WardPolynomial
public import LargeFugacity.WardEdgeFold
import LargeFugacity.WardVertex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Operator evaluation for the Ward identity

The diagonal difference uses a separate scalar coordinate for each selected
endpoint occurrence. The minor expansion retains all these coordinates, even
when several of them project to the same vertex.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.WardAssembly

open ForestCorrelations ForestCorrelations.MatrixFold
open LargeFugacity.WardEdgeFold LargeFugacity.WardOperator
open scoped Classical BigOperators

variable {V E I : Type*}
variable [DecidableEq I]

private def slotDifference (l : List I) (f : (I → ℝ) → ℝ) (t : I → ℝ) : ℝ :=
  match l with
  | [] => f t
  | i :: l => slotDifference l f (t + Pi.single i 1) - slotDifference l f t

private theorem slotDifference_sum {K : Type*} (l : List I) (S : Finset K)
    (f : K → (I → ℝ) → ℝ) (t : I → ℝ) :
    slotDifference l (fun u => ∑ j ∈ S, f j u) t =
      ∑ j ∈ S, slotDifference l (f j) t := by
  induction l generalizing t with
  | nil => rfl
  | cons i l ih => simp only [slotDifference, ih, Finset.sum_sub_distrib]

private theorem slotDifference_monomial (l : List I) (hl : l.Nodup)
    (S : Finset I) (c : ℝ) (t : I → ℝ) :
    slotDifference l (fun u => c * ∏ j ∈ S, u j) t =
      if l.toFinset ⊆ S then c * ∏ j ∈ S \ l.toFinset, t j else 0 := by
  induction l generalizing t with
  | nil => simp [slotDifference]
  | cons i l ih =>
      have hil : i ∉ l.toFinset := by simpa using (List.nodup_cons.mp hl).1
      simp only [slotDifference, ih (List.nodup_cons.mp hl).2, List.toFinset_cons,
        Finset.insert_subset_iff]
      by_cases h : l.toFinset ⊆ S
      · simp only [h, and_true, ite_true]
        by_cases hi : i ∈ S
        · have hi' : i ∈ S \ l.toFinset := Finset.mem_sdiff.mpr ⟨hi, hil⟩
          have he : (S \ l.toFinset).erase i = S \ insert i l.toFinset := by
            ext j
            simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
            tauto
          rw [ite_eq_left hi, ← he,
            ← Finset.mul_prod_erase _ _ hi', ← Finset.mul_prod_erase _ _ hi']
          have hp : (∏ j ∈ (S \ l.toFinset).erase i, ((t + Pi.single i 1 : I → ℝ) j)) =
              ∏ j ∈ (S \ l.toFinset).erase i, t j := by
            apply Finset.prod_congr rfl
            intro j hj
            simp [(Finset.mem_erase.mp hj).1]
          rw [hp]
          simp only [Pi.add_apply, Pi.single_eq_same]
          ring
        · rw [ite_eq_right hi]
          suffices (∏ j ∈ S \ l.toFinset, ((t + Pi.single i 1 : I → ℝ) j)) =
              ∏ j ∈ S \ l.toFinset, t j by rw [this, sub_self]
          apply Finset.prod_congr rfl
          intro j hj
          have hji : j ≠ i := fun e => hi (e ▸ (Finset.mem_sdiff.mp hj).1)
          simp [hji]
      · simp [h]

variable [DecidableEq V] [Fintype V]

omit [Fintype V] in
/-- The diagonal shift produced by the scalar loads on the projected slots. -/
def slotLoad [Fintype I] (R : I → V) (t : I → ℝ) : Matrix V V ℝ :=
  ∑ i, t i • diagonalDirection (R i)

omit [Fintype V] in
private theorem slotLoad_single [Fintype I] (R : I → V) (i : I) (t : I → ℝ) :
    slotLoad R (t + Pi.single i 1) = slotLoad R t + diagonalDirection (R i) := by
  simp only [slotLoad, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype V] in
private theorem slotLoad_eq_selector [Fintype I] (R : I → V) (t : I → ℝ) :
    slotLoad R t =
      DiagonalMinor.selector R * Matrix.diagonal t * (Matrix.transpose (DiagonalMinor.selector R)) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [slotLoad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.transpose_apply, DiagonalMinor.selector_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x = R i <;> by_cases hy : y = R i <;>
    simp [diagonalDirection, Matrix.single, hx, hy, eq_comm]

omit [Fintype V] in
private theorem slotDifference_eq_fold [Fintype I] (R : I → V) (l : List I)
    (f : Matrix V V ℝ → ℝ) (A : Matrix V V ℝ) (t : I → ℝ) :
    slotDifference l (fun u => f (A + slotLoad R u)) t =
      diagonalDifferenceFold (l.map R) f (A + slotLoad R t) := by
  induction l generalizing t with
  | nil => rfl
  | cons i l ih =>
      simp only [slotDifference, ih, slotLoad_single, List.map_cons,
        diagonalDifferenceFold_cons, diagonalDifference_apply, add_assoc]

/-- Diagonal differences at a shifted base retain precisely the minors that
contain every differentiated slot. The projection may repeat vertices. -/
theorem diagonalDifferenceFold_slotLoad [Fintype I] (R : I → V)
    (l : List I) (hl : l.Nodup) (A : Matrix V V ℝ) (hA : IsUnit A.det) (t : I → ℝ) :
    diagonalDifferenceFold (l.map R) (fun B => B.det) (A + slotLoad R t) =
      A.det * ∑ S : Finset I, if l.toFinset ⊆ S then
        (∏ j ∈ S \ l.toFinset, t j) *
          ((A⁻¹).submatrix (fun j : S => R j.1) (fun j : S => R j.1)).det
        else 0 := by
  rw [← slotDifference_eq_fold]
  have hdet (u : I → ℝ) :
      (A + slotLoad R u).det = A.det *
        (1 + Matrix.diagonal u * (A⁻¹).submatrix R R).det := by
    rw [slotLoad_eq_selector]
    convert DiagonalMinor.det_add_selector_diagonal R A hA u using 1 <;> congr!
  simp_rw [hdet, det_one_add_diagonal_mul_eq_sum, Finset.mul_sum, Matrix.submatrix_submatrix]
  rw [slotDifference_sum]
  apply Finset.sum_congr rfl
  intro S _
  let d := ((A⁻¹).submatrix (fun j : S => R j.1) (fun j : S => R j.1)).det
  change slotDifference l (fun u => A.det * ((∏ j ∈ S, u j) * d)) t = _
  have h : (fun u : I → ℝ => A.det * ((∏ j ∈ S, u j) * d)) =
      fun u => (A.det * d) * ∏ j ∈ S, u j := by
    funext u
    ring
  rw [h]
  rw [slotDifference_monomial l hl]
  split <;> ring

/-- Split a sum over subsets of a sum type into two independent sums. -/
theorem sum_finset_sum {X Y M : Type*} [Fintype X] [Fintype Y] [AddCommMonoid M]
    (f : Finset (X ⊕ Y) → M) :
    (∑ D : Finset (X ⊕ Y), f D) =
      ∑ S : Finset X, ∑ J : Finset Y, f (S.disjSum J) := by
  calc
    _ = ∑ p : Finset X × Finset Y, f (p.1.disjSum p.2) :=
      Fintype.sum_equiv Finset.sumEquiv.toEquiv _ _
        (fun _ => congrArg f Finset.toLeft_disjSum_toRight.symm)
    _ = _ := Fintype.sum_prod_type _

private def disjSumSubtypeEquiv {X Y : Type*} (S : Finset X) (T : Finset Y) :
    (S.disjSum T) ≃ S ⊕ T :=
  Equiv.subtypeSum.trans <| Equiv.sumCongr
    (Equiv.subtypeEquivRight fun _ => by simp)
    (Equiv.subtypeEquivRight fun _ => by simp)

private def finsetUnivEquiv (X : Type*) [Fintype X] : (Finset.univ : Finset X) ≃ X :=
  ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩

/-- With every right slot differentiated, the surviving minors consist of
an arbitrary subset of left slots together with all right slots. -/
theorem diagonalDifferenceFold_freeSlots {X Q : Type*} [Fintype X] [Fintype Q] [DecidableEq X] [DecidableEq Q]
    (R : X ⊕ Q → V) (l : List (X ⊕ Q)) (hl : l.Nodup)
    (hall : l.toFinset = (∅ : Finset X).disjSum (Finset.univ : Finset Q))
    (A : Matrix V V ℝ) (hA : IsUnit A.det) (t : X ⊕ Q → ℝ) :
    diagonalDifferenceFold (l.map R) (fun B => B.det) (A + slotLoad R t) =
      A.det * ∑ S : Finset X, (∏ j ∈ S, t (Sum.inl j)) *
        ((A⁻¹).submatrix (R ∘ Sum.map Subtype.val id) (R ∘ Sum.map Subtype.val id) :
          Matrix (S ⊕ Q) (S ⊕ Q) ℝ).det := by
  rw [diagonalDifferenceFold_slotLoad R l hl A hA, hall, sum_finset_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_eq_single (Finset.univ : Finset Q)]
  · have hs : (∅ : Finset X).disjSum (Finset.univ : Finset Q) ⊆ S.disjSum Finset.univ := by
      simp only [Finset.subset_disjSum, Finset.toLeft_disjSum, Finset.toRight_disjSum,
        Finset.empty_subset, and_self, Finset.Subset.rfl]
    have hd : S.disjSum (Finset.univ : Finset Q) \ (∅ : Finset X).disjSum Finset.univ =
        S.disjSum (∅ : Finset Q) := by
      ext q
      cases q <;> simp
    rw [ite_eq_left hs, hd, Finset.prod_disjSum, Finset.prod_empty, mul_one]
    congr 1
    let e := (disjSumSubtypeEquiv S (Finset.univ : Finset Q)).trans
      (Equiv.sumCongr (Equiv.refl S) (finsetUnivEquiv Q))
    apply WardSlots.det_submatrix_comp_equiv _ e.symm
    funext q
    cases q <;> rfl
  · intro T _ hT
    have hs : ¬ (∅ : Finset X).disjSum (Finset.univ : Finset Q) ⊆ S.disjSum T := by
      simpa only [Finset.subset_disjSum, Finset.toLeft_disjSum, Finset.toRight_disjSum,
        Finset.empty_subset, true_and, Finset.univ_subset_iff] using hT
    exact ite_eq_right hs
  · simp

private def selectedEquiv (S : Finset V) (J : Finset E) :
    SelectedSlot (S.disjSum J) ≃ S ⊕ (J × Bool) where
  toFun
    | ⟨⟨Sum.inl x, _⟩, h⟩ => Sum.inl ⟨x, by simpa using h⟩
    | ⟨⟨Sum.inr e, b⟩, h⟩ => Sum.inr (⟨e, by simpa using h⟩, b)
  invFun
    | Sum.inl x => ⟨⟨Sum.inl x.1, ()⟩, by simp⟩
    | Sum.inr (e, b) => ⟨⟨Sum.inr e.1, b⟩, by simp⟩
  left_inv := by
    rintro ⟨⟨x | e, b⟩, h⟩
    · change Unit at b
      cases b
      rfl
    · rfl
  right_inv := by rintro (x | ⟨e, b⟩) <;> rfl

private def edgeSlotVertex (G : Network V E) {J : Finset E} : J × Bool → V
  | (e, false) => G.src e.1
  | (e, true) => G.dst e.1

private def shiftSlotVertex (G : Network V E) (v : V) (J : Finset E) :
    (V ⊕ Unit) ⊕ (J × Bool) → V :=
  Sum.elim (WardVertex.probeSlotVertex v) (edgeSlotVertex G)

private def shiftSlotWeight (v : V) (z s : ℝ) (J : Finset E) :
    (V ⊕ Unit) ⊕ (J × Bool) → ℝ :=
  Sum.elim (WardVertex.probeSlotLoad v z s) (fun _ => 0)

private def forcedSlots (V : Type*) (J : Finset E) : List ((V ⊕ Unit) ⊕ (J × Bool)) :=
  (J.attach.toList.product [false, true]).map Sum.inr

omit [DecidableEq V] [Fintype V] in
private theorem forcedSlots_nodup (J : Finset E) : (forcedSlots V J).Nodup :=
  (J.attach.nodup_toList.product (by decide : [false, true].Nodup)).map Sum.inr_injective

omit [Fintype V] in
private theorem forcedSlots_toFinset [DecidableEq E] (J : Finset E) :
    (forcedSlots V J).toFinset =
      (∅ : Finset (V ⊕ Unit)).disjSum (Finset.univ : Finset (J × Bool)) := by
  ext q
  cases q with
  | inl x => simp [forcedSlots]
  | inr p =>
      rcases p with ⟨e, b⟩
      cases b <;> simp [forcedSlots]

omit [DecidableEq V] [Fintype V] in
private theorem forcedSlots_map (G : Network V E) (v : V) (J : Finset E) :
    ((forcedSlots V J).map (shiftSlotVertex G v J)).Perm
      (J.toList.flatMap (edgeVertices G)) := by
  classical
  have hp : (J.attach.toList.map Subtype.val).Perm J.toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq
      (J.attach.nodup_toList.map Subtype.val_injective) J.nodup_toList
    ext e
    simp
  refine List.Perm.trans ?_ (hp.flatMap (fun _ _ => List.Perm.refl _))
  apply List.Perm.of_eq
  simp only [forcedSlots, List.product, List.map_flatMap,
    List.map_cons, List.map_nil, List.flatMap_map]
  rfl

private theorem probe_slotLoad (G : Network V E) (v : V) (J : Finset E) (z s : ℝ) :
    slotLoad (shiftSlotVertex G v J) (shiftSlotWeight v z s J) =
      z • (1 : Matrix V V ℝ) + s • diagonalDirection v := by
  simp only [slotLoad, Fintype.sum_sum_type, shiftSlotVertex, shiftSlotWeight, Sum.elim_inl,
    Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero, WardVertex.probeSlotVertex,
    WardVertex.probeSlotLoad, Fintype.sum_unique]
  congr 1
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single x]
    · simp [diagonalDirection, Matrix.single]
    · intro i _ hi
      simp [diagonalDirection, Matrix.single, hi]
    · simp
  · have hz : (∑ i : V, z • diagonalDirection i : Matrix V V ℝ) x y = 0 := by
      simp only [Matrix.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = x
      · subst i
        simp [diagonalDirection, Matrix.single, h]
      · simp [diagonalDirection, Matrix.single, hi]
    simpa [Matrix.smul_apply, Matrix.one_apply_ne h] using hz

private def externalSlotsEquiv {P : Type*} (S : Finset V) (J : Finset E)
    (T : Finset Unit) (p : T ≃ P) :
    ((S.disjSum T) ⊕ (J × Bool)) ≃ SelectedSlot (S.disjSum J) ⊕ P :=
  (Equiv.sumCongr (disjSumSubtypeEquiv S T) (Equiv.refl _)).trans <|
    (Equiv.sumAssoc S T (J × Bool)).trans <|
    (Equiv.sumCongr (Equiv.refl S) (Equiv.sumComm T (J × Bool))).trans <|
    (Equiv.sumAssoc S (J × Bool) T).symm.trans <|
    Equiv.sumCongr (selectedEquiv S J).symm p

private theorem det_shiftSlots {P : Type*} [Fintype P] [DecidableEq P]
    (G : Network V E) [Fintype E] (K : Matrix V V ℝ)
    (v : V) (S : Finset V) (J : Finset E) (T : Finset Unit) (p : T ≃ P)
    (probe : P → V) (hp : ∀ t, probe (p t) = v) :
    (K.submatrix (shiftSlotVertex G v J ∘ Sum.map Subtype.val id)
      (shiftSlotVertex G v J ∘ Sum.map Subtype.val id) :
      Matrix ((S.disjSum T) ⊕ (J × Bool)) ((S.disjSum T) ⊕ (J × Bool)) ℝ).det =
      (K.submatrix (appendSlots G (J := S.disjSum J) probe) (appendSlots G probe)).det := by
  symm
  apply WardSlots.det_submatrix_comp_equiv _ (externalSlotsEquiv S J T p)
  funext q
  rcases q with (⟨x | t, h⟩ | ⟨e, b⟩)
  · rfl
  · exact hp ⟨t, by simpa using h⟩
  · cases b <;> rfl

private theorem sum_finset_unit (f : Finset Unit → ℝ) :
    (∑ T : Finset Unit, f T) = f ∅ + f {()} := by
  rw [show (Finset.univ : Finset (Finset Unit)) = {∅, {()}} by decide]
  simp

private def minor {P : Type*} [Fintype P] [DecidableEq P]
    (G : Network V E) [Fintype E] (K : Matrix V V ℝ) (S : Finset V) (J : Finset E)
    (probe : P → V) : ℝ :=
  (K.submatrix (appendSlots G (J := S.disjSum J) probe) (appendSlots G probe)).det

private theorem edgeDifferenceFold_shifted [Fintype E] (G : Network V E) (J : Finset E)
    (A : Matrix V V ℝ) (hA : IsUnit A.det) (v : V) (z s : ℝ) :
    edgeDifferenceFold G J.toList (fun B => B.det)
        (A + z • (1 : Matrix V V ℝ) + s • diagonalDirection v) =
      A.det * ∑ S : Finset V, z ^ S.card *
        (minor G A⁻¹ S J (fun x : Empty => x.elim) +
          s * minor G A⁻¹ S J (fun _ : Unit => v)) := by
  rw [edgeDifferenceFold, ← diagonalDifferenceFold_perm (forcedSlots_map G v J),
    add_assoc, ← probe_slotLoad G v J]
  rw [diagonalDifferenceFold_freeSlots _ _ (forcedSlots_nodup J) (forcedSlots_toFinset J) A hA,
    sum_finset_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  rw [sum_finset_unit]
  simp only [shiftSlotWeight, Sum.elim_inl, Finset.prod_disjSum, WardVertex.probeSlotLoad,
    Finset.prod_const, Finset.card_empty, pow_zero, Finset.card_singleton, pow_one, mul_one]
  rw [det_shiftSlots G A⁻¹ v S J ∅ (Equiv.equivOfIsEmpty _ Empty) (fun x => x.elim)
      (fun x => (Equiv.equivOfIsEmpty _ Empty x).elim),
    det_shiftSlots G A⁻¹ v S J {()} (Equiv.ofUnique _ Unit) (fun _ => v) (fun _ => rfl)]
  simp only [minor]
  ring

omit [DecidableEq V] in
private theorem numerator_split {P : Type*} [Fintype P] [DecidableEq P]
    [Fintype E] (G : Network V E) (w : E → ℝ) (z : ℝ) (K : Matrix V V ℝ) (probe : P → V) :
    numerator G w z Finset.univ K probe =
      ∑ J : Finset E, (∏ e ∈ J, (-z * w e)) *
        ∑ S : Finset V, z ^ S.card * minor G K S J probe := by
  rw [numerator, Finset.powerset_univ, sum_finset_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Finset.card_disjSum, pow_add, Finset.prod_disjSum, indexCoefficient,
    Finset.prod_const_one, one_mul, neg_mul, ← mul_neg, Finset.prod_mul_distrib,
    Finset.prod_const, minor]
  ring

omit [Fintype V] in
private theorem probeMatrix_add_edgeOffset [Fintype E] (G : Network V E)
    (w : E → ℝ) (o v : V) (z s : ℝ) :
    WardComponents.probeMatrix o v z s + edgeOffset G w Finset.univ =
      Pinned.pinnedLaplacian G w o + z • (1 : Matrix V V ℝ) + s • diagonalDirection v := by
  have hp : Pinned.pinMatrix (R := ℝ) o = Matrix.single o o 1 := by
    ext x y
    by_cases hx : o = x <;> by_cases hy : o = y <;>
      simp [Pinned.pinMatrix, Pinned.unitVector, Matrix.single, Matrix.vecMulVec, Pi.single_apply,
        hx, hy, eq_comm]
  simp only [WardComponents.probeMatrix, edgeOffset, MatrixFold.edgeLaplacian,
    Pinned.pinnedLaplacian, Pinned.weightedLaplacian, Pinned.bipole, Pinned.unitVector,
    hp, diagonalDirection]
  abel

/-- The operator-side equality for `lem:euler`, with the determinant
normalization justified by positive definiteness of the pinned Laplacian. -/
theorem operatorEvaluation [Fintype E] (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    WardPolynomial.OperatorEvaluation G w o := by
  intro v z s hz
  let A := Pinned.pinnedLaplacian G w o
  have hA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Pinned.pinnedLaplacian_posDef G w o hconn hw).isUnit
  rw [scaledForest_sum_powerset G w hz, Finset.powerset_univ, probeMatrix_add_edgeOffset]
  change (∑ J : Finset E, (∏ e ∈ J, (-z * w e)) *
    edgeDifferenceFold G J.toList (fun B => B.det)
      (A + z • (1 : Matrix V V ℝ) + s • diagonalDirection v)) = A.det *
    (numerator G w z Finset.univ A⁻¹ (fun x : Empty => x.elim) +
      s * numerator G w z Finset.univ A⁻¹ (fun _ : Unit => v))
  simp_rw [edgeDifferenceFold_shifted G _ A hA v z s]
  rw [numerator_split, numerator_split, Finset.mul_sum _ _ s, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  simp only [mul_add, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  ring

/-- The polynomial Ward identity on a positively weighted connected network. -/
theorem ward_polynomial [Fintype E] [Nonempty V]
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    Polynomial.C (ForestGrade.weightedTreeSum G w) * WardPolynomial.M G w o Finset.univ =
      (1 + Polynomial.X) * ForestGrade.normalizedForestPolynomial G w :=
  WardPolynomial.ward_polynomial G w o (operatorEvaluation G w o hconn hw)

/-- The polynomial probe identity at the pin. -/
theorem probe_polynomial_self [Fintype E] [Nonempty V]
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    Polynomial.C (ForestGrade.weightedTreeSum G w) *
        WardPolynomial.N G w o Finset.univ (fun _ : Unit => o) =
      ForestGrade.normalizedForestPolynomial G w :=
  WardPolynomial.probe_polynomial_self G w o (operatorEvaluation G w o hconn hw)

/-- The polynomial probe identity at the other endpoint of an edge from the pin. -/
theorem probe_polynomial_edge [Fintype E] [Nonempty V]
    (G : Network V E) (w : E → ℝ) (o : V) (f : E) (hf : G.src f = o)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    Polynomial.C (ForestGrade.weightedTreeSum G w) *
        WardPolynomial.N G w o Finset.univ (fun _ : Unit => G.dst f) =
      ForestGrade.normalizedForestPolynomial G w +
        WardComponents.strippedEdgeForestPolynomial G w f :=
  WardPolynomial.probe_polynomial_edge G w o f hf (operatorEvaluation G w o hconn hw)

end LargeFugacity.WardAssembly

end
