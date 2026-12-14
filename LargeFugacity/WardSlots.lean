module

public import LargeFugacity.WardOperator
import Mathlib.Tactic.Ring

/-!
# Inserting an index into the Ward slot expansion

For `j ∉ D`, the powerset of `insert j D` partitions into subsets avoiding
`j` and subsets containing it.  The corresponding dependent slot types are
reassociated by an explicit equivalence which commutes with the vertex map.
This gives the insertion recurrence for the unnormalized numerator in `eq:F`,
without any injectivity assumption on the external vertex list.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.WardSlots

open ForestCorrelations
open LargeFugacity.WardOperator
open scoped Classical

universe u v w r

variable {V : Type u} {E : Type v} {ι : Type w} {α : Type r}

/-- The partition of subsets used when one fresh index is inserted. -/
theorem sum_powerset_insert [AddCommMonoid α] [DecidableEq (V ⊕ E)]
    (D : Finset (V ⊕ E)) {j : V ⊕ E} (hj : j ∉ D)
    (f : Finset (V ⊕ E) → α) :
    ∑ J ∈ (insert j D).powerset, f J =
      (∑ J ∈ D.powerset, f J) + ∑ J ∈ D.powerset, f (insert j J) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    intro J hJ K hK hJK
    have hJj : j ∉ J := Finset.notMem_of_mem_powerset_of_notMem hJ hj
    have hKj : j ∉ K := Finset.notMem_of_mem_powerset_of_notMem hK hj
    have h := congrArg (fun L => L.erase j) hJK
    simpa only [Finset.erase_insert hJj, Finset.erase_insert hKj] using h
  · apply Finset.disjoint_left.mpr
    intro J hJ hJimage
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hJimage
    exact Finset.notMem_of_mem_powerset_of_notMem hJ hj (Finset.mem_insert_self j K)

/-- Separate the slots at `j` from those in `J`, on the left. -/
def selectedSlotInsertEquiv [DecidableEq (V ⊕ E)] {J : Finset (V ⊕ E)}
    {j : V ⊕ E} (hj : j ∉ J) :
    SelectedSlot (insert j J) ≃ IndexSlot j ⊕ SelectedSlot J where
  toFun q :=
    if h : q.1.1 = j then Sum.inl (h ▸ q.1.2)
    else Sum.inr ⟨q.1, (Finset.mem_insert.mp q.2).resolve_left h⟩
  invFun
    | Sum.inl q => ⟨⟨j, q⟩, Finset.mem_insert_self j J⟩
    | Sum.inr q => ⟨q.1, Finset.mem_insert_of_mem q.2⟩
  left_inv q := by
    obtain ⟨⟨i, s⟩, hi⟩ := q
    by_cases h : i = j
    · subst j
      simp
      apply Subtype.ext
      rfl
    · simp [h]
      apply Subtype.ext
      rfl
  right_inv q := by
    cases q with
    | inl q => simp
    | inr q =>
        have h : q.1.1 ≠ j := by
          intro h
          subst j
          exact hj q.2
        simp only [h, ↓reduceDIte]
        rfl

/-- Reassociate `(slots of J∪{j}, R)` as `(slots of J, (slots of j, R))`. -/
def insertSlotsEquiv [DecidableEq (V ⊕ E)] {J : Finset (V ⊕ E)}
    {j : V ⊕ E} (hj : j ∉ J) :
    SelectedSlot (insert j J) ⊕ ι ≃ SelectedSlot J ⊕ (IndexSlot j ⊕ ι) :=
  (Equiv.sumCongr (selectedSlotInsertEquiv hj) (Equiv.refl ι)).trans
    ((Equiv.sumCongr (Equiv.sumComm (IndexSlot j) (SelectedSlot J))
      (Equiv.refl ι)).trans (Equiv.sumAssoc (SelectedSlot J) (IndexSlot j) ι))

/-- The inserted slots, followed by an external slot map. -/
def prependIndexSlots (G : Network V E) (j : V ⊕ E) (R : ι → V) :
    IndexSlot j ⊕ ι → V
  | Sum.inl q => slotVertex G ⟨j, q⟩
  | Sum.inr x => R x

/-- The slot reassociation preserves every projected vertex. -/
theorem appendSlots_comp_insertSlotsEquiv (G : Network V E) [DecidableEq (V ⊕ E)]
    {J : Finset (V ⊕ E)} {j : V ⊕ E} (hj : j ∉ J) (R : ι → V) :
    appendSlots G (J := insert j J) R ∘ (insertSlotsEquiv (ι := ι) hj).symm =
      appendSlots G (J := J) (prependIndexSlots G j R) := by
  funext q
  cases q with
  | inl q =>
      obtain ⟨⟨i, s⟩, hi⟩ := q
      have h : i ≠ j := by
        intro h
        subst j
        exact hj hi
      simp [insertSlotsEquiv, selectedSlotInsertEquiv, Equiv.sumAssoc, appendSlots]
      rfl
  | inr q =>
      cases q with
      | inl s => rfl
      | inr x => rfl

/-- Determinants are invariant under simultaneous reindexing of slot maps. -/
theorem det_submatrix_comp_equiv [CommRing α] {m n : Type*}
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

/-- Determinants are unchanged by inserted-slot reassociation, including when
some projected vertices coincide. -/
theorem det_insertSlots [CommRing α] [Fintype V] [Fintype E]
    [Fintype ι] [DecidableEq ι] (G : Network V E)
    {J : Finset (V ⊕ E)} {j : V ⊕ E} (hj : j ∉ J) (K : Matrix V V α) (R : ι → V) :
    ((K.submatrix (appendSlots G (J := insert j J) R)
      (appendSlots G (J := insert j J) R) :
      Matrix (SelectedSlot (insert j J) ⊕ ι) (SelectedSlot (insert j J) ⊕ ι) α).det) =
    ((K.submatrix (appendSlots G (J := J) (prependIndexSlots G j R))
      (appendSlots G (J := J) (prependIndexSlots G j R)) :
      Matrix (SelectedSlot J ⊕ (IndexSlot j ⊕ ι))
        (SelectedSlot J ⊕ (IndexSlot j ⊕ ι)) α).det) :=
  det_submatrix_comp_equiv K (insertSlotsEquiv hj).symm _ _
    (appendSlots_comp_insertSlotsEquiv G hj R)

/-- The numerator does not depend on the parametrization of the external slots. -/
theorem numerator_comp_equiv [CommRing α] [Fintype V] [Fintype E]
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (G : Network V E) (w : E → α) (z : α) (D : Finset (V ⊕ E))
    (K : Matrix V V α) (e : m ≃ n) (S : n → V) (R : m → V)
    (h : S ∘ e = R) :
    numerator G w z D K S = numerator G w z D K R := by
  unfold numerator
  apply Finset.sum_congr rfl
  intro J _
  apply congrArg (fun t : α => z ^ J.card * (∏ i ∈ J, indexCoefficient w i) * t)
  apply det_submatrix_comp_equiv K (Equiv.sumCongr (Equiv.refl (SelectedSlot J)) e)
  funext q
  cases q with
  | inl q => rfl
  | inr x => exact congrFun h x

/-- Insertion recurrence for `N_D(R)`, with the scalar `z*a_j`
multiplying the numerator on `(R_j,R)`. -/
theorem numerator_insert [CommRing α] [Fintype V] [Fintype E]
    [Fintype ι] [DecidableEq ι] (G : Network V E) (w : E → α) (z : α)
    {D : Finset (V ⊕ E)} {j : V ⊕ E} (hj : j ∉ D)
    (K : Matrix V V α) (R : ι → V) :
    numerator G w z (insert j D) K R = numerator G w z D K R +
      z * indexCoefficient w j * numerator G w z D K (prependIndexSlots G j R) := by
  unfold numerator
  rw [sum_powerset_insert D hj]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro J hJ
  have hJj : j ∉ J := Finset.notMem_of_mem_powerset_of_notMem hJ hj
  rw [Finset.card_insert_of_notMem hJj, Finset.prod_insert hJj,
    det_insertSlots G hJj K R]
  rw [pow_succ]
  ring

/-- The `M` form: the added index contributes `z*a_j*N_D(R_j)` when the
original external list is empty. -/
theorem constant_insert [CommRing α] [Fintype V] [Fintype E]
    (G : Network V E) (w : E → α) (z : α)
    {D : Finset (V ⊕ E)} {j : V ⊕ E} (hj : j ∉ D) (K : Matrix V V α) :
    constant G w z (insert j D) K = constant G w z D K +
      z * indexCoefficient w j *
        numerator G w z D K (fun q : IndexSlot j => slotVertex G ⟨j, q⟩) := by
  have hvertex : (fun q : IndexSlot j => slotVertex G ⟨j, q⟩) ∘
      Equiv.sumEmpty (IndexSlot j) Empty =
      prependIndexSlots G j (fun x : Empty => x.elim) := by
    funext q
    cases q with
    | inl q => rfl
    | inr x => exact x.elim
  have hnum := numerator_comp_equiv G w z D K (Equiv.sumEmpty (IndexSlot j) Empty)
    (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)
    (prependIndexSlots G j (fun x : Empty => x.elim)) hvertex
  unfold constant
  rw [numerator_insert G w z hj K (fun x : Empty => x.elim), ← hnum]

/-- The insertion recurrence written with the source-level union `D∪{j}`. -/
theorem numerator_union_singleton [CommRing α] [Fintype V] [Fintype E]
    [Fintype ι] [DecidableEq ι] (G : Network V E) (w : E → α) (z : α)
    {D : Finset (V ⊕ E)} {j : V ⊕ E} (hj : j ∉ D)
    (K : Matrix V V α) (R : ι → V) :
    numerator G w z (D ∪ {j}) K R = numerator G w z D K R +
      z * indexCoefficient w j * numerator G w z D K (prependIndexSlots G j R) := by
  rw [Finset.union_singleton]
  exact numerator_insert G w z hj K R

/-- The `M` recurrence written with the source-level union `D∪{j}`. -/
theorem constant_union_singleton [CommRing α] [Fintype V] [Fintype E]
    (G : Network V E) (w : E → α) (z : α)
    {D : Finset (V ⊕ E)} {j : V ⊕ E} (hj : j ∉ D) (K : Matrix V V α) :
    constant G w z (D ∪ {j}) K = constant G w z D K +
      z * indexCoefficient w j *
        numerator G w z D K (fun q : IndexSlot j => slotVertex G ⟨j, q⟩) := by
  rw [Finset.union_singleton]
  exact constant_insert G w z hj K

end LargeFugacity.WardSlots

end
