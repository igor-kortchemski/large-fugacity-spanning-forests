module

public import LargeFugacity.Scaling
public import LargeFugacity.DiagonalMinor
public import LargeFugacity.Pinned
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Ring

/-!
# The operator half of the forest expansion

An index of type `V ⊕ E` has one dependent slot at a vertex and two dependent
slots at an edge.  The numerator below keeps these slots dependent on the
selected finite set of indices.  Appending an external slot map is the formal
version of passing from `R_J` to `(R_J,R)` in `eq:M` and `eq:F`.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.WardOperator

open ForestCorrelations ForestCorrelations.MatrixFold
open scoped Classical

universe u v w r

variable {V : Type u} {E : Type v} {ι : Type w} {α : Type r}

/-- One slot for a vertex index and two slots for an edge index. -/
def IndexSlot : V ⊕ E → Type
  | Sum.inl _ => Unit
  | Sum.inr _ => Bool

instance indexSlotFintype (i : V ⊕ E) : Fintype (IndexSlot i) := by
  cases i <;> dsimp [IndexSlot] <;> infer_instance

instance indexSlotDecidableEq (i : V ⊕ E) : DecidableEq (IndexSlot i) := by
  cases i <;> dsimp [IndexSlot] <;> infer_instance

/-- The type of all slots, before restricting to a selected set of indices. -/
def Slot (V : Type u) (E : Type v) := Σ i : V ⊕ E, IndexSlot i

/-- The slots belonging to indices in `J`. -/
def SelectedSlot (J : Finset (V ⊕ E)) := {q : Slot V E // q.1 ∈ J}

noncomputable instance selectedSlotFintype [Fintype V] [Fintype E] (J : Finset (V ⊕ E)) :
    Fintype (SelectedSlot J) := by
  unfold SelectedSlot Slot
  infer_instance

instance selectedSlotDecidableEq (J : Finset (V ⊕ E)) : DecidableEq (SelectedSlot J) := by
  unfold SelectedSlot Slot
  infer_instance

/-- The vertex occupying a dependent slot. -/
def slotVertex (G : Network V E) : Slot V E → V
  | ⟨Sum.inl x, _⟩ => x
  | ⟨Sum.inr e, false⟩ => G.src e
  | ⟨Sum.inr e, true⟩ => G.dst e

/-- The slot map for `(R_J,R)`, with selected slots before external slots. -/
def appendSlots (G : Network V E) {J : Finset (V ⊕ E)} (R : ι → V) :
    SelectedSlot J ⊕ ι → V
  | Sum.inl q => slotVertex G q.1
  | Sum.inr x => R x

/-- The coefficient `a_i`: one at a vertex and minus the weight at an edge. -/
def indexCoefficient [CommRing α] (w : E → α) : V ⊕ E → α
  | Sum.inl _ => 1
  | Sum.inr e => -w e

/-- The unnormalized numerator `N_D(R)` from `eq:F`. -/
def numerator [CommRing α] [Fintype V] [Fintype E] [Fintype ι] [DecidableEq ι]
    (G : Network V E) (w : E → α) (z : α)
    (D : Finset (V ⊕ E)) (K : Matrix V V α) (R : ι → V) : α :=
  ∑ J ∈ D.powerset, z ^ J.card * (∏ i ∈ J, indexCoefficient w i) *
    ((K.submatrix (appendSlots G (J := J) R) (appendSlots G (J := J) R) :
      Matrix (SelectedSlot J ⊕ ι) (SelectedSlot J ⊕ ι) α).det)

/-- `M_D`, represented by an empty external slot type. -/
def constant [CommRing α] [Fintype V] [Fintype E]
    (G : Network V E) (w : E → α) (z : α)
    (D : Finset (V ⊕ E)) (K : Matrix V V α) : α :=
  numerator G w z D K (fun x : Empty => x.elim)

/-- The numerator with one external slot at `x`. -/
def probe [CommRing α] [Fintype V] [Fintype E]
    (G : Network V E) (w : E → α) (z : α)
    (D : Finset (V ⊕ E)) (K : Matrix V V α) (x : V) : α :=
  numerator G w z D K (fun _ : Unit => x)

/-- Expansion of `det(I + diag(t)C)` into principal minors. -/
theorem det_one_add_diagonal_mul_eq_sum [CommRing α] [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι α) (t : ι → α) :
    (1 + Matrix.diagonal t * C).det =
      ∑ S : Finset ι, (∏ i ∈ S, t i) *
        (C.submatrix (Subtype.val : S → ι) Subtype.val).det := by
  let D := Matrix.detRowAlternating (R := α) (n := ι)
  change D ((1 : Matrix ι ι α) + Matrix.diagonal t * C) = _
  rw [add_comm]
  change D (fun i => (Matrix.diagonal t * C) i + (1 : Matrix ι ι α) i) = _
  conv_lhs => rw [show (fun i => (Matrix.diagonal t * C) i + (1 : Matrix ι ι α) i) =
      (fun i => (Matrix.diagonal t * C) i) + (fun i => (1 : Matrix ι ι α) i) from rfl]
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro S _
  let C' : Matrix ι ι α := fun i => t i • C i
  have hrows : (S.piecewise (fun i => (Matrix.diagonal t * C) i)
      (fun i => (1 : Matrix ι ι α) i) : Matrix ι ι α) =
      S.piecewise C'.row (fun i => (1 : Matrix ι ι α) i) := by
    ext i j
    by_cases hi : i ∈ S
    · simp only [Finset.piecewise, hi, ↓reduceIte, Matrix.diagonal_mul]
      change t i * C i j = t i * C i j
      rfl
    · simp [Finset.piecewise, hi]
  change D (S.piecewise (fun i => (Matrix.diagonal t * C) i)
    (fun i => (1 : Matrix ι ι α) i)) = _
  rw [hrows]
  change (Matrix.of (S.piecewise C'.row
    (1 : Matrix ι ι α).row)).det = _
  rw [Matrix.det_piecewise_one_eq_submatrix_det C' S]
  change (Matrix.of fun (i : S) (j : S) => t i.1 * C i.1 j.1).det = _
  rw [← Finset.prod_attach]
  simpa only [Matrix.of_apply, Matrix.submatrix_apply, Finset.univ_eq_attach] using
    Matrix.det_mul_column (fun i : S => t i.1)
      (C.submatrix (Subtype.val : S → ι) Subtype.val)

end LargeFugacity.WardOperator

end
