module

public import LargeFugacity.WardSlots
public import LargeFugacity.Scaling
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The all-edge expansion of the scaled forest operator

A selected edge contributes one factor `-z * w e` and the two diagonal
differences at its endpoints.  The finite-list formulation keeps repetitions
and may be reordered freely.  Every label, selected or not, contributes its
weighted Laplacian to the final matrix translation.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.WardEdgeFold

open ForestCorrelations ForestCorrelations.MatrixFold
open scoped Classical BigOperators

universe u v

variable {V : Type u} {E : Type v} [DecidableEq V]

/-- One finite difference in a diagonal direction. -/
def diagonalDifference (x : V) (f : Matrix V V ℝ → ℝ) : Matrix V V ℝ → ℝ :=
  fun A => f (A + diagonalDirection x) - f A

@[simp] theorem diagonalDifference_apply (x : V) (f : Matrix V V ℝ → ℝ)
    (A : Matrix V V ℝ) :
    diagonalDifference x f A = f (A + diagonalDirection x) - f A := rfl

/-- A mixed diagonal difference is the composition of its two diagonal
finite differences. -/
theorem diagonalDifference_pair (x y : V) (f : Matrix V V ℝ → ℝ) :
    diagonalDifference x (diagonalDifference y f) = mixedDiagonalDifference x y f := by
  funext A
  simp only [diagonalDifference, mixedDiagonalDifference]
  abel

/-- Diagonal differences commute, including when their endpoints coincide. -/
theorem diagonalDifference_comm (x y : V) (f : Matrix V V ℝ → ℝ) :
    diagonalDifference x (diagonalDifference y f) =
      diagonalDifference y (diagonalDifference x f) := by
  funext A
  simp only [diagonalDifference]
  rw [show A + diagonalDirection x + diagonalDirection y =
    A + diagonalDirection y + diagonalDirection x by abel]
  abel

/-- Ordered composition of diagonal finite differences. -/
def diagonalDifferenceFold (xs : List V) (f : Matrix V V ℝ → ℝ) :
    Matrix V V ℝ → ℝ :=
  xs.foldr (fun x g => diagonalDifference x g) f

@[simp] theorem diagonalDifferenceFold_nil (f : Matrix V V ℝ → ℝ) :
    diagonalDifferenceFold [] f = f := rfl

@[simp] theorem diagonalDifferenceFold_cons (x : V) (xs : List V)
    (f : Matrix V V ℝ → ℝ) :
    diagonalDifferenceFold (x :: xs) f =
      diagonalDifference x (diagonalDifferenceFold xs f) := rfl

/-- The list of diagonal differences may be reordered without discarding any
repeated endpoint. -/
theorem diagonalDifferenceFold_perm {xs ys : List V} (h : xs.Perm ys)
    (f : Matrix V V ℝ → ℝ) :
    diagonalDifferenceFold xs f = diagonalDifferenceFold ys f := by
  let _ : LeftCommutative (fun x (g : Matrix V V ℝ → ℝ) => diagonalDifference x g) :=
    ⟨fun x y g => diagonalDifference_comm x y g⟩
  exact h.foldr_eq f

/-- The two endpoint slots associated with one selected edge. -/
def edgeVertices (G : Network V E) (e : E) : List V := [G.src e, G.dst e]

/-- The diagonal-difference fold associated with a list of selected edges.
Every edge contributes exactly two entries; duplicated labels and repeated
endpoints remain in the flattened list. -/
def edgeDifferenceFold (G : Network V E) (es : List E)
    (f : Matrix V V ℝ → ℝ) : Matrix V V ℝ → ℝ :=
  diagonalDifferenceFold (es.flatMap (edgeVertices G)) f

@[simp] theorem edgeDifferenceFold_nil (G : Network V E)
    (f : Matrix V V ℝ → ℝ) : edgeDifferenceFold G [] f = f := rfl

@[simp] theorem edgeDifferenceFold_cons (G : Network V E) (e : E) (es : List E)
    (f : Matrix V V ℝ → ℝ) :
    edgeDifferenceFold G (e :: es) f =
      mixedDiagonalDifference (G.src e) (G.dst e) (edgeDifferenceFold G es f) := by
  exact diagonalDifference_pair (G.src e) (G.dst e) (edgeDifferenceFold G es f)

/-- Reordering selected edges does not change their difference fold. -/
theorem edgeDifferenceFold_perm (G : Network V E) {es fs : List E}
    (h : es.Perm fs) (f : Matrix V V ℝ → ℝ) :
    edgeDifferenceFold G es f = edgeDifferenceFold G fs f := by
  apply diagonalDifferenceFold_perm (h.flatMap (fun _ _ => List.Perm.refl _)) f

/-- The weighted Laplacian translation contributed by all labels. -/
def edgeOffset (G : Network V E) (w : E → ℝ) (L : Finset E) : Matrix V V ℝ :=
  ∑ e ∈ L, w e • MatrixFold.edgeLaplacian (G.src e) (G.dst e)

@[simp] theorem edgeOffset_empty (G : Network V E) (w : E → ℝ) :
    edgeOffset G w ∅ = 0 := by simp [edgeOffset]

@[simp] theorem edgeOffset_insert (G : Network V E) (w : E → ℝ)
    {L : Finset E} {e : E} (he : e ∉ L) :
    edgeOffset G w (insert e L) =
      w e • MatrixFold.edgeLaplacian (G.src e) (G.dst e) + edgeOffset G w L := by
  simp [edgeOffset, Finset.sum_insert he]

/-- Finite weighted sums pass through a mixed diagonal difference. -/
theorem mixedDiagonalDifference_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → Matrix V V ℝ → ℝ) (x y : V) (A : Matrix V V ℝ) :
    mixedDiagonalDifference x y (fun B => ∑ j ∈ s, c j * f j B) A =
      ∑ j ∈ s, c j * mixedDiagonalDifference x y (f j) A := by
  classical
  simp only [mixedDiagonalDifference, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The insertion partition from `WardSlots.sum_powerset_insert`, stated
here for an arbitrary edge-label type. -/
private theorem sum_powerset_insert {α : Type*} [AddCommMonoid α] [DecidableEq E]
    (L : Finset E) {e : E} (he : e ∉ L) (f : Finset E → α) :
    ∑ J ∈ (insert e L).powerset, f J =
      (∑ J ∈ L.powerset, f J) + ∑ J ∈ L.powerset, f (insert e J) := by
  let κ : E ⊕ Empty → E := Sum.elim id Empty.elim
  let F : Finset (E ⊕ Empty) → α := fun K => f (K.image κ)
  have hpow (M : Finset E) (H : Finset (E ⊕ Empty) → α) :
      ∑ K ∈ (M.image (Sum.inl : E → E ⊕ Empty)).powerset, H K =
        ∑ J ∈ M.powerset, H (J.image Sum.inl) := by
    rw [Finset.powerset_image, Finset.sum_image]
    intro A hA B hB hAB
    exact Finset.image_injective Sum.inl_injective hAB
  have he' : (Sum.inl e : E ⊕ Empty) ∉ L.image Sum.inl := by simpa using he
  have h := WardSlots.sum_powerset_insert (V := E) (E := Empty)
    (D := L.image (Sum.inl : E → E ⊕ Empty)) he' F
  simp only [← Finset.image_insert] at h
  rw [hpow, hpow, hpow] at h
  simpa [F, κ, Finset.image_image] using h

/-- **Structural edge expansion of `scaledForest`.**  The sum is over subsets
of selected edges.  A subset `J` contributes the product of `-z * w e` and
the iterated endpoint differences of the determinant, evaluated after the
Laplacian translation by *every* edge of `L`. -/
theorem scaledForest_sum_powerset [Fintype V] (G : Network V E) (w : E → ℝ) {z : ℝ}
    (hz : z ≠ 0) (L : Finset E) (B : Matrix V V ℝ) :
    scaledForest G w z L B =
      ∑ J ∈ L.powerset, (∏ e ∈ J, (-z * w e)) *
        edgeDifferenceFold G J.toList (fun A : Matrix V V ℝ => A.det)
          (B + edgeOffset G w L) := by
  classical
  induction L using Finset.induction_on generalizing B with
  | empty =>
      simp [scaledForest_empty G w z hz]
  | @insert e L he ih =>
      let C := B + w e • MatrixFold.edgeLaplacian (G.src e) (G.dst e)
      let d : Finset E → Matrix V V ℝ → ℝ := fun J =>
        edgeDifferenceFold G J.toList (fun A : Matrix V V ℝ => A.det)
      let c : Finset E → ℝ := fun J => ∏ a ∈ J, (-z * w a)
      have hfun : scaledForest G w z L = fun A =>
          ∑ J ∈ L.powerset, c J * matrixTranslate (edgeOffset G w L) (d J) A := by
        funext A
        simpa only [c, d, matrixTranslate] using ih A
      have hC : C + edgeOffset G w L = B + edgeOffset G w (insert e L) := by
        simp [C, edgeOffset_insert G w he, add_assoc]
      have hrec : scaledForest G w z (insert e L) B = scaledForest G w z L C - z * w e *
          mixedDiagonalDifference (G.src e) (G.dst e) (scaledForest G w z L) C := by
        exact scaledForest_insert G w z hz L e he B
      rw [hrec]
      rw [hfun, mixedDiagonalDifference_sum]
      have hsecond :
          (∑ J ∈ L.powerset, c J *
              mixedDiagonalDifference (G.src e) (G.dst e)
                (matrixTranslate (edgeOffset G w L) (d J)) C) =
            ∑ J ∈ L.powerset, c J * matrixTranslate (edgeOffset G w L)
              (mixedDiagonalDifference (G.src e) (G.dst e) (d J)) C := by
        apply Finset.sum_congr rfl
        intro J hJ
        rw [matrixTranslate_mixedDiagonalDifference]
      rw [hsecond]
      change (∑ J ∈ L.powerset, c J * matrixTranslate (edgeOffset G w L) (d J) C) -
        z * w e * (∑ J ∈ L.powerset, c J * matrixTranslate (edgeOffset G w L)
          (mixedDiagonalDifference (G.src e) (G.dst e) (d J)) C) = _
      calc
        (∑ J ∈ L.powerset, c J * matrixTranslate (edgeOffset G w L) (d J) C) -
              z * w e * ∑ J ∈ L.powerset, c J *
                matrixTranslate (edgeOffset G w L)
                  (mixedDiagonalDifference (G.src e) (G.dst e) (d J)) C =
            (∑ J ∈ L.powerset, c J * matrixTranslate (edgeOffset G w L) (d J) C) +
              ∑ J ∈ L.powerset, (-z * w e) * (c J *
                matrixTranslate (edgeOffset G w L)
                  (mixedDiagonalDifference (G.src e) (G.dst e) (d J)) C) := by
            rw [← Finset.mul_sum]
            ring
        _ = (∑ J ∈ L.powerset, c J * d J (B + edgeOffset G w (insert e L))) +
              ∑ J ∈ L.powerset, c (insert e J) * d (insert e J)
                (B + edgeOffset G w (insert e L)) := by
            have hCold :
                (∑ J ∈ L.powerset, c J * matrixTranslate (edgeOffset G w L) (d J) C) =
                  ∑ J ∈ L.powerset, c J * d J (B + edgeOffset G w (insert e L)) := by
              simp only [matrixTranslate, hC]
            rw [hCold]
            congr 1
            apply Finset.sum_congr rfl
            intro J hJ
            have heJ : e ∉ J := Finset.notMem_of_mem_powerset_of_notMem hJ he
            change (-z * w e) * (c J * matrixTranslate (edgeOffset G w L)
              (mixedDiagonalDifference (G.src e) (G.dst e) (d J)) C) =
                (∏ a ∈ insert e J, (-z * w a)) * d (insert e J)
                  (B + edgeOffset G w (insert e L))
            rw [Finset.prod_insert heJ]
            change (-z * w e) * (c J *
              mixedDiagonalDifference (G.src e) (G.dst e) (d J) (C + edgeOffset G w L)) = _
            rw [hC]
            have hfold := edgeDifferenceFold_perm G (Finset.toList_insert heJ)
              (fun A : Matrix V V ℝ => A.det)
            change _ = (-z * w e) * c J * d (insert e J) (B + edgeOffset G w (insert e L))
            rw [show d (insert e J) =
              mixedDiagonalDifference (G.src e) (G.dst e) (d J) by
                exact hfold.trans (edgeDifferenceFold_cons G e J.toList _)]
            ring
        _ = ∑ J ∈ (insert e L).powerset, (∏ a ∈ J, (-z * w a)) *
              edgeDifferenceFold G J.toList (fun A : Matrix V V ℝ => A.det)
                (B + edgeOffset G w (insert e L)) := by
            rw [sum_powerset_insert L he]

end LargeFugacity.WardEdgeFold

end
