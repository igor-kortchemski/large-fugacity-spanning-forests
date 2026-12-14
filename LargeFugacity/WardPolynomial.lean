module

public import LargeFugacity.WardComponents
public import LargeFugacity.WardConstantTerm

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Ward and probe identities as polynomial identities

The minor sums are polynomials with real coefficients.  Evaluation is the
ring-homomorphism version of `WardConstantTerm.map_numerator`; no separate
mapping theorem for determinants or finite sums is needed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.WardPolynomial

open ForestCorrelations
open scoped Classical

universe u v w

variable {V : Type u} {E : Type v} {ι : Type w}
variable [Fintype V] [Fintype E] [DecidableEq V]

/-- The unnormalized exterior-minor polynomial `N_D(R)`, with the real
weights and pinned Green entries lifted by `Polynomial.C`. -/
def N [Fintype ι] [DecidableEq ι]
    (G : Network V E) (w : E → ℝ) (o : V) (D : Finset (V ⊕ E)) (R : ι → V) :
    Polynomial ℝ :=
  WardOperator.numerator G (fun e => Polynomial.C (w e)) Polynomial.X D
    ((Pinned.pinnedGreen G w o).map Polynomial.C) R

/-- The normalizing polynomial `M_D = N_D(∅)`. -/
def M (G : Network V E) (w : E → ℝ) (o : V) (D : Finset (V ⊕ E)) :
    Polynomial ℝ :=
  N G w o D (fun x : Empty => x.elim)

/-- Real evaluation of the lifted minor sum is the original real minor sum. -/
theorem eval_N [Fintype ι] [DecidableEq ι]
    (G : Network V E) (w : E → ℝ) (o : V) (D : Finset (V ⊕ E)) (R : ι → V)
    (z : ℝ) :
    (N G w o D R).eval z =
      WardOperator.numerator G w z D (Pinned.pinnedGreen G w o) R := by
  change (Polynomial.evalRingHom z)
    (WardOperator.numerator G (fun e => Polynomial.C (w e)) Polynomial.X D
      ((Pinned.pinnedGreen G w o).map Polynomial.C) R) = _
  rw [WardConstantTerm.map_numerator]
  have hK : ((Pinned.pinnedGreen G w o).map Polynomial.C).map
      (Polynomial.evalRingHom z) = Pinned.pinnedGreen G w o := by
    ext i j
    simp
  rw [hK]
  have hw : (⇑(Polynomial.evalRingHom z) : Polynomial ℝ → ℝ) ∘
      (fun e => Polynomial.C (w e)) = w := by
    funext e
    exact Polynomial.eval_C
  rw [hw, show (Polynomial.evalRingHom z) Polynomial.X = z from Polynomial.eval_X]

/-- Real evaluation of `M_D` is the generic real normalizer. -/
theorem eval_M (G : Network V E) (w : E → ℝ) (o : V) (D : Finset (V ⊕ E))
    (z : ℝ) :
    (M G w o D).eval z =
      WardOperator.constant G w z D (Pinned.pinnedGreen G w o) := by
  exact eval_N G w o D (fun x : Empty => x.elim) z

/-- The operator-side evaluation needed for Lemma 3.1.  It is an explicit
hypothesis here: at every nonzero real `z`, the all-label scaled forest
operator is `det A * (M + s N(v))`. -/
def OperatorEvaluation (G : Network V E) (w : E → ℝ) (o : V) : Prop :=
  ∀ (v : V) (z s : ℝ), z ≠ 0 →
    scaledForest G w z Finset.univ (WardComponents.probeMatrix o v z s) =
      (Pinned.pinnedLaplacian G w o).det *
        (WardOperator.constant G w z Finset.univ (Pinned.pinnedGreen G w o) +
          s * WardOperator.numerator G w z Finset.univ (Pinned.pinnedGreen G w o)
            (fun _ : Unit => v))

/-- Equality at every positive real `z` proves the unnormalized Ward
polynomial identity. -/
theorem det_mul_M (G : Network V E) (w : E → ℝ) (o : V)
    (hOperator : OperatorEvaluation G w o) :
    Polynomial.C (Pinned.pinnedLaplacian G w o).det * M G w o Finset.univ =
      (1 + Polynomial.X) * ForestGrade.normalizedForestPolynomial G w := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0 : ℝ)).mono
  intro z hz
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hOperator0 := hOperator o z 0 hz0
  rw [WardComponents.scaledForest_probe_self G w o z 0 hz0] at hOperator0
  change (Polynomial.C (Pinned.pinnedLaplacian G w o).det * M G w o Finset.univ).eval z =
    ((1 + Polynomial.X) * ForestGrade.normalizedForestPolynomial G w).eval z
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, eval_M, zero_mul, add_zero] using hOperator0.symm

/-- The determinant of the pinned Laplacian is the weighted spanning-tree
sum, obtained as the constant term of `det_mul_M`. -/
theorem det_pinnedLaplacian_eq_weightedTreeSum [Nonempty V]
    (G : Network V E) (w : E → ℝ) (o : V) (hOperator : OperatorEvaluation G w o) :
    (Pinned.pinnedLaplacian G w o).det = ForestGrade.weightedTreeSum G w := by
  have h := congrArg (Polynomial.eval 0) (det_mul_M G w o hOperator)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, add_zero, one_mul] at h
  rw [eval_M, WardConstantTerm.constant_zero, mul_one] at h
  rw [← Polynomial.coeff_zero_eq_eval_zero,
    ForestGrade.coeff_zero_normalizedForestPolynomial] at h
  exact h

/-- The unnormalized numerator at the pin is the normalized forest
polynomial, after multiplication by `det A`. -/
theorem det_mul_N_self (G : Network V E) (w : E → ℝ) (o : V)
    (hOperator : OperatorEvaluation G w o) :
    Polynomial.C (Pinned.pinnedLaplacian G w o).det *
        N G w o Finset.univ (fun _ : Unit => o) =
      ForestGrade.normalizedForestPolynomial G w := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0 : ℝ)).mono
  intro z hz
  have hz0 : z ≠ 0 := ne_of_gt hz
  have h0 := hOperator o z 0 hz0
  have h1 := hOperator o z 1 hz0
  rw [WardComponents.scaledForest_probe_self G w o z 0 hz0] at h0
  rw [WardComponents.scaledForest_probe_self G w o z 1 hz0] at h1
  simp only [zero_mul, add_zero, one_mul] at h0 h1
  change (Polynomial.C (Pinned.pinnedLaplacian G w o).det *
    N G w o Finset.univ (fun _ : Unit => o)).eval z =
      (ForestGrade.normalizedForestPolynomial G w).eval z
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_N]
  linear_combination h0 - h1

/-- The unnormalized numerator at the other endpoint of `f=o v` is `P+P_f`,
after multiplication by `det A`. -/
theorem det_mul_N_edge (G : Network V E) (w : E → ℝ) (o : V) (f : E)
    (hf : G.src f = o) (hOperator : OperatorEvaluation G w o) :
    Polynomial.C (Pinned.pinnedLaplacian G w o).det *
        N G w o Finset.univ (fun _ : Unit => G.dst f) =
      ForestGrade.normalizedForestPolynomial G w +
        WardComponents.strippedEdgeForestPolynomial G w f := by
  subst o
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0 : ℝ)).mono
  intro z hz
  have hz0 : z ≠ 0 := ne_of_gt hz
  have h0 := hOperator (G.src f) z 0 hz0
  have h1 := hOperator (G.dst f) z 1 hz0
  rw [WardComponents.scaledForest_probe_self G w (G.src f) z 0 hz0] at h0
  rw [WardComponents.scaledForest_probe_edge G w f z 1 hz0] at h1
  simp only [zero_mul, add_zero, one_mul] at h0 h1
  change (Polynomial.C (Pinned.pinnedLaplacian G w (G.src f)).det *
    N G w (G.src f) Finset.univ (fun _ : Unit => G.dst f)).eval z =
      (ForestGrade.normalizedForestPolynomial G w +
        WardComponents.strippedEdgeForestPolynomial G w f).eval z
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, eval_N]
  linear_combination h0 - h1

/-- The Ward identity `T M = (1+X)P` from `eq:ward`. -/
theorem ward_polynomial [Nonempty V] (G : Network V E) (w : E → ℝ) (o : V)
    (hOperator : OperatorEvaluation G w o) :
    Polynomial.C (ForestGrade.weightedTreeSum G w) * M G w o Finset.univ =
      (1 + Polynomial.X) * ForestGrade.normalizedForestPolynomial G w := by
  rw [← det_pinnedLaplacian_eq_weightedTreeSum G w o hOperator]
  exact det_mul_M G w o hOperator

/-- The pinned probe identity `T N(o) = P` from `eq:ward`. -/
theorem probe_polynomial_self [Nonempty V]
    (G : Network V E) (w : E → ℝ) (o : V) (hOperator : OperatorEvaluation G w o) :
    Polynomial.C (ForestGrade.weightedTreeSum G w) *
        N G w o Finset.univ (fun _ : Unit => o) =
      ForestGrade.normalizedForestPolynomial G w := by
  rw [← det_pinnedLaplacian_eq_weightedTreeSum G w o hOperator]
  exact det_mul_N_self G w o hOperator

/-- The edge probe identity `T N(v) = P+P_f` from `eq:probe`, for `f=o v`. -/
theorem probe_polynomial_edge [Nonempty V]
    (G : Network V E) (w : E → ℝ) (o : V) (f : E) (hf : G.src f = o)
    (hOperator : OperatorEvaluation G w o) :
    Polynomial.C (ForestGrade.weightedTreeSum G w) *
        N G w o Finset.univ (fun _ : Unit => G.dst f) =
      ForestGrade.normalizedForestPolynomial G w +
        WardComponents.strippedEdgeForestPolynomial G w f := by
  rw [← det_pinnedLaplacian_eq_weightedTreeSum G w o hOperator]
  exact det_mul_N_edge G w o f hf hOperator

end LargeFugacity.WardPolynomial

end
