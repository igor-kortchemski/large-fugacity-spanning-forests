module

public import LargeFugacity.ForestReflection
public import LargeFugacity.Roadmap
public import LargeFugacity.AsymptoticRemainder
import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The normalized covariance bridge

This module identifies the reflected Rayleigh numerator with the four-sector
Rayleigh determinant and clears the fixed reflection powers.  Polynomial
`divX` tails then put the first surviving numerator grade and the normalized
denominator in the form required by `AsymptoticRemainder`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Classical

namespace LargeFugacity.CovarianceBridge

open ForestCorrelations Polynomial Filter Asymptotics
open LargeFugacity LargeFugacity.ForestReflection LargeFugacity.ForestGrade

universe u v

variable {V : Type u} {E : Type v}
variable {V₀ E₀ : Type}

private theorem weightDerivative_eval_one_eq_sectors [Fintype E]
    (G : Network V E) (u : E → ℝ) {e f : E} (hef : e ≠ f) :
    let unit := Function.update (Function.update u e 1) f 1
    (fugacityPartitionWeightDerivative G u e).eval 1 =
      mass G unit (fun F => e ∈ F ∧ f ∉ F) +
        u f * mass G unit (fun F => e ∈ F ∧ f ∈ F) := by
  dsimp only
  let unit := Function.update (Function.update u e 1) f 1
  let v := Function.update u e 1
  have hv : Function.update unit f (u f) = v := by
    simp [unit, v, Function.update_of_ne hef.symm]
  rw [fugacityPartitionWeightDerivative_eval_one]
  change mass G v (fun F => e ∈ F) = _
  obtain ⟨-, he, -⟩ := two_label_sector_masses G v e f
  rw [he]
  have hnot := mass_update_of_notMem G unit f (u f)
    (fun F => e ∈ F ∧ f ∉ F) (fun _ h => h.2)
  have hmem := mass_update_of_mem G unit f (u f)
    (fun F => e ∈ F ∧ f ∈ F) (fun _ h => h.2)
  rw [hv] at hnot hmem
  rw [hnot, hmem]
  simp [unit]

/-- At weight one, the full Rayleigh numerator is the four-sector determinant
`BC - AD`. -/
theorem cernayPolynomial_eval_one_eq_rayleigh [Fintype E]
    (G : Network V E) (u : E → ℝ) {e f : E} (hef : e ≠ f) :
    let unit := Function.update (Function.update u e 1) f 1
    let A := mass G unit (fun F => e ∉ F ∧ f ∉ F)
    let B := mass G unit (fun F => e ∈ F ∧ f ∉ F)
    let C := mass G unit (fun F => e ∉ F ∧ f ∈ F)
    let D := mass G unit (fun F => e ∈ F ∧ f ∈ F)
    (cernayPolynomial G u e f).eval 1 = B * C - A * D := by
  dsimp only
  let unit := Function.update (Function.update u e 1) f 1
  let A := mass G unit (fun F => e ∉ F ∧ f ∉ F)
  let B := mass G unit (fun F => e ∈ F ∧ f ∉ F)
  let C := mass G unit (fun F => e ∉ F ∧ f ∈ F)
  let D := mass G unit (fun F => e ∈ F ∧ f ∈ F)
  change (cernayPolynomial G u e f).eval 1 = B * C - A * D
  have he := weightDerivative_eval_one_eq_sectors G u hef
  have hf' := weightDerivative_eval_one_eq_sectors G u hef.symm
  dsimp only at he hf'
  have hcomm : Function.update (Function.update u f 1) e 1 = unit := by
    exact (Function.update_comm hef 1 1 u).symm
  rw [hcomm] at hf'
  have hC : mass G unit (fun F => f ∈ F ∧ e ∉ F) = C :=
    mass_congr G unit _ _ fun _ _ => by tauto
  have hD : mass G unit (fun F => f ∈ F ∧ e ∈ F) = D :=
    mass_congr G unit _ _ fun _ _ => by tauto
  rw [hC, hD] at hf'
  have hZ := two_label_partition_function G u hef (u e) (u f)
  simp only [Function.update_eq_self] at hZ
  have hbase : (fugacityPartitionPolynomial G u).eval 1 =
      mass G u (fun _ => True) := by
    simpa using fugacityPartitionPolynomial_eval G u 1
  have hdouble := fugacityPartitionWeightDoubleDerivative_eval_one G u hef
  change (fugacityPartitionWeightDoubleDerivative G u e f).eval 1 = D at hdouble
  change mass G u (fun _ => True) = A + u e * B + u f * C + u e * u f * D at hZ
  change (fugacityPartitionWeightDerivative G u e).eval 1 = B + u f * D at he
  change (fugacityPartitionWeightDerivative G u f).eval 1 = C + u e * D at hf'
  rw [cernayPolynomial]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul]
  rw [he, hf', hbase, hZ, hdouble]
  ring

/-- Exact normalized covariance at positive fugacity. All marked-weight and
fugacity factors are retained. -/
theorem scaledCov_eq_normalized_rayleigh {V₀ E₀ : Type} [Fintype V₀] [Fintype E₀]
    (G : Network V₀ E₀) (w : E₀ → ℝ) (hw : ∀ e, 0 < w e) {e f : E₀} (hef : e ≠ f)
    {t : ℝ} (ht : 0 < t) :
    scaledCov G w e f t =
      -(w e * w f) * (rayleighNumerator G w e f).eval t⁻¹ /
        ((normalizedForestPolynomial G w).eval t⁻¹) ^ 2 := by
  let u : E₀ → ℝ := fun g => t * w g
  have hu : ∀ g, 0 ≤ u g := fun g => (mul_pos ht (hw g)).le
  have hcov := LargeFugacity.cov_eq_rayleigh G u hu hef
  have hcer := cernayPolynomial_eval_one_eq_rayleigh G u hef
  have hP := normalizedForestPolynomial_eval_inv_mul_pow G w (t := t) ht.ne'
  have hH := rayleighNumerator_eval_inv_mul_pow G w hef (t := t) ht.ne'
  change cov G u e f = _ at hcov
  change (cernayPolynomial G u e f).eval 1 = _ at hcer
  change (normalizedForestPolynomial G w).eval t⁻¹ * t ^ (Fintype.card V₀ - 1) =
    mass G u (fun _ => True) at hP
  change (rayleighNumerator G w e f).eval t⁻¹ * t ^ (2 * Fintype.card V₀ - 4) =
    (cernayPolynomial G u e f).eval 1 at hH
  rw [← hcer, ← hP, ← hH] at hcov
  unfold scaledCov
  change cov G u e f = _
  rw [hcov]
  by_cases hnpos : 2 ≤ Fintype.card V₀
  · by_cases hzero : (normalizedForestPolynomial G w).eval t⁻¹ = 0
    · simp [hzero]
    · dsimp only [u]
      field_simp [ht.ne', hzero]
      rw [← pow_mul,
        show (Fintype.card V₀ - 1) * 2 = (2 * Fintype.card V₀ - 4) + 2 by omega,
        pow_add]
      ring
  · have : Subsingleton V₀ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact (G.loopless e (Subsingleton.elim _ _)).elim



/-- At positive fugacity, the normalized covariance is eventually the
negative product of marked weights times `H / P²`, with no reflected powers
left in the expression. -/
theorem scaledCov_eq_normalized_rayleigh_atTop [Fintype V₀] [Fintype E₀]
    (G : Network V₀ E₀) (w : E₀ → ℝ) (hw : ∀ e, 0 < w e) {e f : E₀} (hef : e ≠ f) :
    (fun t : ℝ => scaledCov G w e f t) =ᶠ[atTop]
      fun t : ℝ => -(w e * w f) *
        ((rayleighNumerator G w e f).eval (1 / t) /
          (normalizedForestPolynomial G w).eval (1 / t) ^ 2) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [show (1 : ℝ) / t = t⁻¹ by exact one_div t,
    scaledCov_eq_normalized_rayleigh G w hw hef ht]
  ring

/-- Separate the constant coefficient of a polynomial from its strict tail. -/
theorem eval_eq_coeff_zero_add_mul_divX (p : Polynomial ℝ) (y : ℝ) :
    p.eval y = p.coeff 0 + y * p.divX.eval y := by
  have h := congrArg (Polynomial.eval y) (Polynomial.X_mul_divX_add p)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C] at h
  rw [← h]
  ring

/-- Evaluate a numerator whose first possible surviving grade is `m`. -/
theorem eval_X_pow_mul_eq_tail {H Q : Polynomial ℝ} {m : ℕ}
    (hH : H = Polynomial.X ^ m * Q) (y : ℝ) :
    H.eval y = y ^ m * (Q.coeff 0 + y * Q.divX.eval y) := by
  rw [hH, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    eval_eq_coeff_zero_add_mul_divX]

/-- Vanishing below grade `m` gives exactly the factorization used by the
analytic remainder theorem. -/
theorem exists_X_pow_mul_of_coeff_eq_zero {H : Polynomial ℝ} {m : ℕ}
    (hH : ∀ d < m, H.coeff d = 0) :
    ∃ Q : Polynomial ℝ, H = Polynomial.X ^ m * Q :=
  Polynomial.X_pow_dvd_iff.mpr hH

/-- Signed first-grade expansion of covariance.  `Q.coeff 0` is the first
surviving coefficient when `H = X^m * Q` comes from minimal vanishing. -/
theorem scaledCov_isBigO_of_factor [Fintype V₀] [Fintype E₀]
    (G : Network V₀ E₀) (w : E₀ → ℝ) (hw : ∀ e, 0 < w e) {e f : E₀} (hef : e ≠ f)
    {m : ℕ} {Q : Polynomial ℝ}
    (hQ : rayleighNumerator G w e f = Polynomial.X ^ m * Q)
    (hT : 0 < (normalizedForestPolynomial G w).coeff 0) :
    (fun t : ℝ => scaledCov G w e f t +
      (w e * w f * Q.coeff 0 / (normalizedForestPolynomial G w).coeff 0 ^ 2) /
        t ^ m) =O[atTop] (fun t : ℝ => 1 / t ^ (m + 1)) := by
  exact AsymptoticRemainder.signed_covariance_isBigO_atTop
    (H := fun y => (rayleighNumerator G w e f).eval y)
    (P := fun y => (normalizedForestPolynomial G w).eval y)
    (U := fun y => Q.divX.eval y)
    (V := fun y => (normalizedForestPolynomial G w).divX.eval y)
    hT (eval_X_pow_mul_eq_tail hQ) (eval_eq_coeff_zero_add_mul_divX _)
    Q.divX.continuousAt (normalizedForestPolynomial G w).divX.continuousAt
    (scaledCov_eq_normalized_rayleigh_atTop G w hw hef)

/-- The signed expansion using the actual coefficient at the first surviving
grade, with all lower coefficients assumed to vanish. -/
theorem scaledCov_isBigO_atTop [Fintype V₀] [Fintype E₀]
    (G : Network V₀ E₀) (w : E₀ → ℝ) (hw : ∀ e, 0 < w e) {e f : E₀} (hef : e ≠ f)
    {m : ℕ}
    (hgrade : ∀ d < m, (rayleighNumerator G w e f).coeff d = 0)
    (hT : 0 < (normalizedForestPolynomial G w).coeff 0) :
    (fun t : ℝ => scaledCov G w e f t +
      (w e * w f * (rayleighNumerator G w e f).coeff m /
        (normalizedForestPolynomial G w).coeff 0 ^ 2) / t ^ m) =O[atTop]
      (fun t : ℝ => 1 / t ^ (m + 1)) := by
  obtain ⟨Q, hQ⟩ := exists_X_pow_mul_of_coeff_eq_zero hgrade
  have hcoeff : Q.coeff 0 = (rayleighNumerator G w e f).coeff m := by
    calc
      Q.coeff 0 = (Polynomial.X ^ m * Q).coeff (0 + m) :=
        (Polynomial.coeff_X_pow_mul Q m 0).symm
      _ = (rayleighNumerator G w e f).coeff m := by rw [← hQ, zero_add]
  rw [← hcoeff]
  exact scaledCov_isBigO_of_factor G w hw hef hQ hT

/-- The `Decay` conclusion of Lemma 2.1 for a positive first coefficient,
with positive connected-tree normalization supplied explicitly. -/
theorem decay_of_first_grade [Fintype V₀] [Fintype E₀]
    (G : Network V₀ E₀) (w : E₀ → ℝ) (hw : ∀ e, 0 < w e) {e f : E₀} (hef : e ≠ f)
    {m : ℕ}
    (hgrade : ∀ d < m, (rayleighNumerator G w e f).coeff d = 0)
    (hHm : 0 < (rayleighNumerator G w e f).coeff m)
    (hT : 0 < (normalizedForestPolynomial G w).coeff 0) : Decay G w e f m := by
  refine ⟨w e * w f * (rayleighNumerator G w e f).coeff m /
    (normalizedForestPolynomial G w).coeff 0 ^ 2,
    div_pos (mul_pos (mul_pos (hw e) (hw f)) hHm) (sq_pos_of_pos hT), ?_⟩
  exact scaledCov_isBigO_atTop G w hw hef hgrade hT

/-- On a nonempty connected network, positivity of the normalized constant
coefficient is automatic; the only remaining grade hypotheses concern the
Rayleigh numerator. -/
theorem decay_of_first_grade_of_connected [Fintype V₀] [Fintype E₀] [Nonempty V₀]
    (G : Network V₀ E₀) (hG : ∀ x y, Conn G Finset.univ x y)
    (w : E₀ → ℝ) (hw : ∀ e, 0 < w e) {e f : E₀} (hef : e ≠ f) {m : ℕ}
    (hgrade : ∀ d < m, (rayleighNumerator G w e f).coeff d = 0)
    (hHm : 0 < (rayleighNumerator G w e f).coeff m) : Decay G w e f m :=
  decay_of_first_grade G w hw hef hgrade hHm
    (coeff_zero_normalizedForestPolynomial_pos G w hw hG)

end LargeFugacity.CovarianceBridge

end
