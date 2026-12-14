module

public import LargeFugacity.CovarianceBridge
public import LargeFugacity.MainTheorems
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first nonzero Rayleigh grade is nonnegative

The indexing in this file is at the fixed bound `2 * n - 4`, not at the
actual degree of the Rayleigh polynomial.  Thus initial zero coefficients are
preserved, as required by the manuscript's grades.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Classical

namespace LargeFugacity.FirstNonzeroSign

open ForestCorrelations Polynomial Filter
open LargeFugacity LargeFugacity.ForestReflection LargeFugacity.ForestGrade
open LargeFugacity.CovarianceBridge

variable {V E : Type}

/-- The coefficient `H_j(w)` of `λ^(2 * n - 4 - j)` in the Rayleigh difference
after evaluating the differentiated individual-weight polynomials at `λ * w`.
The subtraction is fixed truncated natural subtraction, and no reversal at the
actual polynomial degree is involved. -/
def rayleighGrade [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (e f : E) (j : ℕ) : ℝ :=
  (cernayPolynomial G w e f).coeff (2 * Fintype.card V - 4 - j)

/-- The exact evaluation formula for the polynomial represented by the
individual-weight Rayleigh difference. -/
theorem cernayPolynomial_eval [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) (t : ℝ) :
    (cernayPolynomial G w e f).eval t =
      (cernayPolynomial G (fun g => t * w g) e f).eval 1 :=
  cernayPolynomial_eval_smul G w hef t

/-- The grades are the low-to-high coefficients of the normalized Rayleigh
numerator, for every index in the fixed displayed range. -/
theorem rayleighGrade_eq_rayleighNumerator_coeff [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f)
    {j : ℕ} (hj : j ≤ 2 * Fintype.card V - 4) :
    rayleighGrade G w e f j = (rayleighNumerator G w e f).coeff j := by
  rw [← reflect_cernayPolynomial G w hef, Polynomial.coeff_reflect,
    Polynomial.revAt_le hj, rayleighGrade]

/-- The fixed degree bound makes the displayed sum in (eq:grades) exact. -/
theorem natDegree_cernayPolynomial_le_fixed [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) :
    (cernayPolynomial G w e f).natDegree ≤ 2 * Fintype.card V - 4 :=
  natDegree_cernayPolynomial_le G w hef

/-- Expansion at the fixed bound `2 * n - 4`: this is the polynomial form of
manuscript display (eq:grades). -/
theorem cernayPolynomial_eval_eq_sum_rayleighGrade [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) (t : ℝ) :
    (cernayPolynomial G w e f).eval t =
      ∑ j ∈ Finset.range (2 * Fintype.card V - 4 + 1),
        rayleighGrade G w e f j * t ^ (2 * Fintype.card V - 4 - j) := by
  let N := 2 * Fintype.card V - 4
  rw [Polynomial.eval_eq_sum_range'
    (show (cernayPolynomial G w e f).natDegree < N + 1 by
      exact Nat.lt_succ_of_le (natDegree_cernayPolynomial_le G w hef))]
  change (∑ k ∈ Finset.range (N + 1),
      (cernayPolynomial G w e f).coeff k * t ^ k) = _
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [rayleighGrade]
  change (cernayPolynomial G w e f).coeff (N + 1 - 1 - j) * _ = _
  rw [Nat.add_sub_cancel]

private theorem leadingCoeff_nonneg_of_eventually_eval_nonneg (p : Polynomial ℝ)
    (hp : ∀ᶠ t : ℝ in atTop, 0 ≤ p.eval t) : 0 ≤ p.leadingCoeff := by
  by_contra hnonneg
  have hneg : p.leadingCoeff < 0 := lt_of_not_ge hnonneg
  by_cases hdeg : 0 < p.degree
  · have hneg_ev : ∀ᶠ t : ℝ in atTop, p.eval t < 0 :=
      (p.tendsto_atBot_of_leadingCoeff_nonpos hdeg hneg.le).eventually_lt_atBot 0
    obtain ⟨t, ht, htneg⟩ := (hp.and hneg_ev).exists
    exact (not_lt_of_ge ht) htneg
  · have hpC := Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hdeg)
    rw [hpC] at hp hneg
    simp only [Polynomial.eval_C] at hp
    obtain ⟨t, ht⟩ := hp.exists
    exact (not_lt_of_ge ht) (by simpa using hneg)

private theorem eventually_rayleighNumerator_eval_nonneg [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 < w e) {e f : E} (hef : e ≠ f) :
    ∀ᶠ t : ℝ in atTop, 0 ≤ (rayleighNumerator G w e f).eval t⁻¹ := by
  obtain ⟨L, -, hL⟩ := LargeFugacity.largeFugacity.2 G w hw
  filter_upwards [eventually_gt_atTop (max L 0)] with t ht
  have htL : L < t := lt_of_le_of_lt (le_max_left L 0) ht
  have htpos : 0 < t := lt_of_le_of_lt (le_max_right L 0) ht
  have hcov := (hL t htL e f hef).1
  rw [scaledCov_eq_normalized_rayleigh G w hw hef htpos] at hcov
  have hmass : 0 < mass G (fun g => t * w g) (fun _ => True) :=
    total_mass_pos G _ (fun g => (mul_pos htpos (hw g)).le)
  have hP := normalizedForestPolynomial_eval_inv_mul_pow G w htpos.ne'
  have hprod : 0 < (normalizedForestPolynomial G w).eval t⁻¹ *
      t ^ (Fintype.card V - 1) := by rw [hP]; exact hmass
  have hPpos : 0 < (normalizedForestPolynomial G w).eval t⁻¹ :=
    (mul_pos_iff_of_pos_right (pow_pos htpos _)).mp hprod
  have hden : 0 < ((normalizedForestPolynomial G w).eval t⁻¹) ^ 2 :=
    pow_pos hPpos 2
  by_contra hH
  have hHneg : (rayleighNumerator G w e f).eval t⁻¹ < 0 := lt_of_not_ge hH
  have hnum : 0 < -(w e * w f) * (rayleighNumerator G w e f).eval t⁻¹ :=
    mul_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos (hw e) (hw f))) hHneg
  have : 0 < -(w e * w f) * (rayleighNumerator G w e f).eval t⁻¹ /
      ((normalizedForestPolynomial G w).eval t⁻¹) ^ 2 := div_pos hnum hden
  exact (not_lt_of_ge hcov) this

private theorem eventually_cernayPolynomial_eval_nonneg [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 < w e) {e f : E} (hef : e ≠ f) :
    ∀ᶠ t : ℝ in atTop, 0 ≤ (cernayPolynomial G w e f).eval t := by
  filter_upwards [eventually_rayleighNumerator_eval_nonneg G w hw hef,
    eventually_gt_atTop (0 : ℝ)] with t hH ht
  have hrel := rayleighNumerator_eval_inv_mul_pow G w hef ht.ne'
  rw [cernayPolynomial_eval_smul G w hef t, ← hrel]
  exact mul_nonneg hH (pow_nonneg ht.le _)

/-! ## Main theorem -/

-- The manuscript's connectivity hypothesis is retained although the frozen
-- covariance theorem already controls arbitrary finite networks.
/-- **Manuscript (eq:implication), with grading (eq:grades).** For a connected
network on `n` vertices, distinct labels and positive weights, if every grade
before `H_j` vanishes for some `0 ≤ j ≤ 2 * n - 4`, then `H_j` is nonnegative.
Here `rayleighGrade G w e f j` is precisely the coefficient of the displayed
power `λ^(2 * n - 4 - j)` in the unnormalized Rayleigh difference. -/
theorem firstNonzeroSign [Fintype V] [Fintype E]
    (G : Network V E) (_hG : ∀ x y, Conn G Finset.univ x y)
    (w : E → ℝ) (hw : ∀ e, 0 < w e) {e f : E} (hef : e ≠ f)
    {j : ℕ} (hj : j ≤ 2 * Fintype.card V - 4)
    (hzero : ∀ i < j, rayleighGrade G w e f i = 0) :
    0 ≤ rayleighGrade G w e f j := by
  let p := cernayPolynomial G w e f
  let N := 2 * Fintype.card V - 4
  have hp_eval : ∀ᶠ t : ℝ in atTop, 0 ≤ p.eval t :=
    eventually_cernayPolynomial_eval_nonneg G w hw hef
  have hlc : 0 ≤ p.leadingCoeff := leadingCoeff_nonneg_of_eventually_eval_nonneg p hp_eval
  by_contra hgrade
  have hneg : rayleighGrade G w e f j < 0 := lt_of_not_ge hgrade
  have hcoeff : p.coeff (N - j) ≠ 0 := by
    change rayleighGrade G w e f j ≠ 0
    exact hneg.ne
  have hdeg_lower : N - j ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff
  have hdeg_upper : p.natDegree ≤ N - j := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    by_cases hkN : N < k
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_cernayPolynomial_le G w hef) hkN)
    · have hkN' : k ≤ N := le_of_not_gt hkN
      have hindex : N - k < j := by omega
      have hz := hzero (N - k) hindex
      change p.coeff (N - (N - k)) = 0 at hz
      rwa [Nat.sub_sub_self hkN'] at hz
  have hdeg : p.natDegree = N - j := Nat.le_antisymm hdeg_upper hdeg_lower
  have hlcoeff : 0 ≤ p.coeff (N - j) := by
    simpa only [Polynomial.leadingCoeff, hdeg] using hlc
  exact (not_lt_of_ge hlcoeff) hneg

end LargeFugacity.FirstNonzeroSign

end
