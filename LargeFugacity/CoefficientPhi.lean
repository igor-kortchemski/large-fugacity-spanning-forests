module

public import LargeFugacity.ResponseInduction
public import LargeFugacity.CovarianceBridge

import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace LargeFugacity.CoefficientPhi

open ForestCorrelations Filter Asymptotics Polynomial
open LargeFugacity ChargeRecursion

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : Network V E) (w : E → ℝ) (e : E)

/-- The mixed second derivative of the logarithm of the component-fugacity
partition function, in the covariance form of manuscript `eq:phi`. -/
def Phi (f : E) (z : ℝ) : ℝ :=
  -cov G (fun g => z⁻¹ * w g) e f / (w e * w f)

omit [DecidableEq V] in
private theorem Phi_eq_normalized_rayleigh [Nonempty V]
    (hw : ∀ g, 0 < w g) {f : E} (hef : e ≠ f) {z : ℝ} (hz : 0 < z) :
    Phi G w e f z =
      (ForestReflection.rayleighNumerator G w e f).eval z /
        (ForestGrade.normalizedForestPolynomial G w).eval z ^ 2 := by
  change -scaledCov G w e f z⁻¹ / (w e * w f) = _
  rw [CovarianceBridge.scaledCov_eq_normalized_rayleigh G w hw hef (inv_pos.mpr hz)]
  simp only [inv_inv]
  have ha : w e * w f ≠ 0 := mul_ne_zero (hw e).ne' (hw f).ne'
  calc
    -(-(w e * w f) * (ForestReflection.rayleighNumerator G w e f).eval z /
        (ForestGrade.normalizedForestPolynomial G w).eval z ^ 2) / (w e * w f) =
        (w e * w f) *
          ((ForestReflection.rayleighNumerator G w e f).eval z /
            (ForestGrade.normalizedForestPolynomial G w).eval z ^ 2) /
          (w e * w f) := by ring
    _ = _ := mul_div_cancel_left₀ _ ha

private theorem normalized_rayleigh_isBigO
    {H P : ℝ[X]} {c : ℝ} {r : ℕ} (hT : 0 < P.coeff 0)
    (hdiv : X ^ (r + 1) ∣ H - C (P.coeff 0 ^ 2 * c) * X ^ r) :
    (fun z => H.eval z / P.eval z ^ 2 - z ^ r * c) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun z => z ^ (r + 1)) := by
  obtain ⟨Q, hQ⟩ := hdiv
  have hH (y : ℝ) : H.eval y = y ^ r * (P.coeff 0 ^ 2 * c + y * Q.eval y) := by
    have h := congrArg (Polynomial.eval y) hQ
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h
    linear_combination h
  have hcoef (z : ℝ) :
      z ^ r * (P.coeff 0 ^ 2 * c) / P.coeff 0 ^ 2 = z ^ r * c := by
    field_simp [hT.ne']
  have h := AsymptoticRemainder.isBigO_remainder_nhds_zero
    (H := fun y => H.eval y) (P := fun y => P.eval y)
    (U := fun y => Q.eval y) (V := fun y => P.divX.eval y)
    hT hH (CovarianceBridge.eval_eq_coeff_zero_add_mul_divX P)
    Q.continuousAt P.divX.continuousAt
  simp only [hcoef] at h
  exact h.mono nhdsWithin_le_nhds

/-- The one-sided expansion in Lemma 5.1 (`lem:coefficient`), for the `Phi`
of manuscript `eq:phi`.  The graph, positivity and distinct-label hypotheses
are exactly those of `ResponseInduction.singleton_response`. -/
theorem onesided [Nonempty V]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {f : E} (hef : e ≠ f) {r : ℕ}
    (hv : G.dst f ∉ A G w (G.src f) e r) :
    (fun z => Phi G w e f z -
      z ^ r * voltageSquareSum G w (G.src f) e (G.dst f) r) =O[
        nhdsWithin 0 (Set.Ioi 0)] (fun z => z ^ (r + 1)) := by
  have hdiv := ResponseInduction.singleton_response G w e hconn hw hef r hv
  have h := normalized_rayleigh_isBigO
    (ForestGrade.coeff_zero_normalizedForestPolynomial_pos G w hw hconn) hdiv
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Phi_eq_normalized_rayleigh G w e hw hef hz]

/-- The support-growth conclusion of Lemma 5.1 (`lem:coefficient`).  As in
Section 5 of the manuscript, the network is the relevant block: the
`hconnDeleted` hypothesis says precisely that `G − y` is connected for every
vertex `y`, which is used in the strong-minimum-principle argument. -/
theorem support_growth
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {f : E} {r : ℕ} (hv : G.dst f ∉ A G w (G.src f) e r)
    (hC : voltageSquareSum G w (G.src f) e (G.dst f) r = 0)
    (hconnDeleted : ∀ y a b : V, a ≠ y → b ≠ y → Reach G w {y} a b) :
    U G w (G.src f) e r ⊆ A G w (G.src f) e (r + 1) ∧
      A G w (G.src f) e (r + 1) ⊆
        (Set.univ \ {G.src f, G.dst f} : Set V) := by
  refine ⟨U_subset_A_succ_of_voltageSquareSum_eq_zero G w (G.src f) e
    hconn hw (G.loopless f) hv hC hconnDeleted, ?_⟩
  intro x hx
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]
  refine ⟨?_, ?_⟩
  · intro hxo
    exact not_mem_A G w (G.src f) e hconn hw (r + 1) (hxo ▸ hx)
  · intro hxv
    exact not_mem_A_succ_of_voltageSquareSum_eq_zero G w (G.src f) e
      hconn hw hC (hxv ▸ hx)

end LargeFugacity.CoefficientPhi
end
