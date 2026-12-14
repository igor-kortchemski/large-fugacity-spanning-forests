module

public import LargeFugacity.CoefficientPhi
public import LargeFugacity.WardDifferentiated
public import LargeFugacity.FirstNonzeroSign
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Tactic

/-!
# The component-fugacity log derivative in manuscript `eq:phi`

The normalized forest polynomial is `P = Z / z`.  Its committed weight
variation formulas give the two actual partial derivatives of `Real.log Z`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace LargeFugacity.PhiLogDerivative

open ForestCorrelations Filter Polynomial
open LargeFugacity
open scoped Classical BigOperators Topology

variable {V E : Type}

/-- The component-fugacity partition function, regarded as a real function of
its weight vector at fixed `z`: `Zfun G z w = Σ_F z^(k(F)) ∏_{g ∈ F} w g`. -/
def Zfun [Fintype V] [Fintype E] (G : Network V E) (z : ℝ) (w : E → ℝ) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (IsForest G),
    z ^ Fintype.card (Component G F) * ∏ g ∈ F, w g

section Auxiliary

variable [Fintype V] [Fintype E]

private theorem Zfun_eq_mul_normalized [Nonempty V] (G : Network V E)
    (w : E → ℝ) (z : ℝ) :
    Zfun G z w = z * (ForestGrade.normalizedForestPolynomial G w).eval z := by
  unfold Zfun
  rw [WardComponents.eval_normalizedForestPolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _hF
  have hk : 0 < Fintype.card (Component G F) :=
    Fintype.card_pos_iff.mpr ⟨componentOf G F (Classical.arbitrary V)⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hk]
  simp only [Nat.succ_sub_one, pow_succ]
  ring

private theorem normalized_eval_pos [Nonempty V] (G : Network V E) (w : E → ℝ)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    {z : ℝ} (hz : 0 < z) :
    0 < (ForestGrade.normalizedForestPolynomial G w).eval z := by
  rw [WardComponents.eval_normalizedForestPolynomial]
  apply Finset.sum_pos'
  · intro F _hF
    exact mul_nonneg (Finset.prod_nonneg fun e _ => (hw e).le) (pow_nonneg hz.le _)
  · obtain ⟨F, hForest, hFconn⟩ := ForestGrade.exists_spanning_tree G hconn
    refine ⟨F, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hForest⟩, ?_⟩
    have hk : Fintype.card (Component G F) = 1 :=
      (ForestGrade.connected_iff_card_components G F).mp hFconn
    simpa [hk] using Finset.prod_pos (fun e (_ : e ∈ F) => hw e)

private theorem Zfun_pos [Nonempty V] (G : Network V E) (w : E → ℝ)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    {z : ℝ} (hz : 0 < z) : 0 < Zfun G z w := by
  rw [Zfun_eq_mul_normalized]
  exact mul_pos hz (normalized_eval_pos G w hconn hw hz)

private theorem hasDerivAt_log_Zfun [Nonempty V] [DecidableEq E]
    (G : Network V E) (w : E → ℝ) (f : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ => Real.log (Zfun G z
      (Function.update w f (w f + t))))
      ((ForestReflection.normalizedForestWeightDerivative G w f).eval z /
        (ForestGrade.normalizedForestPolynomial G w).eval z) 0 := by
  have h := WardWeightVariation.hasDerivAt_normalizedForest_eval G w f z
  rw [WardDifferentiated.dualNormalized_eval_snd] at h
  have hZ : HasDerivAt
      (fun t : ℝ => Zfun G z (Function.update w f (w f + t)))
      (z * (ForestReflection.normalizedForestWeightDerivative G w f).eval z) 0 := by
    simpa only [Zfun_eq_mul_normalized] using h.const_mul z
  have hlog := hZ.log (by
    simpa using (Zfun_pos G w hconn hw hz).ne')
  convert hlog using 1
  simp only [add_zero, Function.update_eq_self]
  rw [Zfun_eq_mul_normalized]
  field_simp [hz.ne', (normalized_eval_pos G w hconn hw hz).ne']

end Auxiliary

/-! ## Manuscript identity: normalized Rayleigh form -/

/-- The normalized-Rayleigh half of manuscript `eq:phi`.  The evaluated
`ForestReflection.rayleighNumerator` is the polynomial rendering of the
numerator `Σ_j H_j(w) z^j`; its coefficients are deliberately kept in that
committed polynomial interface. -/
theorem Phi_eq_normalized_rayleigh [Fintype V] [Fintype E] [Nonempty V]
    (G : Network V E) (w : E → ℝ) (e : E)
    (hw : ∀ g, 0 < w g) {f : E} (hef : e ≠ f) {z : ℝ} (hz : 0 < z) :
    CoefficientPhi.Phi G w e f z =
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

/-! ## Main theorem: the actual mixed weight derivative -/

/-- The inner partial derivative exists: for every perturbation `x` of `w e`
near `0`, the map `y ↦ log Z(w with w_e + x, w_f + y)` has a derivative at
`y = 0`. -/
theorem eventually_hasDerivAt_inner [Fintype V] [Fintype E] [Nonempty V]
    [DecidableEq E] (G : Network V E) (w : E → ℝ) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {f : E} (hef : e ≠ f) {z : ℝ} (hz : 0 < z) :
    ∀ᶠ x in 𝓝 (0 : ℝ), ∃ d : ℝ, HasDerivAt (fun y : ℝ => Real.log (Zfun G z
      (Function.update (Function.update w e (w e + x)) f (w f + y)))) d 0 := by
  filter_upwards [WardWeightVariation.eventually_positive_update w hw e] with x hx
  have hlog := hasDerivAt_log_Zfun G (Function.update w e (w e + x)) f hconn hx hz
  simp only [Function.update_of_ne hef.symm] at hlog
  exact ⟨_, hlog⟩

/-- The outer partial derivative exists and equals `-Phi`: the map
`x ↦ ∂_{w_f} log Z(w with w_e + x)` has derivative `-Phi` at `x = 0`. -/
theorem hasDerivAt_deriv_log_Zfun [Fintype V] [Fintype E] [Nonempty V]
    [DecidableEq E] (G : Network V E) (w : E → ℝ) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {f : E} (hef : e ≠ f) {z : ℝ} (hz : 0 < z) :
    HasDerivAt
      (fun x : ℝ => deriv (fun y : ℝ => Real.log (Zfun G z
        (Function.update (Function.update w e (w e + x)) f (w f + y)))) 0)
      (-CoefficientPhi.Phi G w e f z) 0 := by
  have hP := WardWeightVariation.hasDerivAt_normalizedForest_eval G w e z
  rw [WardDifferentiated.dualNormalized_eval_snd] at hP
  have hQ := WardWeightVariation.hasDerivAt_strippedEdgeForest_eval G w e f z
  rw [WardDifferentiated.dualStripped_eval_snd G w hef] at hQ
  change HasDerivAt
    (fun x : ℝ => (ForestReflection.normalizedForestWeightDerivative G
      (Function.update w e (w e + x)) f).eval z)
    ((ForestReflection.normalizedForestWeightDoubleDerivative G w e f).eval z) 0 at hQ
  have hquot := hQ.div hP (by
    simpa using (normalized_eval_pos G w hconn hw hz).ne')
  simp only [add_zero, Function.update_eq_self] at hquot
  have hderiv : HasDerivAt
      (fun x : ℝ => deriv (fun y : ℝ => Real.log (Zfun G z
        (Function.update (Function.update w e (w e + x)) f (w f + y)))) 0)
      (((ForestReflection.normalizedForestWeightDoubleDerivative G w e f).eval z *
          (ForestGrade.normalizedForestPolynomial G w).eval z -
        (ForestReflection.normalizedForestWeightDerivative G w f).eval z *
          (ForestReflection.normalizedForestWeightDerivative G w e).eval z) /
        (ForestGrade.normalizedForestPolynomial G w).eval z ^ 2) 0 := by
    apply hquot.congr_of_eventuallyEq
    filter_upwards [WardWeightVariation.eventually_positive_update w hw e] with x hx
    have hlog := hasDerivAt_log_Zfun G (Function.update w e (w e + x)) f hconn hx hz
    simpa only [Pi.div_apply, Function.update_of_ne hef.symm] using hlog.deriv
  convert hderiv using 1
  rw [Phi_eq_normalized_rayleigh G w e hw hef hz]
  simp only [ForestReflection.rayleighNumerator, Polynomial.eval_sub,
    Polynomial.eval_mul]
  ring

/-- Manuscript `eq:phi`, with actual partial derivatives in the weights at
fixed positive `z`.  The inner `deriv` varies `w f` and the outer `deriv`
varies `w e`; the centred updates make both evaluation points explicit.
Both derivatives exist (`eventually_hasDerivAt_inner`,
`hasDerivAt_deriv_log_Zfun`), so the `deriv` values are genuine.
Together with `Phi_eq_sum_rayleighGrade`, this is

`-∂_{w_e}∂_{w_f} log Z = Phi = (Σ_j H_j z^j) / (Z / z)^2`.

No assertion at `z = 0` is made. -/
theorem neg_deriv_deriv_log_Zfun [Fintype V] [Fintype E] [Nonempty V]
    [DecidableEq E] (G : Network V E) (w : E → ℝ) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {f : E} (hef : e ≠ f) {z : ℝ} (hz : 0 < z) :
    -deriv (fun x : ℝ => deriv (fun y : ℝ => Real.log (Zfun G z
      (Function.update (Function.update w e (w e + x)) f (w f + y)))) 0) 0 =
        CoefficientPhi.Phi G w e f z := by
  rw [(hasDerivAt_deriv_log_Zfun G w e hconn hw hef hz).deriv, neg_neg]

/-- The second identity of manuscript `eq:phi`, with the grades `H_j` of
(eq:grades): `Phi(z) = (Σ_{j=0}^{2n-4} H_j z^j) / (Z(z)/z)^2` for `z > 0`. -/
theorem Phi_eq_sum_rayleighGrade [Fintype V] [Fintype E] [Nonempty V]
    (G : Network V E) (w : E → ℝ) (e : E)
    (hw : ∀ g, 0 < w g) {f : E} (hef : e ≠ f) {z : ℝ} (hz : 0 < z) :
    CoefficientPhi.Phi G w e f z =
      (∑ j ∈ Finset.range (2 * Fintype.card V - 4 + 1),
          FirstNonzeroSign.rayleighGrade G w e f j * z ^ j) /
        (Zfun G z w / z) ^ 2 := by
  rw [Phi_eq_normalized_rayleigh G w e hw hef hz, Zfun_eq_mul_normalized,
    mul_div_cancel_left₀ _ hz.ne']
  congr 1
  have hdeg : (ForestReflection.rayleighNumerator G w e f).natDegree <
      2 * Fintype.card V - 4 + 1 := by
    rw [← ForestReflection.reflect_cernayPolynomial G w hef]
    refine Nat.lt_succ_of_le (Polynomial.natDegree_reflect_le.trans ?_)
    exact max_le le_rfl (ForestReflection.natDegree_cernayPolynomial_le G w hef)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [FirstNonzeroSign.rayleighGrade_eq_rayleighNumerator_coeff G w hef
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

end LargeFugacity.PhiLogDerivative
end
