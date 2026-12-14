module

public import LargeFugacity.WardPolynomial
public import LargeFugacity.WardWeightVariation
public import LargeFugacity.CovarianceBridge

import Mathlib.Tactic.Ring

/-!
# First weight variations of the Ward and probe identities

The identities in `eq:ward` and `eq:probe` are differentiated along one
positive weight coordinate.  Real dual numbers package the value and first
variation; their second coordinates are computed by the product rule.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.WardDifferentiated

open ForestCorrelations Matrix Pinned WardOperator Filter
open LargeFugacity LargeFugacity.ForestGrade LargeFugacity.ForestReflection
open scoped Classical DualNumber Topology

universe u v ι

variable {V : Type u} {E : Type v} {ι : Type ι}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype E] in
private theorem fst_dualWeights (w : E → ℝ) (e : E) :
    (TrivSqZeroExt.fstHom ℝ ℝ ℝ).toRingHom ∘
      WardWeightVariation.dualWeights w e = w := by
  funext g
  by_cases hge : g = e
  · subst g
    simp [WardWeightVariation.dualWeights, TrivSqZeroExt.algebraMap_eq_inl]
  · simp [WardWeightVariation.dualWeights, Function.update_of_ne hge,
      TrivSqZeroExt.algebraMap_eq_inl]

omit [Fintype E] in
private theorem dualWeights_prod_fst (w : E → ℝ) (e : E) (F : Finset E) :
    (∏ g ∈ F, WardWeightVariation.dualWeights w e g).fst = ∏ g ∈ F, w g := by
  change (TrivSqZeroExt.fstHom ℝ ℝ ℝ)
    (∏ g ∈ F, WardWeightVariation.dualWeights w e g) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro g _
  exact congrFun (fst_dualWeights w e) g

omit [Fintype E] in
private theorem dualWeights_prod_snd (w : E → ℝ) (e : E) (F : Finset E) :
    (∏ g ∈ F, WardWeightVariation.dualWeights w e g).snd =
      if e ∈ F then ∏ g ∈ F.erase e, w g else 0 := by
  by_cases heF : e ∈ F
  · rw [ite_eq_left heF, ← Finset.mul_prod_erase F
      (WardWeightVariation.dualWeights w e) heF, DualNumber.snd_mul]
    have hrest : (∏ g ∈ F.erase e, WardWeightVariation.dualWeights w e g) =
        TrivSqZeroExt.inl (∏ g ∈ F.erase e, w g) := by
      change _ = (TrivSqZeroExt.inlHom ℝ ℝ) (∏ g ∈ F.erase e, w g)
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro g hg
      simp [WardWeightVariation.dualWeights,
        Function.update_of_ne (Finset.ne_of_mem_erase hg),
        TrivSqZeroExt.algebraMap_eq_inl]
    rw [hrest]
    simp [WardWeightVariation.dualWeights, TrivSqZeroExt.algebraMap_eq_inl]
  · rw [ite_eq_right heF]
    have hprod : (∏ g ∈ F, WardWeightVariation.dualWeights w e g) =
        TrivSqZeroExt.inl (∏ g ∈ F, w g) := by
      change _ = (TrivSqZeroExt.inlHom ℝ ℝ) (∏ g ∈ F, w g)
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro g hg
      have hge : g ≠ e := fun h => heF (h ▸ hg)
      simp [WardWeightVariation.dualWeights, Function.update_of_ne hge,
        TrivSqZeroExt.algebraMap_eq_inl]
    rw [hprod]
    simp

omit [DecidableEq V] in
private theorem dualNormalized_eval_fst (G : Network V E) (w : E → ℝ) (e : E)
    (z : ℝ) :
    ((WardWeightVariation.dualNormalizedForestPolynomial G
      (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] z)).fst =
        (normalizedForestPolynomial G w).eval z := by
  simp only [WardWeightVariation.dualNormalizedForestPolynomial,
    normalizedForestPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_pow,
    TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_inl, dualWeights_prod_fst]

omit [DecidableEq V] [Fintype E] in
private theorem fst_algebraMap_real (z : ℝ) : (algebraMap ℝ ℝ[ε] z).fst = z := rfl

omit [DecidableEq V] [Fintype E] in
private theorem snd_algebraMap_real (z : ℝ) : (algebraMap ℝ ℝ[ε] z).snd = 0 := rfl

omit [DecidableEq V] in
private theorem dualStripped_eval_fst (G : Network V E) (w : E → ℝ) (e f : E)
    (z : ℝ) :
    ((WardWeightVariation.dualStrippedEdgeForestPolynomial G
      (WardWeightVariation.dualWeights w e) f).eval (algebraMap ℝ ℝ[ε] z)).fst =
        (WardComponents.strippedEdgeForestPolynomial G w f).eval z := by
  simp only [WardWeightVariation.dualStrippedEdgeForestPolynomial,
    WardComponents.strippedEdgeForestPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_pow,
    TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_inl, dualWeights_prod_fst]

omit [DecidableEq V] in
/-- The second coordinate of the dual normalized forest sum is its marked
weight derivative, evaluated at the same real fugacity. -/
theorem dualNormalized_eval_snd (G : Network V E) (w : E → ℝ) (e : E) (z : ℝ) :
    ((WardWeightVariation.dualNormalizedForestPolynomial G
      (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] z)).snd =
        (normalizedForestWeightDerivative G w e).eval z := by
  simp only [WardWeightVariation.dualNormalizedForestPolynomial,
    normalizedForestWeightDerivative, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_pow,
    TrivSqZeroExt.snd_sum, DualNumber.snd_mul, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.fst_inl, mul_zero, zero_add]
  simp_rw [dualWeights_prod_snd, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_filter]
  congr! 1
  · ext F
    simp only [Finset.mem_filter]
  · congr! 2
    ext g
    simp only [Finset.mem_erase]

omit [DecidableEq V] in
/-- At distinct marks, the second coordinate of the stripped dual forest sum
is the normalized double weight derivative. -/
theorem dualStripped_eval_snd (G : Network V E) (w : E → ℝ) {e f : E}
    (hef : e ≠ f) (z : ℝ) :
    ((WardWeightVariation.dualStrippedEdgeForestPolynomial G
      (WardWeightVariation.dualWeights w e) f).eval (algebraMap ℝ ℝ[ε] z)).snd =
        (normalizedForestWeightDoubleDerivative G w e f).eval z := by
  simp only [WardWeightVariation.dualStrippedEdgeForestPolynomial,
    normalizedForestWeightDoubleDerivative, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_pow,
    TrivSqZeroExt.snd_sum, DualNumber.snd_mul, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.fst_inl, mul_zero, zero_add]
  simp_rw [dualWeights_prod_snd, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_filter]
  apply Finset.sum_congr
  · ext F
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  · intro F _
    congr! 2
    ext g
    simp only [Finset.mem_erase]
    tauto


omit [DecidableEq V] in
private theorem hasDerivAt_weightedTreeSum [Nonempty V] (G : Network V E)
    (w : E → ℝ) (e : E) :
    HasDerivAt (fun t : ℝ => weightedTreeSum G (Function.update w e (w e + t)))
      ((WardWeightVariation.dualNormalizedForestPolynomial G
        (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] 0)).snd 0 := by
  have h := WardWeightVariation.hasDerivAt_normalizedForest_eval G w e 0
  apply h.congr_of_eventuallyEq
  filter_upwards [] with t
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_normalizedForestPolynomial]

private theorem pinnedGreen_dualWeights_map_fst (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) (e : E) :
    (pinnedGreen G (WardWeightVariation.dualWeights w e) o).map
      (TrivSqZeroExt.fstHom ℝ ℝ ℝ).toRingHom = pinnedGreen G w o := by
  rw [WardWeightVariation.pinnedGreen_dualWeights G w o hconn hw e]
  ext i j
  simp [TrivSqZeroExt.algebraMap_eq_inl]

private theorem numerator_dualWeights_fst [Fintype ι] [DecidableEq ι]
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) (e : E)
    (z : ℝ) (D : Finset (V ⊕ E)) (R : ι → V) :
    (numerator G (WardWeightVariation.dualWeights w e) (algebraMap ℝ ℝ[ε] z) D
      (pinnedGreen G (WardWeightVariation.dualWeights w e) o) R).fst =
        numerator G w z D (pinnedGreen G w o) R := by
  change (TrivSqZeroExt.fstHom ℝ ℝ ℝ).toRingHom
    (numerator G (WardWeightVariation.dualWeights w e) (algebraMap ℝ ℝ[ε] z) D
      (pinnedGreen G (WardWeightVariation.dualWeights w e) o) R) = _
  rw [WardConstantTerm.map_numerator, fst_dualWeights,
    pinnedGreen_dualWeights_map_fst G w o hconn hw e]
  rfl

private theorem constant_dualWeights_fst (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) (e : E)
    (z : ℝ) (D : Finset (V ⊕ E)) :
    (WardOperator.constant G (WardWeightVariation.dualWeights w e)
      (algebraMap ℝ ℝ[ε] z) D
      (pinnedGreen G (WardWeightVariation.dualWeights w e) o)).fst =
        WardOperator.constant G w z D (pinnedGreen G w o) :=
  numerator_dualWeights_fst G w o hconn hw e z D (fun x : Empty => x.elim)

/-- The Ward normalizer identity over real dual numbers at a fixed real
fugacity.  Its first coordinate is `eq:ward`; its second is the weight
derivative along `Function.update w e (w e + t)`. -/
theorem ward_dual [Nonempty V] (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (e : E)
    (hOperator : ∀ u : E → ℝ, (∀ g, 0 < u g) → WardPolynomial.OperatorEvaluation G u o)
    (z : ℝ) :
    (WardWeightVariation.dualNormalizedForestPolynomial G
        (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] 0) *
      WardOperator.constant G (WardWeightVariation.dualWeights w e)
        (algebraMap ℝ ℝ[ε] z) Finset.univ
        (pinnedGreen G (WardWeightVariation.dualWeights w e) o) =
    (1 + algebraMap ℝ ℝ[ε] z) *
      (WardWeightVariation.dualNormalizedForestPolynomial G
        (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] z) := by
  have htree (u : E → ℝ) : (normalizedForestPolynomial G u).eval 0 = weightedTreeSum G u := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_normalizedForestPolynomial]
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_one, dualNormalized_eval_fst,
      constant_dualWeights_fst G w o hconn hw e]
    change (normalizedForestPolynomial G w).eval 0 *
      WardOperator.constant G w z Finset.univ (pinnedGreen G w o) =
        (1 + z) * (normalizedForestPolynomial G w).eval z
    rw [htree]
    have h := congrArg (Polynomial.eval z)
      (WardPolynomial.ward_polynomial G w o (hOperator w hw))
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, WardPolynomial.eval_M] using h
  · have hreal :
        (fun t : ℝ => weightedTreeSum G (Function.update w e (w e + t)) *
          WardOperator.constant G (Function.update w e (w e + t)) z Finset.univ
            (pinnedGreen G (Function.update w e (w e + t)) o)) =ᶠ[𝓝 0]
        (fun t : ℝ => (1 + z) * (normalizedForestPolynomial G
          (Function.update w e (w e + t))).eval z) := by
      filter_upwards [WardWeightVariation.eventually_positive_update w hw e] with t ht
      have h := congrArg (Polynomial.eval z)
        (WardPolynomial.ward_polynomial G (Function.update w e (w e + t)) o
          (hOperator _ ht))
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, WardPolynomial.eval_M] using h
    have hleft := (hasDerivAt_weightedTreeSum G w e).fun_mul
      (WardWeightVariation.hasDerivAt_constant G w o hconn hw e z Finset.univ)
    have hright := (hasDerivAt_const (0 : ℝ) (1 + z)).fun_mul
      (WardWeightVariation.hasDerivAt_normalizedForest_eval G w e z)
    have hsnd := (hleft.congr_of_eventuallyEq hreal.symm).unique hright
    have hT0 := (dualNormalized_eval_fst G w e 0).trans (htree w)
    simp only [add_zero, Function.update_eq_self, zero_mul, zero_add] at hsnd
    simpa only [DualNumber.snd_mul, hT0, dualNormalized_eval_fst,
      constant_dualWeights_fst G w o hconn hw e, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_one, fst_algebraMap_real, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_one, snd_algebraMap_real, smul_eq_mul, op_smul_eq_mul,
      zero_mul, mul_zero, zero_add, add_zero, add_comm,
      mul_comm, mul_left_comm, mul_assoc] using hsnd

/-- The pinned probe identity over real dual numbers at a fixed real fugacity. -/
theorem probe_self_dual [Nonempty V] (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (e : E)
    (hOperator : ∀ u : E → ℝ, (∀ g, 0 < u g) → WardPolynomial.OperatorEvaluation G u o)
    (z : ℝ) :
    (WardWeightVariation.dualNormalizedForestPolynomial G
        (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] 0) *
      numerator G (WardWeightVariation.dualWeights w e) (algebraMap ℝ ℝ[ε] z)
        Finset.univ (pinnedGreen G (WardWeightVariation.dualWeights w e) o)
        (fun _ : Unit => o) =
      (WardWeightVariation.dualNormalizedForestPolynomial G
        (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] z) := by
  have htree (u : E → ℝ) : (normalizedForestPolynomial G u).eval 0 = weightedTreeSum G u := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_normalizedForestPolynomial]
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_mul, dualNormalized_eval_fst,
      numerator_dualWeights_fst G w o hconn hw e]
    rw [htree]
    have h := congrArg (Polynomial.eval z)
      (WardPolynomial.probe_polynomial_self G w o (hOperator w hw))
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, WardPolynomial.eval_N] using h
  · have hreal :
        (fun t : ℝ => weightedTreeSum G (Function.update w e (w e + t)) *
          numerator G (Function.update w e (w e + t)) z Finset.univ
            (pinnedGreen G (Function.update w e (w e + t)) o) (fun _ : Unit => o)) =ᶠ[𝓝 0]
        (fun t : ℝ => (normalizedForestPolynomial G
          (Function.update w e (w e + t))).eval z) := by
      filter_upwards [WardWeightVariation.eventually_positive_update w hw e] with t ht
      have h := congrArg (Polynomial.eval z)
        (WardPolynomial.probe_polynomial_self G (Function.update w e (w e + t)) o
          (hOperator _ ht))
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, WardPolynomial.eval_N] using h
    have hleft := (hasDerivAt_weightedTreeSum G w e).fun_mul
      (WardWeightVariation.hasDerivAt_numerator G w o hconn hw e z Finset.univ
        (fun _ : Unit => o))
    have hright := WardWeightVariation.hasDerivAt_normalizedForest_eval G w e z
    have hsnd := (hleft.congr_of_eventuallyEq hreal.symm).unique hright
    have hT0 := (dualNormalized_eval_fst G w e 0).trans (htree w)
    simp only [add_zero, Function.update_eq_self] at hsnd
    simpa only [DualNumber.snd_mul, hT0, dualNormalized_eval_fst,
      numerator_dualWeights_fst G w o hconn hw e, smul_eq_mul, op_smul_eq_mul,
      add_comm, mul_comm, mul_left_comm, mul_assoc] using hsnd

/-- The edge probe identity over real dual numbers at a fixed real fugacity. -/
theorem probe_edge_dual [Nonempty V] (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (e : E)
    (hOperator : ∀ u : E → ℝ, (∀ g, 0 < u g) → WardPolynomial.OperatorEvaluation G u o)
    (f : E) (hf : G.src f = o) (z : ℝ) :
    (WardWeightVariation.dualNormalizedForestPolynomial G
        (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] 0) *
      numerator G (WardWeightVariation.dualWeights w e) (algebraMap ℝ ℝ[ε] z)
        Finset.univ (pinnedGreen G (WardWeightVariation.dualWeights w e) o)
        (fun _ : Unit => G.dst f) =
      (WardWeightVariation.dualNormalizedForestPolynomial G
        (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] z) +
      (WardWeightVariation.dualStrippedEdgeForestPolynomial G
        (WardWeightVariation.dualWeights w e) f).eval (algebraMap ℝ ℝ[ε] z) := by
  have htree (u : E → ℝ) : (normalizedForestPolynomial G u).eval 0 = weightedTreeSum G u := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_normalizedForestPolynomial]
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, dualNormalized_eval_fst,
      numerator_dualWeights_fst G w o hconn hw e, dualStripped_eval_fst]
    rw [htree]
    have h := congrArg (Polynomial.eval z)
      (WardPolynomial.probe_polynomial_edge G w o f hf (hOperator w hw))
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      WardPolynomial.eval_N] using h
  · have hreal :
        (fun t : ℝ => weightedTreeSum G (Function.update w e (w e + t)) *
          numerator G (Function.update w e (w e + t)) z Finset.univ
            (pinnedGreen G (Function.update w e (w e + t)) o)
            (fun _ : Unit => G.dst f)) =ᶠ[𝓝 0]
        (fun t : ℝ => (normalizedForestPolynomial G
            (Function.update w e (w e + t))).eval z +
          (WardComponents.strippedEdgeForestPolynomial G
            (Function.update w e (w e + t)) f).eval z) := by
      filter_upwards [WardWeightVariation.eventually_positive_update w hw e] with t ht
      have h := congrArg (Polynomial.eval z)
        (WardPolynomial.probe_polynomial_edge G (Function.update w e (w e + t)) o f hf
          (hOperator _ ht))
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        WardPolynomial.eval_N] using h
    have hleft := (hasDerivAt_weightedTreeSum G w e).fun_mul
      (WardWeightVariation.hasDerivAt_numerator G w o hconn hw e z Finset.univ
        (fun _ : Unit => G.dst f))
    have hright := (WardWeightVariation.hasDerivAt_normalizedForest_eval G w e z).add
      (WardWeightVariation.hasDerivAt_strippedEdgeForest_eval G w e f z)
    have hsnd := (hleft.congr_of_eventuallyEq hreal.symm).unique hright
    have hT0 := (dualNormalized_eval_fst G w e 0).trans (htree w)
    simp only [add_zero, Function.update_eq_self] at hsnd
    simpa only [DualNumber.snd_mul, TrivSqZeroExt.snd_add, hT0,
      dualNormalized_eval_fst, numerator_dualWeights_fst G w o hconn hw e,
      smul_eq_mul, op_smul_eq_mul, add_comm, mul_comm, mul_left_comm, mul_assoc] using hsnd


/-- The differentiated probe formula behind `Response.wr_probe`, evaluated at
an arbitrary real fugacity.  The two marks are distinct, as required by the
normalized double weight derivative. -/
theorem wr_probe_eval [Nonempty V] (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) {e f : E}
    (hef : e ≠ f)
    (hOperator : ∀ u : E → ℝ, (∀ g, 0 < u g) → WardPolynomial.OperatorEvaluation G u o)
    (hf : G.src f = o) (z : ℝ) :
    let M := WardOperator.constant G (WardWeightVariation.dualWeights w e)
      (algebraMap ℝ ℝ[ε] z) Finset.univ
      (pinnedGreen G (WardWeightVariation.dualWeights w e) o);
    let N := numerator G (WardWeightVariation.dualWeights w e) (algebraMap ℝ ℝ[ε] z)
      Finset.univ (pinnedGreen G (WardWeightVariation.dualWeights w e) o)
      (fun _ : Unit => G.dst f);
    -(weightedTreeSum G w ^ 2 * wr M.fst M.snd N.fst N.snd) =
      (1 + z) * ((normalizedForestWeightDerivative G w e).eval z *
        (WardComponents.strippedEdgeForestPolynomial G w f).eval z -
        (normalizedForestPolynomial G w).eval z *
          (normalizedForestWeightDoubleDerivative G w e f).eval z) := by
  have htree (u : E → ℝ) : (normalizedForestPolynomial G u).eval 0 = weightedTreeSum G u := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_normalizedForestPolynomial]
  have hW := ward_dual G w o hconn hw e hOperator z
  have hP := probe_edge_dual G w o hconn hw e hOperator f hf z
  have hm0 := congrArg TrivSqZeroExt.fst hW
  have hdm0 := congrArg TrivSqZeroExt.snd hW
  have hn0 := congrArg TrivSqZeroExt.fst hP
  have hdn0 := congrArg TrivSqZeroExt.snd hP
  dsimp only
  simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, DualNumber.snd_mul,
    TrivSqZeroExt.snd_add, fst_algebraMap_real, snd_algebraMap_real,
    zero_mul, add_zero] at hm0 hdm0
  simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add] at hn0
  simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_add] at hdn0
  have h := LargeFugacity.wr_probe z
    ((WardWeightVariation.dualNormalizedForestPolynomial G
      (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] 0)).fst
    ((WardWeightVariation.dualNormalizedForestPolynomial G
      (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] 0)).snd
    (WardOperator.constant G (WardWeightVariation.dualWeights w e)
      (algebraMap ℝ ℝ[ε] z) Finset.univ
      (pinnedGreen G (WardWeightVariation.dualWeights w e) o)).fst
    (WardOperator.constant G (WardWeightVariation.dualWeights w e)
      (algebraMap ℝ ℝ[ε] z) Finset.univ
      (pinnedGreen G (WardWeightVariation.dualWeights w e) o)).snd
    (numerator G (WardWeightVariation.dualWeights w e) (algebraMap ℝ ℝ[ε] z)
      Finset.univ (pinnedGreen G (WardWeightVariation.dualWeights w e) o)
      (fun _ : Unit => G.dst f)).fst
    (numerator G (WardWeightVariation.dualWeights w e) (algebraMap ℝ ℝ[ε] z)
      Finset.univ (pinnedGreen G (WardWeightVariation.dualWeights w e) o)
      (fun _ : Unit => G.dst f)).snd
    ((WardWeightVariation.dualNormalizedForestPolynomial G
      (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] z)).fst
    ((WardWeightVariation.dualNormalizedForestPolynomial G
      (WardWeightVariation.dualWeights w e)).eval (algebraMap ℝ ℝ[ε] z)).snd
    ((WardWeightVariation.dualStrippedEdgeForestPolynomial G
      (WardWeightVariation.dualWeights w e) f).eval (algebraMap ℝ ℝ[ε] z)).fst
    ((WardWeightVariation.dualStrippedEdgeForestPolynomial G
      (WardWeightVariation.dualWeights w e) f).eval (algebraMap ℝ ℝ[ε] z)).snd
    hm0 (by simpa only [add_comm] using hdm0) hn0 (by simpa only [add_comm] using hdn0)
  simpa only [dualNormalized_eval_fst, dualNormalized_eval_snd,
    dualStripped_eval_fst, dualStripped_eval_snd G w hef, htree] using h

end LargeFugacity.WardDifferentiated

end
