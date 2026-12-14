module

public import LargeFugacity.LayerTransferIteration
public import LargeFugacity.MatrixLink
public import LargeFugacity.CoefficientPhi

import Mathlib.Tactic

/-!
# Finite computations for the six-vertex layered network

This module certifies the numerical assertions in `ex:six`.  The manuscript's
`k = 3` is Lean's `layeredNetwork 2`.  The calculations use the exact transfer
formulas for Example 2.2 (`ex:layers`), rather than forest enumeration.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.ExampleSix

open ForestCorrelations Matrix Polynomial
open LargeFugacity LayerTransfer
open ChargeRecursion
open scoped Topology

/-- The six-vertex network, with the manuscript indexing shifted by one. -/
abbrev G : Network (LayerVertex 2) (LayerEdge 2) := layeredNetwork 2

/-- The marked edge in the first pair. -/
abbrev e : LayerEdge 2 := firstMark 2

/-- The marked edge in the last pair. -/
abbrev f : LayerEdge 2 := lastMark 2

/-- Unit conductances. -/
abbrev unitWeight : LayerEdge 2 → ℝ := fun _ => 1

/-- The ground vertex `c`. -/
abbrev o : LayerVertex 2 := G.src f

/-- The tested vertex `c'`. -/
abbrev v : LayerVertex 2 := G.dst f

/-- The anchor `a`. -/
abbrev a : LayerVertex 2 := G.src e

/-- The normalized Rayleigh numerator for the two marked edges. -/
abbrev H : Polynomial ℝ := ForestReflection.rayleighNumerator G unitWeight e f

/-- The component-fugacity forest polynomial. -/
abbrev P : Polynomial ℝ := ForestGrade.normalizedForestPolynomial G unitWeight

/-- The graph has the six vertices of the manuscript example. -/
theorem card_vertices : Fintype.card (LayerVertex 2) = 6 := by
  norm_num [LayerVertex, Fintype.card_prod]

private abbrev partitionCertificate : Polynomial ℝ :=
  1 + Polynomial.C 10 * Polynomial.X + Polynomial.C 45 * Polynomial.X ^ 2 +
    Polynomial.C 116 * Polynomial.X ^ 3 + Polynomial.C 176 * Polynomial.X ^ 4 +
    Polynomial.C 128 * Polynomial.X ^ 5

private lemma fugacityPartitionPolynomial_eq_certificate :
    ForestReflection.fugacityPartitionPolynomial G unitWeight = partitionCertificate := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro t _
  change (ForestReflection.fugacityPartitionPolynomial G unitWeight).eval t =
    partitionCertificate.eval t
  rw [ForestReflection.fugacityPartitionPolynomial_eval]
  have hmass := LayerTransferIteration.markedPartitionFunction_eq_mass 2 t t t
  have hweights :
      Function.update (Function.update (fun _ : LayerEdge 2 => t) e t) f t =
        (fun _ => t) := by
    funext g
    by_cases hgf : g = f
    · subst g
      simp
    · rw [Function.update_of_ne hgf]
      by_cases hge : g = e
      · subst g
        simp
      · rw [Function.update_of_ne hge]
  rw [hweights] at hmass
  change LayerTransferIteration.markedPartitionFunction 2 t t t =
    mass G (fun _ : LayerEdge 2 => t) (fun _ => True) at hmass
  simp only [unitWeight, mul_one]
  rw [← hmass, LayerTransferIteration.markedPartitionFunction_eq_matrix_formula,
    LayerTransferIteration.transitionMatrix_eq_manuscript]
  simp [partitionCertificate, LayerTransferIteration.initialVector,
    LayerTransferIteration.finalVector, dotProduct, Matrix.vecMul,
    LayerTransfer.manuscriptTransitionMatrix, Fin.sum_univ_succ, pow_two,
    Matrix.mul_apply]
  ring

/-- The weighted spanning-tree sum at unit conductances is `128`. -/
theorem weightedTreeSum_unitWeight : ForestGrade.weightedTreeSum G unitWeight = 128 := by
  rw [← ForestGrade.coeff_zero_normalizedForestPolynomial,
    ← ForestReflection.reflect_fugacityPartitionPolynomial,
    fugacityPartitionPolynomial_eq_certificate, Polynomial.coeff_reflect,
    Polynomial.revAt_zero]
  norm_num [partitionCertificate, Polynomial.coeff_one, card_vertices]

private lemma transferCernayPolynomial_sq :
    LayerTransferIteration.transferCernayPolynomial ^ (2 : ℕ) =
      Polynomial.C 4 * Polynomial.X ^ 4 + Polynomial.C 16 * Polynomial.X ^ 5 +
        Polynomial.C 16 * Polynomial.X ^ 6 := by
  dsimp [LayerTransferIteration.transferCernayPolynomial]
  ring_nf
  norm_num [← Polynomial.C_ofNat, ← Polynomial.C_mul, ← Polynomial.C_pow]
  rw [show (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) from (Polynomial.C_ofNat 2).symm,
    mul_right_comm (Polynomial.C (8 : ℝ)) (Polynomial.X ^ 5) (Polynomial.C (2 : ℝ)),
    ← Polynomial.C_mul]
  norm_num

private lemma rayleighNumerator_eq_certificate :
    H = Polynomial.C 16 * Polynomial.X ^ 2 + Polynomial.C 16 * Polynomial.X ^ 3 +
      Polynomial.C 4 * Polynomial.X ^ 4 := by
  change ForestReflection.rayleighNumerator (layeredNetwork 2) (fun _ => 1)
    (firstMark 2) (lastMark 2) = _
  rw [LayerTransferIteration.rayleighNumerator_eq_reflected_transferPower,
    transferCernayPolynomial_sq]
  ext i
  simp only [Polynomial.coeff_reflect, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hi : i ≤ 8
  · interval_cases i <;> simp [Polynomial.revAt]
  · have hrev : Polynomial.revAt 8 i = i := Polynomial.revAt_eq_self_of_lt (by omega)
    simp [hrev, show i ≠ 2 by omega, show i ≠ 3 by omega, show i ≠ 4 by omega,
      show i ≠ 5 by omega, show i ≠ 6 by omega]

/-- The first Rayleigh grade vanishes. -/
theorem rayleighNumerator_coeff_zero : H.coeff 0 = 0 := by
  rw [rayleighNumerator_eq_certificate]
  norm_num

/-- The second Rayleigh grade vanishes. -/
theorem rayleighNumerator_coeff_one : H.coeff 1 = 0 := by
  rw [rayleighNumerator_eq_certificate]
  norm_num

/-- The first nonvanishing Rayleigh grade is `16` in degree two. -/
theorem rayleighNumerator_coeff_two : H.coeff 2 = 16 := by
  rw [rayleighNumerator_eq_certificate]
  norm_num

private lemma normalizedForestPolynomial_coeff_zero : P.coeff 0 = 128 := by
  rw [ForestGrade.coeff_zero_normalizedForestPolynomial,
    weightedTreeSum_unitWeight]

private lemma connected : ∀ x y, Conn G Finset.univ x y :=
  LayerTransferIteration.layeredNetwork_connected 2

private lemma marks_ne : e ≠ f := by
  simp [e, f, firstMark, lastMark]

private lemma coeff_eq_treeSq_mul_voltage (r : ℕ)
    (hv : v ∉ A G unitWeight o e r) :
    H.coeff r = P.coeff 0 ^ 2 * voltageSquareSum G unitWeight o e v r := by
  have hdiv := ResponseInduction.singleton_response G unitWeight e connected
    (by intro g; norm_num [unitWeight]) marks_ne r hv
  have hcoeff := Polynomial.X_pow_dvd_iff.mp hdiv r (Nat.lt_succ_self r)
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  simpa [H, P, o, v] using sub_eq_zero.mp hcoeff

/-- The degree-zero voltage-square charge coefficient vanishes. -/
theorem voltageSquareSum_zero : voltageSquareSum G unitWeight o e v 0 = 0 := by
  have hv : v ∉ A G unitWeight o e 0 := by
    simp [v, o, f, lastMark, layeredNetwork]
  have h := coeff_eq_treeSq_mul_voltage 0 hv
  rw [rayleighNumerator_coeff_zero, normalizedForestPolynomial_coeff_zero] at h
  norm_num at h ⊢
  exact h

/-- The degree-one voltage-square charge coefficient vanishes. -/
theorem voltageSquareSum_one : voltageSquareSum G unitWeight o e v 1 = 0 := by
  have hv0 : v ∉ A G unitWeight o e 0 := by
    simp [v, o, f, lastMark, layeredNetwork]
  have hv : v ∉ A G unitWeight o e 1 := by
    intro hmem
    have hzero := ChargeRecursion.not_mem_A_succ_of_voltageSquareSum_eq_zero
      G unitWeight o e connected (by intro g; norm_num [unitWeight])
      voltageSquareSum_zero
    exact hzero hmem
  have h := coeff_eq_treeSq_mul_voltage 1 hv
  rw [rayleighNumerator_coeff_one, normalizedForestPolynomial_coeff_zero] at h
  norm_num at h ⊢
  exact h

/-- The degree-two voltage-square charge coefficient is `1/1024`. -/
theorem voltageSquareSum_two : voltageSquareSum G unitWeight o e v 2 = 1 / 1024 := by
  have hv : v ∉ A G unitWeight o e 2 := by
    intro hmem
    have hzero := ChargeRecursion.not_mem_A_succ_of_voltageSquareSum_eq_zero
      G unitWeight o e connected (by intro g; norm_num [unitWeight])
      voltageSquareSum_one
    exact hzero hmem
  have h := coeff_eq_treeSq_mul_voltage 2 hv
  rw [rayleighNumerator_coeff_two, normalizedForestPolynomial_coeff_zero] at h
  norm_num at h ⊢
  linarith

/-- The one-sided expansion asserted in `ex:six`. -/
theorem phi_sub_sq_div_1024_isBigO :
    (fun z => CoefficientPhi.Phi G unitWeight e f z - z ^ 2 / 1024) =O[
      nhdsWithin 0 (Set.Ioi 0)] (fun z => z ^ 3) := by
  have hv : v ∉ A G unitWeight o e 2 := by
    intro hmem
    have hzero := ChargeRecursion.not_mem_A_succ_of_voltageSquareSum_eq_zero
      G unitWeight o e connected (by intro g; norm_num [unitWeight])
      voltageSquareSum_one
    exact hzero hmem
  have h := CoefficientPhi.onesided G unitWeight e connected
    (by intro g; norm_num [unitWeight]) marks_ne hv
  rw [voltageSquareSum_two] at h
  simpa only [pow_succ, div_eq_mul_inv, one_mul] using h

end LargeFugacity.ExampleSix

end
