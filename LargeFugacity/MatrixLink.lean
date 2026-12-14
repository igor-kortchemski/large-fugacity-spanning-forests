module

public import LargeFugacity.ChargeMatrix
public import LargeFugacity.ResponseInduction

import Mathlib.Tactic

/-!
# The matrix recursion and the first Rayleigh grade

This file identifies the two implementations of the retained charge family
and completes the fixed matrix recursion of `cor:matrix`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.MatrixLink

open ForestCorrelations Matrix Polynomial
open LargeFugacity.ChargeMatrix
open LargeFugacity.ChargeRecursion
open LargeFugacity.ChargeSpan
open LargeFugacity.Pinned

universe u v

variable {V E : Type}

/-- The retained families in `ChargeMatrix` and `ChargeRecursion` are identical. -/
theorem retainedFamilies_eq_families [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (r : ℕ) :
    retainedFamilies G w o e r = families G w o e r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [retainedFamilies, families]
      rw [ih]

private theorem greenDiagonal_smul_vecMulVec [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o v : V)
    (hK : (pinnedGreen G w o).IsSymm) (α : ℝ) (ξ : V → ℝ) :
    greenDiagonal G w o v (α • vecMulVec ξ ξ) =
      α * (potential G w o ξ v) ^ 2 := by
  simp only [greenDiagonal, Matrix.mul_smul, Matrix.smul_mul]
  calc
    (α • (pinnedGreen G w o * vecMulVec ξ ξ * pinnedGreen G w o)) v v =
        (α • (pinnedGreen G w o * vecMulVec ξ ξ * (pinnedGreen G w o)ᵀ)) v v := by
      rw [hK.eq]
    _ = (α • vecMulVec (pinnedGreen G w o *ᵥ ξ)
          (pinnedGreen G w o *ᵥ ξ)) v v := by
      rw [← vecMulVec_image]
    _ = α * (potential G w o ξ v) ^ 2 := by
      simp [potential, vecMulVec, pow_two]

private theorem greenDiagonal_secondMoment [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o v : V)
    (hK : (pinnedGreen G w o).IsSymm) (ℒ : ChargeFamily V) :
    greenDiagonal G w o v (secondMoment ℒ) =
      (ℒ.map fun c => c.2 * (potential G w o c.1 v) ^ 2).sum := by
  induction ℒ with
  | nil => simp [secondMoment, greenDiagonal]
  | cons c ℒ ih =>
      simp only [secondMoment, List.map_cons, List.sum_cons] at ih ⊢
      have hadd (Q R : Matrix V V ℝ) : greenDiagonal G w o v (Q + R) =
          greenDiagonal G w o v Q + greenDiagonal G w o v R := by
        simp [greenDiagonal, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      rw [hadd, ih, greenDiagonal_smul_vecMulVec G w o v hK]

/-- The retained diagonal response is exactly the sum of voltage squares. -/
theorem retainedResponse_eq_voltageSquareSum [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (v : V)
    (hK : (pinnedGreen G w o).IsSymm) (r : ℕ) :
    retainedResponse G w o e v r = voltageSquareSum G w o e v r := by
  rw [retainedResponse, retainedFamilies_eq_families, voltageSquareSum]
  exact greenDiagonal_secondMoment G w o v hK (families G w o e r)

/-- Corollary 5.3 (`cor:matrix`): the first positive unretained matrix
response occurs within the endpoint distance and is the first nonzero
Rayleigh grade, with leading coefficient `T²` times that response. -/
theorem fixed_matrix_recursion [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (e f : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    (hdel : ∀ y a b : V, a ≠ y → b ≠ y → Reach G w {y} a b)
    (hef : e ≠ f) {d : ℕ} (hd : EndpointDist G e f d) :
    ∃ m ≤ d, 0 < unretainedResponse G w (G.src f) e (G.dst f) m ∧
      (∀ r < m, unretainedResponse G w (G.src f) e (G.dst f) r = 0) ∧
      (∀ j < m, (ForestReflection.rayleighNumerator G w e f).coeff j = 0) ∧
      0 < (ForestReflection.rayleighNumerator G w e f).coeff m ∧
      (ForestReflection.rayleighNumerator G w e f).coeff m =
        ForestGrade.weightedTreeSum G w ^ 2 *
          unretainedResponse G w (G.src f) e (G.dst f) m := by
  let _ : Nonempty V := ⟨G.src e⟩
  let o := G.src f
  let v := G.dst f
  have hK : (pinnedGreen G w o).IsSymm := pinnedGreen_isSymm G w o hconn hw
  obtain ⟨m, hmd, hC, hzero, hv⟩ :=
    FirstVoltage.first_positive_of_endpointDist G w e f hconn hw hdel hd
  change ∃ m ≤ d, 0 < unretainedResponse G w o e v m ∧
    (∀ r < m, unretainedResponse G w o e v r = 0) ∧
    (∀ j < m, (ForestReflection.rayleighNumerator G w e f).coeff j = 0) ∧
    0 < (ForestReflection.rayleighNumerator G w e f).coeff m ∧
    (ForestReflection.rayleighNumerator G w e f).coeff m =
      ForestGrade.weightedTreeSum G w ^ 2 * unretainedResponse G w o e v m
  have hretpos : 0 < retainedResponse G w o e v m := by
    rw [retainedResponse_eq_voltageSquareSum G w o e v hK]
    exact hC
  have hc : ∃ r, 0 < retainedResponse G w o e v r := ⟨m, hretpos⟩
  have hq : ∃ r, 0 < unretainedResponse G w o e v r := by
    by_contra hn
    have hqz (r : ℕ) : unretainedResponse G w o e v r = 0 :=
      le_antisymm (le_of_not_gt fun h => hn ⟨r, h⟩)
        (unretainedResponse_nonneg G w o e v hK hw r)
    have hrz : retainedResponse G w o e v m = 0 := by
      rw [retainedResponse_eq_binomialTransform G w o e v hK]
      simp [binomialTransform, hqz]
    exact hretpos.ne' hrz
  have hmhc : Nat.find hc = m := by
    apply le_antisymm
    · exact Nat.find_min' hc hretpos
    · by_contra hlt
      have hfirstlt : Nat.find hc < m := Nat.lt_of_not_ge hlt
      have hz : retainedResponse G w o e v (Nat.find hc) = 0 := by
        rw [retainedResponse_eq_voltageSquareSum G w o e v hK]
        exact hzero _ hfirstlt
      exact (Nat.find_spec hc).ne' hz
  have hmq : Nat.find hq = m := by
    calc
      Nat.find hq = Nat.find hc :=
        (retainedResponse_firstPositiveIndex G w o e v hK hw hq hc).symm
      _ = m := hmhc
  have hqpos : 0 < unretainedResponse G w o e v m := by
    rw [← hmq]
    exact Nat.find_spec hq
  have hqzero (r : ℕ) (hr : r < m) : unretainedResponse G w o e v r = 0 := by
    have hnot : ¬0 < unretainedResponse G w o e v r := by
      intro hrpos
      have := Nat.find_min' hq hrpos
      omega
    exact le_antisymm (le_of_not_gt hnot)
      (unretainedResponse_nonneg G w o e v hK hw r)
  have hdiv := Polynomial.X_pow_dvd_iff.mp
    (ResponseInduction.singleton_response G w e hconn hw hef m hv)
  have hgrade (j : ℕ) (hj : j < m) :
      (ForestReflection.rayleighNumerator G w e f).coeff j = 0 := by
    have h := hdiv j (Nat.lt_succ_of_lt hj)
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
    simpa [Nat.ne_of_lt hj, (Nat.ne_of_lt hj).symm] using h
  have hlead := hdiv m (Nat.lt_succ_self m)
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hlead
  simp only [ite_true, mul_one, sub_eq_zero] at hlead
  have hvalue : voltageSquareSum G w o e v m = unretainedResponse G w o e v m := by
    rw [← retainedResponse_eq_voltageSquareSum G w o e v hK, ← hmq]
    exact retainedResponse_firstPositiveValue G w o e v hK hw hq
  have hleadT : (ForestReflection.rayleighNumerator G w e f).coeff m =
      ForestGrade.weightedTreeSum G w ^ 2 * unretainedResponse G w o e v m := by
    calc
      (ForestReflection.rayleighNumerator G w e f).coeff m =
          (ForestGrade.normalizedForestPolynomial G w).coeff 0 ^ 2 *
            voltageSquareSum G w o e v m := hlead
      _ = ForestGrade.weightedTreeSum G w ^ 2 * unretainedResponse G w o e v m := by
        rw [ForestGrade.coeff_zero_normalizedForestPolynomial, hvalue]
  have hHm : 0 < (ForestReflection.rayleighNumerator G w e f).coeff m := by
    rw [hleadT]
    exact mul_pos (sq_pos_of_pos (ForestGrade.weightedTreeSum_pos G w hw hconn)) hqpos
  exact ⟨m, hmd, hqpos, hqzero, hgrade, hHm, hleadT⟩

end LargeFugacity.MatrixLink

end
