module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scalar estimate in Corollary 5.4

This file isolates the coefficientwise argument of `cor:threshold`.  The
polynomials are ordinary real polynomials in the common scaling variable.
The graph argument supplies their coefficient inequalities and the first
nonzero grade.
-/

@[expose] public section

namespace LargeFugacity.ThresholdAlgebra

open Finset Polynomial

/-- Products preserve nonnegative coefficients. -/
theorem coeff_mul_nonneg {p q : ℝ[X]} (hp : ∀ n, 0 ≤ p.coeff n)
    (hq : ∀ n, 0 ≤ q.coeff n) (n : ℕ) : 0 ≤ (p * q).coeff n := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun ⟨i, j⟩ _ ↦ mul_nonneg (hp i) (hq j)

/-- Products preserve coefficientwise domination between nonnegative
polynomials. -/
theorem coeff_mul_le_mul {a b c d : ℝ[X]} (ha : ∀ n, 0 ≤ a.coeff n)
    (hab : ∀ n, a.coeff n ≤ b.coeff n) (hcd : ∀ n, c.coeff n ≤ d.coeff n)
    (hc : ∀ n, 0 ≤ c.coeff n) (n : ℕ) : (a * c).coeff n ≤ (b * d).coeff n := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_le_sum
  rintro ⟨i, j⟩ _
  exact mul_le_mul (hab i) (hcd j) (hc j) ((ha i).trans (hab i))

/-- Evaluation at one preserves coefficientwise domination. -/
theorem eval_one_le_eval_one {p q : ℝ[X]} (hpq : ∀ n, p.coeff n ≤ q.coeff n) :
    p.eval 1 ≤ q.eval 1 := by
  let K := max p.natDegree q.natDegree + 1
  have hpK : p.natDegree < K := by dsimp [K]; omega
  have hqK : q.natDegree < K := by dsimp [K]; omega
  rw [Polynomial.eval_eq_sum_range' hpK, Polynomial.eval_eq_sum_range' hqK]
  exact Finset.sum_le_sum fun _ _ ↦ by simpa using hpq _

/-- Evaluation at one is nonnegative for a polynomial with nonnegative
coefficients. -/
theorem eval_one_nonneg {p : ℝ[X]} (hp : ∀ n, 0 ≤ p.coeff n) : 0 ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hp _) (by simp)

/-- The quadratic scalar bound behind the negative-mass estimate. -/
theorem eval_one_mul_sub_le_quarter_sq {a d : ℝ[X]}
    (hda : ∀ n, d.coeff n ≤ a.coeff n) :
    (d * (a - d)).eval 1 ≤ a.eval 1 ^ 2 / 4 := by
  have hda' : d.eval 1 ≤ a.eval 1 := eval_one_le_eval_one hda
  rw [Polynomial.eval_mul, Polynomial.eval_sub]
  nlinarith [sq_nonneg (a.eval 1 - 2 * d.eval 1)]

/-- Every negative coefficient of `B * C - A * D` is dominated by the
corresponding nonnegative coefficient of `D * (A - D)`. -/
theorem neg_coeff_le_coeff_mul_sub {a b c d : ℝ[X]}
    (hd : ∀ n, 0 ≤ d.coeff n) (hdb : ∀ n, d.coeff n ≤ b.coeff n)
    (hdc : ∀ n, d.coeff n ≤ c.coeff n) (n : ℕ) :
    -(d * (a - d)).coeff n ≤ (b * c - a * d).coeff n := by
  have hbc : 0 ≤ (b * c - d * d).coeff n := by
    rw [Polynomial.coeff_sub]
    exact sub_nonneg.mpr (coeff_mul_le_mul hd hdb hdc hd n)
  have hq : (d * (a - d)).coeff n =
      (d * a).coeff n - (d * d).coeff n := by rw [mul_sub, Polynomial.coeff_sub]
  rw [Polynomial.coeff_sub] at hbc
  rw [Polynomial.coeff_sub, hq]
  have hcomm : (d * a).coeff n = (a * d).coeff n := by rw [mul_comm]
  rw [hcomm]
  linarith

/-- The total negative coefficient mass through degree below `K`. -/
def negativeCoefficientMass (p : ℝ[X]) (K : ℕ) : ℝ :=
  ∑ n ∈ Finset.range K, max (-p.coeff n) 0

/-- Coefficientwise domination bounds the total negative mass by the value of
`D * (A - D)` at one, whenever `K` is beyond its degree. -/
theorem negativeCoefficientMass_le {a b c d : ℝ[X]} {K : ℕ}
    (hd : ∀ n, 0 ≤ d.coeff n) (hda : ∀ n, d.coeff n ≤ a.coeff n) (hdb : ∀ n, d.coeff n ≤ b.coeff n)
    (hdc : ∀ n, d.coeff n ≤ c.coeff n) (hK : (d * (a - d)).natDegree < K) :
    negativeCoefficientMass (b * c - a * d) K ≤ (d * (a - d)).eval 1 := by
  rw [negativeCoefficientMass, Polynomial.eval_eq_sum_range' hK]
  simp only [one_pow, mul_one]
  apply Finset.sum_le_sum
  intro n _
  apply max_le
  · simpa using neg_le_neg (neg_coeff_le_coeff_mul_sub hd hdb hdc n)
  · exact coeff_mul_nonneg hd (fun k ↦ by simpa only [Polynomial.coeff_sub] using sub_nonneg.mpr (hda k)) n

/-- The manuscript's total negative-mass bound, before replacing `A(1)` by
`P_*`. -/
theorem negativeCoefficientMass_le_quarter_sq {a b c d : ℝ[X]} {K : ℕ}
    (hd : ∀ n, 0 ≤ d.coeff n) (hda : ∀ n, d.coeff n ≤ a.coeff n) (hdb : ∀ n, d.coeff n ≤ b.coeff n)
    (hdc : ∀ n, d.coeff n ≤ c.coeff n) (hK : (d * (a - d)).natDegree < K) :
    negativeCoefficientMass (b * c - a * d) K ≤ a.eval 1 ^ 2 / 4 :=
  (negativeCoefficientMass_le hd hda hdb hdc hK).trans
    (eval_one_mul_sub_le_quarter_sq hda)


/-- If degree `L` is the highest surviving degree, all possible negative
mass in lower degrees is discounted at least as much as `λ⁻¹`.  The
conclusion is written without division: after extracting `λ^(L-1)`, the
leading coefficient competes with `Q(1)`. -/
theorem eval_ge_leading_sub_tail (p q : ℝ[X]) (L : ℕ) (hL : 0 < L)
    (hLD : L ≤ p.natDegree) (hq : ∀ n, 0 ≤ q.coeff n)
    (hpq : ∀ n, -q.coeff n ≤ p.coeff n) (hdeg : ∀ n, L < n → p.coeff n = 0)
    {t : ℝ} (ht : 1 ≤ t) :
    t ^ (L - 1) * (t * p.coeff L - q.eval 1) ≤ p.eval t := by
  let K := max p.natDegree q.natDegree + 1
  have hpK : p.natDegree < K := by dsimp [K]; omega
  have hqK : q.natDegree < K := by dsimp [K]; omega
  have hLK : L < K := hLD.trans_lt hpK
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hsplit :
      (∑ n ∈ Finset.range K, p.coeff n * t ^ n) =
        ∑ n ∈ Finset.range (L + 1), p.coeff n * t ^ n := by
    rw [← Finset.sum_range_add_sum_Ico (fun n ↦ p.coeff n * t ^ n) (Nat.succ_le_of_lt hLK)]
    have hz : (∑ n ∈ Finset.Ico (L + 1) K, p.coeff n * t ^ n) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      rw [hdeg n (Nat.lt_of_lt_of_le (Nat.lt_succ_self L) (Finset.mem_Ico.mp hn).1),
        zero_mul]
    rw [hz, add_zero]
  have hlow : -(t ^ (L - 1)) * q.eval 1 ≤
      ∑ n ∈ Finset.range L, p.coeff n * t ^ n := by
    rw [Polynomial.eval_eq_sum_range' hqK]
    simp only [one_pow, mul_one]
    calc
      -(t ^ (L - 1)) * (∑ n ∈ Finset.range K, q.coeff n) ≤
          -(t ^ (L - 1)) * ∑ n ∈ Finset.range L, q.coeff n := by
        have hs : t ^ (L - 1) * (∑ n ∈ Finset.range L, q.coeff n) ≤
            t ^ (L - 1) * ∑ n ∈ Finset.range K, q.coeff n := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht0 _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hLK.le)
            (fun n _ _ ↦ hq n)
        simpa only [neg_mul] using neg_le_neg hs
      _ = ∑ n ∈ Finset.range L, -(q.coeff n * t ^ (L - 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ ≤ ∑ n ∈ Finset.range L, p.coeff n * t ^ n := by
        apply Finset.sum_le_sum
        intro n hn
        have hnL : n < L := Finset.mem_range.mp hn
        have hpow : t ^ n ≤ t ^ (L - 1) := pow_le_pow_right₀ ht (by omega)
        calc
          -(q.coeff n * t ^ (L - 1)) ≤ -(q.coeff n * t ^ n) :=
            neg_le_neg (mul_le_mul_of_nonneg_left hpow (hq n))
          _ = -q.coeff n * t ^ n := by ring
          _ ≤ p.coeff n * t ^ n :=
            mul_le_mul_of_nonneg_right (hpq n) (pow_nonneg ht0 n)
  rw [Polynomial.eval_eq_sum_range' hpK, hsplit, Finset.sum_range_succ]
  have hpow : t ^ L = t ^ (L - 1) * t := by
    rw [← pow_succ]
    congr 1
    omega
  calc
    t ^ (L - 1) * (t * p.coeff L - q.eval 1) =
        -(t ^ (L - 1)) * q.eval 1 + p.coeff L * t ^ L := by rw [hpow]; ring
    _ ≤ (∑ n ∈ Finset.range L, p.coeff n * t ^ n) + p.coeff L * t ^ L :=
      add_le_add hlow (le_refl _)


/-- The negative-mass bound with the exact squared powerset product `P_*`.
The graph proof supplies `A(1) ≤ P_*`. -/
theorem negativeCoefficientMass_le_PStar_sq {a b c d : ℝ[X]} {K : ℕ}
    (PStar : ℝ) (hd : ∀ n, 0 ≤ d.coeff n)
    (hda : ∀ n, d.coeff n ≤ a.coeff n) (hdb : ∀ n, d.coeff n ≤ b.coeff n)
    (hdc : ∀ n, d.coeff n ≤ c.coeff n) (hK : (d * (a - d)).natDegree < K)
    (ha_eval : 0 ≤ a.eval 1) (haP : a.eval 1 ≤ PStar) :
    negativeCoefficientMass (b * c - a * d) K ≤ PStar ^ 2 / 4 := by
  apply (negativeCoefficientMass_le_quarter_sq hd hda hdb hdc hK).trans
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha_eval haP 2) (by norm_num))

/-- **Corollary 5.4, scalar form.**  For `Δ = B*C - A*D`, let `N-m` be
its highest surviving degree and let its coefficient be the positive first
grade `H_m`.  If `A(1) ≤ P_*`, then Δ is strictly positive above the explicit
threshold `max 1 (P_*^2 / (4*H_m))`.

The coefficient and degree hypotheses are exactly the graph inputs to be
discharged separately.  In particular, no eventual sign is assumed. -/
theorem cor_threshold_eval_pos {a b c d : ℝ[X]} (N m : ℕ) (Hm PStar t : ℝ)
    (ha : ∀ n, 0 ≤ a.coeff n) (_hb : ∀ n, 0 ≤ b.coeff n)
    (_hc : ∀ n, 0 ≤ c.coeff n) (hd : ∀ n, 0 ≤ d.coeff n)
    (hda : ∀ n, d.coeff n ≤ a.coeff n) (hdb : ∀ n, d.coeff n ≤ b.coeff n)
    (hdc : ∀ n, d.coeff n ≤ c.coeff n) (_hmn : m ≤ N)
    (hlead : (b * c - a * d).coeff (N - m) = Hm) (hHm : 0 < Hm)
    (hdeg : ∀ n, N - m < n → (b * c - a * d).coeff n = 0)
    (haP : a.eval 1 ≤ PStar)
    (ht : max 1 (PStar ^ 2 / (4 * Hm)) < t) :
    0 < (b * c - a * d).eval t := by
  let p := b * c - a * d
  let q := d * (a - d)
  have ha_eval : 0 ≤ a.eval 1 := eval_one_nonneg ha
  have hq : ∀ n, 0 ≤ q.coeff n := by
    intro n
    exact coeff_mul_nonneg hd
      (fun k ↦ by simpa only [Polynomial.coeff_sub] using sub_nonneg.mpr (hda k)) n
  have hpq : ∀ n, -q.coeff n ≤ p.coeff n := by
    intro n
    exact neg_coeff_le_coeff_mul_sub hd hdb hdc n
  have hq_le : q.eval 1 ≤ PStar ^ 2 / 4 := by
    apply (eval_one_mul_sub_le_quarter_sq hda).trans
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha_eval haP 2) (by norm_num))
  have ht1 : 1 < t := (le_max_left _ _).trans_lt ht
  have htH : PStar ^ 2 / (4 * Hm) < t := (le_max_right _ _).trans_lt ht
  have hmul : PStar ^ 2 < t * (4 * Hm) :=
    (div_lt_iff₀ (mul_pos (by norm_num) hHm)).mp htH
  have hscalar : 0 < t * Hm - q.eval 1 := by nlinarith
  by_cases hL : N - m = 0
  · have hnat : p.natDegree = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      apply hdeg
      omega
    have hp : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnat
    have hp0 : 0 < p.coeff 0 := by
      rw [← hL, hlead]
      exact hHm
    change 0 < p.eval t
    rw [hp, Polynomial.eval_C]
    exact hp0
  · have hLpos : 0 < N - m := Nat.pos_of_ne_zero hL
    have hLD : N - m ≤ p.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      change p.coeff (N - m) ≠ 0
      rw [hlead]
      exact ne_of_gt hHm
    have hlower := eval_ge_leading_sub_tail p q (N - m) hLpos hLD hq hpq hdeg ht1.le
    have hpow : 0 < t ^ (N - m - 1) := pow_pos (zero_lt_one.trans ht1) _
    have hpos : 0 < t ^ (N - m - 1) * (t * p.coeff (N - m) - q.eval 1) := by
      apply mul_pos hpow
      rw [hlead]
      exact hscalar
    exact hpos.trans_le hlower

end LargeFugacity.ThresholdAlgebra
