module

public import LargeFugacity.Roadmap
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The analytic remainder in the first nonzero covariance grade

This file contains the scalar part of Lemma 2.1.  If `H` has its first
possible nonzero coefficient in grade `m`, then division by `P ^ 2` leaves a
remainder of grade at least `m + 1`.  The polynomial constructions and the
identification of their coefficients with the forest covariance are separate
interfaces.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.AsymptoticRemainder

open Asymptotics Filter LargeFugacity
open scoped Topology

/-- The bounded numerator in the exact remainder. -/
def remainderNumerator (T Hm : ℝ) (U V : ℝ → ℝ) (x : ℝ) : ℝ :=
  T ^ 2 * U x - Hm * V x * (2 * T + x * V x)

/-- The continuous part of the exact remainder, away from zeros of `P`. -/
def remainderFactor (T Hm : ℝ) (U V P : ℝ → ℝ) (x : ℝ) : ℝ :=
  remainderNumerator T Hm U V x / (T ^ 2 * P x ^ 2)

/-- The exact rational remainder for the first nonzero grade.

The nonzero-denominator hypothesis is necessary because Lean's division is
total.  In particular, no statement at a zero of `P` is hidden in the
subsequent asymptotic results.
-/
theorem rational_remainder {H P U V : ℝ → ℝ} {T Hm x : ℝ} {m : ℕ}
    (hT : T ≠ 0)
    (hH : ∀ y, H y = y ^ m * (Hm + y * U y))
    (hP : ∀ y, P y = T + y * V y) (hx : P x ≠ 0) :
    H x / P x ^ 2 - x ^ m * Hm / T ^ 2 =
      x ^ (m + 1) * remainderFactor T Hm U V P x := by
  have hx' : T + x * V x ≠ 0 := by simpa only [hP] using hx
  simp only [hH, hP, remainderFactor, remainderNumerator]
  field_simp
  ring

/-- Near the origin, the rational remainder is `O (x ^ (m + 1))`. -/
theorem isBigO_remainder_nhds_zero {H P U V : ℝ → ℝ} {T Hm : ℝ} {m : ℕ}
    (hT : 0 < T)
    (hH : ∀ y, H y = y ^ m * (Hm + y * U y))
    (hP : ∀ y, P y = T + y * V y)
    (hU : ContinuousAt U 0) (hV : ContinuousAt V 0) :
    (fun x => H x / P x ^ 2 - x ^ m * Hm / T ^ 2) =O[𝓝 0]
      (fun x => x ^ (m + 1)) := by
  have hP0 : P 0 = T := by rw [hP]; ring
  have hPcont : ContinuousAt P 0 := by
    have hPfun : P = fun y => T + y * V y := funext hP
    rw [hPfun]
    exact continuousAt_const.add (continuousAt_id.mul hV)
  have hRcont : ContinuousAt (remainderFactor T Hm U V P) 0 := by
    unfold remainderFactor remainderNumerator
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simp [hP0, ne_of_gt hT]
  have hprod := (isBigO_refl (fun x : ℝ => x ^ (m + 1)) (𝓝 0)).mul hRcont.isBigO
  have heq : (fun x => x ^ (m + 1) * remainderFactor T Hm U V P x) =ᶠ[𝓝 0]
      (fun x => H x / P x ^ 2 - x ^ m * Hm / T ^ 2) := by
    filter_upwards [hPcont.eventually_ne (y := (0 : ℝ))
      (hP0.trans_ne (ne_of_gt hT))] with x hx
    exact (rational_remainder (ne_of_gt hT) hH hP hx).symm
  simpa only [mul_one] using hprod.congr' heq EventuallyEq.rfl

/-- Composition with inversion puts the remainder at `atTop`, with the grade
`m + 1` preserved exactly. -/
theorem isBigO_remainder_atTop {H P U V : ℝ → ℝ} {T Hm : ℝ} {m : ℕ}
    (hT : 0 < T)
    (hH : ∀ y, H y = y ^ m * (Hm + y * U y))
    (hP : ∀ y, P y = T + y * V y)
    (hU : ContinuousAt U 0) (hV : ContinuousAt V 0) :
    (fun t : ℝ => H (1 / t) / P (1 / t) ^ 2 - (1 / t) ^ m * Hm / T ^ 2) =O[atTop]
      (fun t : ℝ => 1 / t ^ (m + 1)) := by
  have h := (isBigO_remainder_nhds_zero hT hH hP hU hV).comp_tendsto
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simpa only [Function.comp_def, one_div, inv_pow] using h

/-- The denominator is eventually nonzero after composition with inversion. -/
theorem eventually_denominator_ne_atTop {P V : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hP : ∀ y, P y = T + y * V y) (hV : ContinuousAt V 0) :
    ∀ᶠ t : ℝ in atTop, P (1 / t) ≠ 0 := by
  have hP0 : P 0 = T := by rw [hP]; ring
  have hPcont : ContinuousAt P 0 := by
    have hPfun : P = fun y => T + y * V y := funext hP
    rw [hPfun]
    exact continuousAt_const.add (continuousAt_id.mul hV)
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, P x ≠ 0 :=
    hPcont.eventually_ne (hP0.trans_ne (ne_of_gt hT))
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually hnear
  simpa only [one_div] using h

/-- The signed error bound, with no sign assumption on `Hm`.

The evaluation hypothesis uses the normalization `-a * H / P²`; for the
covariance, `a` is the product of the two marked weights.
-/
theorem signed_covariance_isBigO_atTop {cov H P U V : ℝ → ℝ} {a T Hm : ℝ} {m : ℕ}
    (hT : 0 < T)
    (hH : ∀ y, H y = y ^ m * (Hm + y * U y))
    (hP : ∀ y, P y = T + y * V y)
    (hU : ContinuousAt U 0) (hV : ContinuousAt V 0)
    (hcov : cov =ᶠ[atTop] fun t : ℝ => -a * (H (1 / t) / P (1 / t) ^ 2)) :
    (fun t : ℝ => cov t + (a * Hm / T ^ 2) / t ^ m) =O[atTop]
      (fun t : ℝ => 1 / t ^ (m + 1)) := by
  have h := (isBigO_remainder_atTop hT hH hP hU hV).const_mul_left (-a)
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [hcov] with t ht
  rw [ht]
  simp only [one_div, inv_pow]
  ring

/-- Lemma 2.1's `Decay` conclusion from the correctly normalized covariance
evaluation.  Positivity is used only here, to choose the positive constant in
`LargeFugacity.Decay`; the signed expansion above holds for every `Hm`.
-/
theorem decay_of_scaledCov_eq {V E : Type} [Fintype V] [Fintype E]
    (G : ForestCorrelations.Network V E) (w : E → ℝ) (e f : E) {m : ℕ}
    {H P U R : ℝ → ℝ} {T Hm : ℝ}
    (hT : 0 < T) (hHm : 0 < Hm) (hwe : 0 < w e) (hwf : 0 < w f)
    (hH : ∀ y, H y = y ^ m * (Hm + y * U y))
    (hP : ∀ y, P y = T + y * R y)
    (hU : ContinuousAt U 0) (hR : ContinuousAt R 0)
    (hcov : (fun t : ℝ => scaledCov G w e f t) =ᶠ[atTop]
      fun t : ℝ => -(w e * w f) * (H (1 / t) / P (1 / t) ^ 2)) :
    Decay G w e f m := by
  refine ⟨w e * w f * Hm / T ^ 2, div_pos (mul_pos (mul_pos hwe hwf) hHm)
    (sq_pos_of_pos hT), ?_⟩
  exact signed_covariance_isBigO_atTop hT hH hP hU hR hcov

end LargeFugacity.AsymptoticRemainder

end
